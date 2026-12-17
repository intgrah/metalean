/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Reduce
public import Metalean.Checker.Fast.StrLit
import Metalean.Checker.Slow.Eta
public import Metalean.Injectivity.Inversion
public import Metalean.Typing.Structure
import Metalean.Meta.IfRfl
import Metalean.Meta.Typing
import Metalean.Typing.Env
import Metalean.Typing.Telescope
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace Metalean.Checker.Fast

section

variable (F : FEnv) (ℓ : Nat) (hints : PArray Export.Hints)
  (accel : Accel F)

include hints accel

def FBlock.caseFnType {ι : IndSig} (I : FBlock ι) (pos : Nat) (ls : Array FLevel)
    (ps ms : FCtx) (n : Nat) (hms : ms.size = ι.nsorts)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : FExpr :=
  let target := I.target s c
  (I.ctor s c).caseFnType pos s.val c.val ls ps n (fun r => (target r).val)
    (fun r => ms[(target r).cast hms.symm]) ms[s.cast hms.symm]

structure KTarget (ι : IndSig) (I : FInductive) (s : Nat) : Prop where
  level : I.level = .zero
  sort : s < ι.nsorts
  single : ι.nsorts = 1
  ctor : ι.nctors ⟨s, sort⟩ = 1
  fields : (ι.ctors ⟨s, sort⟩ ⟨0, by omega⟩).nfields = 0
  recFields : (ι.ctors ⟨s, sort⟩ ⟨0, by omega⟩).nrecFields = 0

def KTarget.check (ι : IndSig) (I : FInductive) (s : Nat) : Option (PLift (KTarget ι I s)) := do
  let ⟨hl⟩ ← guardProof (I.level = .zero)
  let ⟨hs⟩ ← guardProof (s < ι.nsorts)
  let ⟨h₁⟩ ← guardProof (ι.nsorts = 1)
  let ⟨hc⟩ ← guardProof (ι.nctors ⟨s, hs⟩ = 1)
  have h₀ : 0 < ι.nctors ⟨s, hs⟩ := by omega
  let ⟨hf⟩ ← guardProof ((ι.ctors ⟨s, hs⟩ ⟨0, h₀⟩).nfields = 0)
  let ⟨hr⟩ ← guardProof ((ι.ctors ⟨s, hs⟩ ⟨0, h₀⟩).nrecFields = 0)
  pure ⟨hl, hs, h₁, hc, hf, hr⟩

def ancestorsOf (G : FCtx) : CheckM F ℓ (FCtx.Ancestors G) := do
  if let some a := (← get).ancestors.get? G then return a
  let a := FCtx.Ancestors.root G
  modify fun c => { c with ancestors := c.ancestors.insert G a }
  return a

def prefixFor (G : FCtx) (fe : FExpr) : CheckM F ℓ FCtx := do
  if fe.data.looseBVarRange.toNat = 0 ∧ fe.fvarRange < G.size then
    if let some a := (← get).ancestors.get? G then
      if h : fe.fvarRange < a.arr.size then return a.arr[fe.fvarRange]
  return G

def pushCtx (G : FCtx) (t : FExpr) : CheckM F ℓ {G' : FCtx // G' = G.push t} := do
  let intern := (← get).intern
  let ⟨t', ht⟩ ← (match h : intern.get? t with
    | some t' => pure ⟨t', by simpa [h] using intern.get?_beq (k := t)⟩
    | none => do
      modify fun c => { c with intern := intern.insert t }
      pure ⟨t, rfl⟩ : CheckM F ℓ {t' : FExpr // t' = t})
  let G' : {G' : FCtx // G' = G.push t'} ← match (← get).push.get? (G, t') with
    | some G' => pure G'
    | none => do
      let a ← ancestorsOf F ℓ G
      let G' : {G' : FCtx // G' = G.push t'} := ⟨G.push t', rfl⟩
      modify fun c =>
        { c with
          push := c.push.insert (G, t') G'
          ancestors := c.ancestors.insert G'.val (a.push t' G'.val G'.property) }
      pure G'
  return ⟨G'.val, by rw [G'.property, ht]⟩

def IdxSpec (G : FCtx) (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts)
    (us : Array FLevel) (ps is : FCtx) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃I : Inductive ζ ι⦄
    ⦃ls' : Fin ι.nlevels → RawLevel ℓ⦄ ⦃σ : Subst ζ ℓ ι.nparams n⦄
    ⦃is₀ : Fin (ι.nindices s) → Expr ζ ℓ n⦄ (hus : us.size = ι.nlevels),
  Sem F G E Γ →
  (hI : FInductive.Denotes E fI I) →
  Metalean.TeleWF E (fun _ => True) I.params (I.indices s) →
  (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls' i)) →
  ArgsDenote E ps σ →
  (∀ p, E[Γ] ⊢ σ p : I.paramType (⟦ls' ·⟧) σ p) →
  ArgsDenote E is is₀ →
  ∃ is' : Fin (ι.nindices s) → Expr ζ ℓ n,
    ArgsDenote E is is' ∧ I.IdxWF E Γ s (⟦ls' ·⟧) σ is'

set_option linter.longDeclaration.maxLines 1600 in
mutual
partial def prefixInfer (G : FCtx) (fe : FExpr) :
    CheckM F ℓ (Option ((G₀ : FCtx) × (ft : FExpr) ×'
      FCtx.Extends G₀ G ∧ fe.fvarRange ≤ G₀.size ∧ fe.data.looseBVarRange.toNat = 0 ∧
        InferSpec F ℓ G₀ fe ft)) := do
  if hc : fe.data.looseBVarRange.toNat = 0 then
    if fe.fvarRange < G.size then
      if let some a := (← get).ancestors.get? G then
        if hi : fe.fvarRange < a.arr.size then
          if (a.arr[fe.fvarRange]'hi).size < G.size then
            match ← tryCatch (some <$> infer (a.arr[fe.fvarRange]'hi) fe) fun _ => pure none with
            | some ⟨ft, h⟩ =>
              return some ⟨a.arr[fe.fvarRange]'hi, ft, (a.spec _ hi).2, (a.spec _ hi).1, hc, h⟩
            | none => pure ()
  return none

partial def prefixDefEq (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option ((G₀ : FCtx) × (ft₁ : FExpr) × (ft₂ : FExpr) ×'
      FCtx.Extends G₀ G ∧ fe₁.fvarRange ≤ G₀.size ∧ fe₂.fvarRange ≤ G₀.size ∧
        fe₁.data.looseBVarRange.toNat = 0 ∧ fe₂.data.looseBVarRange.toNat = 0 ∧
        InferSpec F ℓ G₀ fe₁ ft₁ ∧ InferSpec F ℓ G₀ fe₂ ft₂)) := do
  let k := max fe₁.fvarRange fe₂.fvarRange
  if hc₁ : fe₁.data.looseBVarRange.toNat = 0 then
    if hc₂ : fe₂.data.looseBVarRange.toNat = 0 then
      if k < G.size then
        if let some a := (← get).ancestors.get? G then
          if hi : k < a.arr.size then
            if (a.arr[k]'hi).size < G.size then
              if let some ⟨ft₁, h₁⟩ ←
                  tryCatch (some <$> infer (a.arr[k]'hi) fe₁) fun _ => pure none then
                if let some ⟨ft₂, h₂⟩ ←
                    tryCatch (some <$> infer (a.arr[k]'hi) fe₂) fun _ => pure none then
                  have hk := (a.spec k hi).1
                  return some ⟨a.arr[k]'hi, ft₁, ft₂, (a.spec k hi).2,
                    by omega, by omega, hc₁, hc₂, h₁, h₂⟩
  return none

partial def whnf (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} := do
  if fe₁ matches .bvar _ | .fvar _ | .sort _ | .forallE .. | .lam .. | .ind .. | .quot .. |
      .quotMk .. | .natLit .. | .strLit .. then
    return ⟨fe₁, RedSpec.refl fe₁⟩
  if let .ctor _ _ _ _ _ _ recFds := fe₁ then
    if recFds.isEmpty then return ⟨fe₁, RedSpec.refl fe₁⟩
  if let some ⟨G₀, _, hx, hr, hc, hinf⟩ ← prefixInfer G fe₁ then
    let ⟨fe₂, h⟩ ← whnf G₀ fe₁
    return ⟨fe₂, h.extend hr hc hinf hx⟩
  match (← get).whnf.get? (G, fe₁) with
  | some r => return r
  | none => pure ()
  let ⟨fe₂, h⟩ ← whnfLoop G fe₁
  modify fun c =>
    { c with whnf := c.whnf.insert (G, fe₁) ⟨fe₂, h⟩ }
  pure ⟨fe₂, h⟩

partial def whnfLoop (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} := do
  let ⟨fe₂, h₁⟩ ← whnfCore G false fe₁
  if let some ⟨fe₃, h₂⟩ ← reduceLiteral G fe₂ then
    return ⟨fe₃, RedSpec.trans h₁ h₂⟩
  match ← unfoldHeadM G fe₂ with
  | some ⟨fe₃, h₂⟩ =>
    let ⟨fe₄, h₃⟩ ← whnfLoop G fe₃
    pure ⟨fe₄, RedSpec.trans h₁ (RedSpec.trans (RedSpec.ofRed h₂) h₃)⟩
  | none => pure ⟨fe₂, h₁⟩

partial def reduceLiteral (G : FCtx) :
    (fe₁ : FExpr) → CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂})
  | .app f a => accel.reduce F ℓ G (whnf G) (.app f a)
  | .const pos ls => accel.reduce F ℓ G (whnf G) (.const pos ls)
  | .ctor pos s c ls ps fds recFds => do
    let some z := (recFds[0]? : Option FExpr) | return none
    match hfe : F[pos]?,
        hsucc : FExpr.ctor pos s c ls ps fds recFds == .ctor pos 0 1 #[] #[] #[] #[z] with
    | some (.inductive ι _), true =>
      if hι : ι = Nat.sig then
        let ⟨z₂, hz₂⟩ ← whnf G z
        let some ⟨nat, num, ⟨hz₃⟩⟩ := natLitExt F ℓ G z₂ | return none
        if hp : nat = pos then
          bounded (num + 1)
          return some ⟨.natLit pos (num + 1), by
            subst hι hp
            rw [eq_of_beq hsucc]
            exact RedSpec.trans ((RedSpec.trans hz₂ hz₃).succArg hfe)
              (RedSpec.succLit hfe num)⟩
        else return none
      else return none
    | _, _ => return none
  | _ => return none

partial def whnfCore (G : FCtx) (cheapProj : Bool) (fe₁ : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} := do
  if fe₁ matches .app .. | .recr .. | .letE .. | .quotLift .. | .proj .. then
    if fe₁.appHead matches .const .. | .fvar _ | .bvar _ then
      return ⟨fe₁, RedSpec.refl fe₁⟩
    if !cheapProj then
      if let some ⟨G₀, _, hx, hr, hc, hinf⟩ ← prefixInfer G fe₁ then
        let ⟨fe₂, h⟩ ← whnfCore G₀ cheapProj fe₁
        return ⟨fe₂, h.extend hr hc hinf hx⟩
    match (← get).whnfCore.get? (G, fe₁) with
    | some r => return r
    | none => pure ()
    let r ← whnfCoreNode G cheapProj fe₁
    if !cheapProj then
      modify fun c =>
        { c with whnfCore := c.whnfCore.insert (G, fe₁) r }
    return r
  return ⟨fe₁, RedSpec.refl fe₁⟩

partial def whnfCoreNode (G : FCtx) (cheapProj : Bool) :
    (fe₁ : FExpr) → CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}
  | .app f₁ a => whnfApp G cheapProj (.app f₁ a)
  | .recr pos s ls l ps ms mins is maj₁ => do
    if l.alwaysZero then return ⟨_, RedSpec.refl _⟩
    let some (.inductive _ I) := F[pos]? | throw (.reject .shape)
    let ⟨maj₂, h₁⟩ ← toCtorWhenK G pos s maj₁
    let ⟨maj₃, h₂⟩ ←
      if I.level{ls}.alwaysZero then pure ⟨maj₂, RedSpec.refl _⟩ else whnf G maj₂
    let ⟨maj₄, h₃⟩ ← majorToCtor G pos s maj₃
    let hmaj := RedSpec.trans h₁ (RedSpec.trans h₂ h₃)
    match iotaStep F G.size pos s ls l ps ms mins is maj₄ with
    | some ⟨fe₂, hiota⟩ =>
      let ⟨fe₃, h₄⟩ ← whnfCore G cheapProj fe₂
      pure ⟨fe₃, RedSpec.trans (RedSpec.frame (.recr pos s ls l ps ms mins is) hmaj)
        (RedSpec.trans (RedSpec.ofRed (.single hiota)) h₄)⟩
    | none => pure ⟨.recr pos s ls l ps ms mins is maj₁, RedSpec.refl _⟩
  | .letE ft v b => do
    let ⟨fe₂, h⟩ ← whnfCore G cheapProj (FExpr.instAt v 0 b)
    pure ⟨fe₂, RedSpec.trans (RedSpec.ofRed (.single (.zeta ft v b))) h⟩
  | .quotLift pos l₁ l₂ α r β f g a₁ => do
    if hz : l₁.alwaysZero then
      let a := FExpr.quotInd pos .zero α r (.lam (.quot pos .zero α r) α) (.lam α (.bvar 0)) a₁
      let ⟨fe₂, h₂⟩ ← whnfCore G cheapProj (.app f a)
      return ⟨fe₂, RedSpec.trans (RedSpec.ofRed (.single (.quotLiftProp hz))) h₂⟩
    match ← whnf G a₁ with
    | ⟨.quotMk pos₂ _ _ _ a, h₁⟩ =>
      if hpos : pos₂ = pos then
        let ⟨fe₂, h₂⟩ ← whnfCore G cheapProj (.app f a)
        pure ⟨fe₂, RedSpec.trans (RedSpec.frame (.quotLift pos l₁ l₂ α r β f g) h₁)
          (RedSpec.trans (RedSpec.ofRed (.single (.quotIota hpos))) h₂)⟩
      else pure ⟨.quotLift pos l₁ l₂ α r β f g a₁, RedSpec.refl _⟩
    | _ => pure ⟨.quotLift pos l₁ l₂ α r β f g a₁, RedSpec.refl _⟩
  | .proj pos s idx e₁ => do
    let r ← if cheapProj then whnfCore G cheapProj e₁ else whnf G e₁
    let some ⟨f, hf⟩ ← reduceProjCore G pos s idx r
      | return ⟨.proj pos s idx e₁, RedSpec.refl _⟩
    let ⟨f', hf'⟩ ← whnfCore G cheapProj f
    pure ⟨f', hf.trans hf'⟩
  | fe₁ => pure ⟨fe₁, RedSpec.refl _⟩

partial def whnfApp (G : FCtx) (cheapProj : Bool) (fe : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe fe₂} := do
  let ⟨(f₀, as), hfe⟩ := fe.spine
  let ⟨f, h₁⟩ ← whnfCore G cheapProj f₀
  match FExpr.peelLams as.length f with
  | ⟨0, _⟩ =>
    if f = f₀ then pure ⟨fe, RedSpec.refl fe⟩
    else
      let ⟨r, h₂⟩ ← whnfCore G cheapProj (FExpr.appList f as)
      pure ⟨r, hfe ▸ (h₁.appList as).trans h₂⟩
  | ⟨m + 1, b, hb, hm⟩ =>
    let ⟨r, h₂⟩ ← whnfCore G cheapProj
      (FExpr.appList (FExpr.instMany (as.take (m + 1)) b) (as.drop (m + 1)))
    pure ⟨r, hfe ▸ (h₁.appList as).trans ((RedSpec.betaMany as hm hb).trans h₂)⟩

partial def unfoldHeadM (G : FCtx) :
    (fe₁ : FExpr) → CheckM F ℓ (Option {fe₂ : FExpr // FWHRedS F G.size fe₁ fe₂})
  | .const pos ls => do
    match hfe : F[pos]? with
    | some (.def nlevels t v) =>
      if hsize : ls.size = nlevels then
        if ls.isEmpty then return some ⟨v{ls}, .single (.delta hfe hsize)⟩
        if let some ⟨r, hr⟩ := (← get).unfold.get? (pos, ls) then
          return some ⟨r, by rw [hr nlevels t v hfe]; exact .single (.delta hfe hsize)⟩
        let r := v{ls}
        let entry : {v' : FExpr // UnfoldsTo F pos ls v'} :=
          ⟨r, fun _ _ _ h => by rw [hfe] at h; cases h; rfl⟩
        modify fun c => { c with unfold := c.unfold.insert (pos, ls) entry }
        return some ⟨r, .single (.delta hfe hsize)⟩
      else return none
    | _ => return none
  | .app f a => do
    match ← unfoldHeadM G f with
    | some ⟨f₂, h⟩ => return some ⟨.app f₂ a, h.frame (.app a)⟩
    | none => return none
  | _ => return none

partial def unfoldDefinition (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}) := do
  (← unfoldHeadM G fe₁).mapM fun ⟨fe₂, h₁⟩ => do
    let ⟨fe₃, h₂⟩ ← whnfCore G true fe₂
    pure ⟨fe₃, RedSpec.trans (RedSpec.ofRed h₁) h₂⟩

partial def infer (G : FCtx) (fe : FExpr) :
    CheckM F ℓ {ft : FExpr // InferSpec F ℓ G fe ft} := do
  if fe matches .fvar _ then return ← inferCore G fe
  if hc : fe.data.looseBVarRange.toNat = 0 then
    if fe.fvarRange < G.size then
      if let some a := (← get).ancestors.get? G then
        if hi : fe.fvarRange < a.arr.size then
          if (a.arr[fe.fvarRange]'hi).size < G.size then
            let ⟨ft, h⟩ ← infer (a.arr[fe.fvarRange]'hi) fe
            return ⟨ft, h.extend (a.spec _ hi).1 hc (a.spec _ hi).2⟩
  match (← get).infer.get? (G, fe) with
  | some r => return r
  | none => pure ()
  let r ← inferCore G fe
  modify fun c =>
    { c with infer := c.infer.insert (G, fe) r }
  pure r

partial def inferProj (G : FCtx) (pos s idx : Nat) (e te : FExpr) (checkStruct : Bool) :
    CheckM F ℓ {ft : FExpr // ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄
      ⦃e₀ a t : Expr ζ ℓ n⦄, Sem F G E Γ →
      FExpr.Denotes E 0 (.proj pos s idx e) e₀ →
      FExpr.Denotes E 0 e a → FExpr.Denotes E 0 te t → E[Γ] ⊢ a : t →
      ∃ b u, FExpr.Denotes E 0 (.proj pos s idx e) b ∧
        FExpr.Denotes E 0 ft u ∧ E[Γ] ⊢ b : u} := do
  let ⟨.ind pos₂ s₂ ls ps is, ht⟩ ← whnf G te | throw (.reject .shape)
  match hfe : F[pos]? with
  | some (.inductive ι I) =>
    let ⟨hsame⟩ ← guardProofOr (pos₂ = pos ∧ s₂ = s) (.reject .shape)
    if checkStruct && !I.isStructure s 0 then throw (.reject .shape)
    let ⟨hsc⟩ ← guardProofOr (s < I.ctors.size) (.reject .shape)
    let ⟨hcc⟩ ← guardProofOr (0 < (I.ctors[s]'hsc).size) (.reject .shape)
    let ⟨hidx⟩ ← guardProofOr (idx < ((I.ctors[s]'hsc)[0]'hcc).ordinary.size) (.reject .shape)
    pure ⟨((I.ctors[s]'hsc)[0]'hcc).projType pos s ls ps ⟨idx, hidx⟩ e,
      fun {_ _ _ _ _ _ _} hS hden hed hted hety => by
      obtain ⟨rfl, rfl⟩ := hsame
      have ⟨_, hu⟩ := hety.regular
      have ⟨_, htype, hc⟩ := ht hS hted hu
      exact hS.proj hfe hsc hcc hidx hden hed htype ((TypeEq.ofDefEq hc).conv hety)⟩
  | _ => throw (.reject .shape)

partial def inferCore (G : FCtx) :
    (fe : FExpr) → CheckM F ℓ {t : FExpr // InferSpec F ℓ G fe t}
  | .bvar _ => throw .internal
  | .fvar i =>
    if hi : i < G.size then pure ⟨G[i], InferSpec.fvar hi⟩
    else throw .internal
  | .sort l => pure ⟨.sort (.succ l), InferSpec.sort l⟩
  | .const pos ls =>
    match hfe : F[pos]? with
    | some fe =>
      match hct : fe.constType? with
      | some (nlevels, t) =>
        pure ⟨t{ls}, fun {_ _ _ _ _} hS (.const hls hη hls') => by
          have ⟨_, η₀, hη₀, ht⟩ := FEnv.Denotes.constType hfe hct hS.env
          cases hη.symm.trans hη₀
          exact ⟨_, _, .const hls hη hls', ((ht.instL hls hls').wkClosed _),
            .constDF ((hS.wf.entryWF η₀).constType _).choose_spec⟩⟩
      | none => throw (.reject .shape)
    | none => throw .internal
  | .proj pos s idx e => do
    let ⟨te, hte⟩ ← infer G e
    let ⟨ft, hp⟩ ← inferProj G pos s idx e te true
    pure ⟨ft, fun {_ _ _ _ _} hS hden => by
      have .proj _ _ _ _ hed := hden
      have ⟨_, _, hed', hted, hety⟩ := hte hS hed
      exact hp hS hden hed' hted hety⟩
  | .app f a => do
    let ⟨tf, hf⟩ ← infer G f
    let ⟨ft₁, b, hpi⟩ ← ensureForall G tf
    let ⟨ha⟩ ← checkAgainst G a ft₁
    pure ⟨FExpr.instAt a 0 b, hf.app hpi ha⟩
  | .lam t b => do
    let ⟨(ds, ty), h⟩ ← inferLamTele G 0 (Nat.zero_le _) (.lam t b)
    pure ⟨FExpr.mkPi G.size ty ds, h⟩
  | .forallE t b => do
    let ⟨l, h⟩ ← inferPiTele G 0 (Nat.zero_le _) (.forallE t b)
    pure ⟨.sort l, h⟩
  | .letE _ _ _ => throw .internal
  | .ind pos s ls ps is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      let ⟨hpsT⟩ ← checkParams G ι I ls ps
      let ⟨hisT⟩ ← checkIdx G ι I ⟨s, hs⟩ ls ps is his
      pure ⟨.sort I.level{ls},
        fun {_ E _ Γ _} hS (.ind (s' := s') (ls' := ls') hls hps' his' hη hs' hls' hps'' his'') => by
          have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
          cases hη.symm.trans hη₀
          obtain rfl : _ = (⟨s, hs⟩ : Fin ι.nsorts) := Fin.ext hs'
          have hB := (hS.wf.entryWF η₀).block
          have ⟨_, hl, hleq⟩ := hI.levelInst hls hls'
          have ⟨eps, hepsD, hepsT⟩ := hpsT hls hS hI hB hls' ⟨hps', hps''⟩
          have ⟨eis, heisD, heisT⟩ := hisT hls hS hI (hB.indices _) hls'
            ⟨hps', hepsD⟩ hepsT ⟨his', his''⟩
          refine ⟨_, _, .ind hls hps' his' hη rfl hls' hepsD heisD.denotes, .sort hl, ?_⟩
          rw [hleq]
          exact .indDF hepsT heisT⟩
    | _ => throw (.reject .shape)
  | .ctor pos s c ls ps fds recFds =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .shape)
      let ctor := I.ctor ⟨s, hs⟩ ⟨c, hc⟩
      have ⟨hordSize, hrec, _, _⟩ := I.arity ⟨s, hs⟩ ⟨c, hc⟩
      let ⟨hfds⟩ ← guardProofOr (fds.size = ctor.ordinary.size) (.reject .arity)
      let ⟨hrecFds⟩ ← guardProofOr (recFds.size = ctor.recursive.size) (.reject .arity)
      let ⟨hpsT⟩ ← checkParams G ι I ls ps
      let hfdsT ← Fin.sequenceM fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields =>
        checkAgainst G fds[f.cast (hfds.trans hordSize).symm]
          (ctor.ordinaryFieldExpr ls ps fds (f.cast hordSize.symm))
      let hrecFdsT ← Fin.sequenceM fun r : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields =>
        checkAgainst G recFds[r.cast (hrecFds.trans hrec).symm]
          (ctor.recursiveFieldExpr pos ls ps fds G.size
            ((ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveTarget r).val (r.cast hrec.symm))
      pure ⟨.ind pos s ls ps (ctor.instTargetIndices ls ps fds), by
        intro ζ E _ Γ _ hS hden
        have hn := hS.size
        subst hn
        have .ctor (ls' := ls') hls hps' hfds' hrecFds' hη hs' hc' hls' hps'' hfds'' hrecFds'' :=
          hden
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        obtain rfl : _ = (⟨s, hs⟩ : Fin ι.nsorts) := Fin.ext hs'
        obtain rfl : _ = (⟨c, hc⟩ : Fin (ι.nctors ⟨s, hs⟩)) := Fin.ext hc'
        have hcd := hI.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have hB := (hS.wf.entryWF η₀).block
        have hctor := hB.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have ⟨eps, hepsD, hepsT⟩ := hpsT hls hS hI hB hls' ⟨hps', hps''⟩
        have hpsA : ArgsDenote _ ps _ := ⟨hps', hepsD⟩
        have ⟨efds, hefdsD, hefdsT⟩ := CheckSpec.fixArgs hS hfds'
          (fts := fun f => ctor.ordinaryFieldExpr ls ps fds (f.cast hordSize.symm))
          (fun e f => ((E.get η₀).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldExpr (⟦ls' ·⟧) eps e f)
          hfds''
          (fun e he f => hcd.ordinaryFieldExpr hls hls' hpsA ⟨hfds', he⟩ f)
          (fun e f h => ⟨_, hctor.ordinaryFieldExpr_congr hB.params f hepsT h⟩)
          hfdsT.down
        have hfdsA : ArgsDenote _ fds _ := ⟨hfds', hefdsD⟩
        choose erec herecD herecT using fun r =>
          (hrecFdsT.down r).at hS (hrecFds'' r)
            (hcd.recursiveFieldExpr hls hls' hpsA hfdsA hη r)
            ⟨_, (hctor.recursiveFieldExpr_congr hB.params rfl r hepsT hefdsT).choose_spec⟩
        have hindD := hcd.result hls hls' hpsA hfdsA hη
        exact ⟨_, _, .ctor hls hps' hfds' hrecFds' hη rfl rfl hls' hepsD hefdsD herecD, hindD,
          .ctor_congr hB hepsT hefdsT herecT⟩⟩
    | _ => throw (.reject .shape)
  | .recr pos s ls l ps ms mins is maj =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hrec⟩ ← I.checkRecAllowed ℓ l
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨hms⟩ ← guardProofOr (ms.size = ι.nsorts) (.reject .arity)
      let ⟨hmins⟩ ← guardProofOr (mins.size = Fin.sum ι.nctors) (.reject .arity)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      let ⟨hpsT⟩ ← checkParams G ι I ls ps
      let hmsT ← Fin.sequenceM fun t : Fin ι.nsorts =>
        checkAgainst G ms[t.cast hms.symm] (I.motiveType pos ls ps G.size (t.cast I.indicesSize.symm) l)
      let hminsT ← Fin.sequenceM fun t : Fin ι.nsorts => Fin.sequenceM fun c : Fin (ι.nctors t) =>
        checkAgainst G mins[(minorIndex ι t c).cast hmins.symm]
          (I.caseFnType pos ls ps ms G.size hms t c)
      let ⟨hisT⟩ ← checkIdx G ι I ⟨s, hs⟩ ls ps is his
      let ⟨hmaj⟩ ← checkAgainst G maj (.ind pos s ls ps is)
      have hsLt : s < ms.size := by omega
      pure ⟨FExpr.motiveResult (ms[s]'hsLt) is maj, fun {ζ E n Γ _} hS hden => by
        have hn := hS.size
        subst hn
        have .recr (ls' := ls') (l' := l') hls hps' hms' hmins' his' hη hs' hls' hl hps'' hms''
          hmins'' his'' hmajd := hden
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        obtain rfl : _ = (⟨s, hs⟩ : Fin ι.nsorts) := Fin.ext hs'
        have hB := (hS.wf.entryWF η₀).block
        have ⟨eps, hepsD, hepsT⟩ := hpsT hls hS hI hB hls' ⟨hps', hps''⟩
        have hpsA : ArgsDenote _ ps _ := ⟨hps', hepsD⟩
        choose ems hemsD hemsT using fun t =>
          (hmsT.down t).at hS (hms'' t) (hI.motiveType hls hls' hpsA hη t hl)
            (Inductive.motiveType_congr hB hepsT).left
        choose emins heminsD heminsT using fun t c =>
          (hminsT.down t c).at hS (hmins'' t c)
            ((hI.ctors t c).caseFnType (ms' := ems) hls hls' hpsA hη (fun r => rfl)
              (fun r => hemsD _) (hemsD _))
            (Inductive.caseFnType_congr hB hepsT hemsT).left
        have ⟨eis, ⟨_, heisD⟩, heisT⟩ := hisT hls hS hI (hB.indices _) hls'
          hpsA hepsT ⟨his', his''⟩
        have hindD : FExpr.Denotes _ 0 (.ind pos s ls ps is) _ :=
          .ind hls hps' his' hη rfl hls' hepsD heisD
        have ⟨_, hmajD, hmaj'⟩ := hmaj.at hS hmajd hindD ⟨_, .indDF hepsT heisT⟩
        have hresD := (hemsD ⟨s, hs⟩).motiveResult ⟨his', heisD⟩ hmajD
        exact ⟨.recr η₀ ⟨s, hs⟩ _ _ eps ems emins eis _, _,
          .recr hls hps' hms' hmins' his' hη rfl hls' hl hepsD hemsD heminsD heisD hmajD, hresD,
          .recr (hrec hI hl) hepsT hemsT heminsT heisT hmaj'⟩⟩
    | _ => throw (.reject .shape)
  | .quot pos l α r => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    pure ⟨.sort l, fun {_ _ _ _ _} hS (.quot hη hl hαd hrd) =>
      have ⟨_, hα'D, hα'T⟩ := hα.at hS hαd (.sort hl) ⟨_, .sortDF⟩
      have ⟨_, hr'D, hr'T⟩ := hr.at hS hrd hα'D.relType ⟨_, Quot.relType_congr hα'T⟩
      ⟨_, _, .quot hη hl hα'D hr'D, .sort hl, .quotDF hα'T hr'T⟩⟩
  | .quotMk pos l α r a => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    let ⟨ha⟩ ← checkAgainst G a α
    pure ⟨.quot pos l α r, fun {_ _ _ _ _} hS (.quotMk hη hl hαd hrd had) =>
      have ⟨_, hα'D, hα'T⟩ := hα.at hS hαd (.sort hl) ⟨_, .sortDF⟩
      have ⟨_, hr'D, hr'T⟩ := hr.at hS hrd hα'D.relType ⟨_, Quot.relType_congr hα'T⟩
      have ⟨_, ha'D, ha'T⟩ := ha.at hS had hα'D ⟨_, hα'T⟩
      ⟨_, _, .quotMk hη hl hα'D hr'D ha'D, .quot hη hl hα'D hr'D, .quotMkDF hα'T hr'T ha'T⟩⟩
  | .quotLift pos l₁ l₂ α r β f h a =>
    match hfe : F[pos]? with
    | some (.quot eqPos) => do
      let ⟨hα⟩ ← checkAgainst G α (.sort l₁)
      let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
      let ⟨hβ⟩ ← checkAgainst G β (.sort l₂)
      let ⟨hf⟩ ← checkAgainst G f (.forallE α β)
      let ⟨hh⟩ ← checkAgainst G h (FExpr.compatType eqPos l₂ α r β f)
      let ⟨ha⟩ ← checkAgainst G a (.quot pos l₁ α r)
      pure ⟨β, fun {_ _ _ _ _} hS (.quotLift hη hl₁ hl₂ hαd hrd hβd hfd hhd had) => by
        have ⟨η₀, hη₀, hηeq⟩ := FEnv.Denotes.quot hfe hS.env
        cases hη.symm.trans hη₀
        have ⟨_, hα'D, hα'T⟩ := hα.at hS hαd (.sort hl₁) ⟨_, .sortDF⟩
        have ⟨_, hr'D, hr'T⟩ := hr.at hS hrd hα'D.relType ⟨_, Quot.relType_congr hα'T⟩
        have ⟨_, hβ'D, hβ'T⟩ := hβ.at hS hβd (.sort hl₂) ⟨_, .sortDF⟩
        have ⟨_, hf'D, hf'T⟩ := hf.at hS hfd (.forallE hα'D hβ'D.wkOpen)
          ⟨_, .forallEDF hα'T (hβ'T.wk _) (hβ'T.wk _)⟩
        have ⟨_, hh'D, hh'T⟩ := hh.at hS hhd
          (FExpr.Denotes.compatType hηeq hl₂ hα'D hr'D hβ'D hf'D)
          ⟨_, Quot.compatType_congr (hS.wf.eqBlock _) hα'T hr'T hβ'T hf'T⟩
        have ⟨_, ha'D, ha'T⟩ := ha.at hS had (.quot hη hl₁ hα'D hr'D) ⟨_, .quotDF hα'T hr'T⟩
        exact ⟨_, _, .quotLift hη hl₁ hl₂ hα'D hr'D hβ'D hf'D hh'D ha'D, hβ'D,
          .quotLiftDF hα'T hr'T hβ'T hf'T hh'T ha'T⟩⟩
    | _ => throw (.reject .shape)
  | .quotInd pos l α r β f a => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    let ⟨hβ⟩ ← checkAgainst G β (FExpr.quotMotiveType pos l α r)
    let ⟨hf⟩ ← checkAgainst G f (FExpr.quotMinorType pos l α r β)
    let ⟨ha⟩ ← checkAgainst G a (.quot pos l α r)
    pure ⟨.app β a, fun {_ _ _ _ _} hS (.quotInd hη hl hαd hrd hβd hfd had) =>
      have ⟨_, hα'D, hα'T⟩ := hα.at hS hαd (.sort hl) ⟨_, .sortDF⟩
      have ⟨_, hr'D, hr'T⟩ := hr.at hS hrd hα'D.relType ⟨_, Quot.relType_congr hα'T⟩
      have ⟨_, hβ'D, hβ'T⟩ := hβ.at hS hβd (FExpr.Denotes.quotMotiveType hη hl hα'D hr'D) (by typing)
      have ⟨_, hf'D, hf'T⟩ := hf.at hS hfd (FExpr.Denotes.quotMinorType hη hl hα'D hr'D hβ'D)
        ⟨_, Quot.minorType_congr hα'T hr'T hβ'T⟩
      have ⟨_, ha'D, ha'T⟩ := ha.at hS had (.quot hη hl hα'D hr'D) ⟨_, .quotDF hα'T hr'T⟩
      ⟨_, _, .quotInd hη hl hα'D hr'D hβ'D hf'D ha'D, .app hβ'D ha'D,
        .quotIndDF hα'T hr'T hβ'T hf'T ha'T
          (.appDF (t' := .prop) (.quotDF hα'T hr'T) .sortDF hβ'T ha'T .sortDF)⟩⟩
  | .natLit p num => do
    bounded num
    pure ⟨FExpr.nat p, fun {_ _ _ _ _} _ (.natLit hη) =>
      ⟨_, _, .natLit hη, .nat hη, Expr.natLit_typed _ num⟩⟩
  | .strLit P str => do
    let ⟨tOfNat, hOfNat⟩ ← infer G (.const P.ofNat #[])
    match ← infer G (.const P.ofList #[]) with
    | ⟨.forallE dom cod, hOfList⟩ =>
      match hList : F[P.list]?, hChar : F[P.char]? with
      | some (.inductive ιList IList), some (.inductive ιChar IChar) =>
        let ⟨hcod⟩ ← guardProofOr cod.NoProj (.decline .literal)
        let ⟨h⟩ ← guardProofOr (ιList = List.sig ∧ IList.toFInductive = FList.raw ∧ ιChar = Char.sig ∧
          IChar.level = .succ .zero ∧ tOfNat = .forallE (FExpr.nat P.nat) (FExpr.char P.char) ∧
          dom = FExpr.listChar P ∧ cod.data.looseBVarRange.toNat = 0 ∧ cod.fvarRange ≤ G.size)
          (.decline .literal)
        pure ⟨cod, by
          obtain ⟨rfl, hraw, rfl, hl, rfl, rfl, hc, hr⟩ := h
          exact InferSpec.strLit hOfNat hOfList hList hraw hChar hl hcod hc hr⟩
      | _, _ => throw (.decline .literal)
    | _ => throw (.decline .literal)

partial def inferOnly (G : FCtx) (fe : FExpr) :
    CheckM F ℓ {ft : FExpr // InferOnlySpec F ℓ G fe ft} := do
  if fe matches .fvar _ then return ← inferOnlyCore G fe
  match (← get).inferOnly.get? (G, fe) with
  | some r => return r
  | none => pure ()
  let r ← inferOnlyCore G fe
  modify fun c =>
    { c with inferOnly := c.inferOnly.insert (G, fe) r }
  pure r

partial def inferOnlyArgs (G : FCtx) (f : FExpr) (rev : List FExpr) (ftype : FExpr)
    (hf : InferOnlySpec F ℓ G f (FExpr.instManyRev rev ftype)) :
    (as : List FExpr) → CheckM F ℓ {t : FExpr // InferOnlySpec F ℓ G (FExpr.appList f as) t}
  | [] => pure ⟨FExpr.instManyRev rev ftype, hf⟩
  | a :: as =>
    match ftype, hf with
    | .forallE _ b, hf => inferOnlyArgs G (.app f a) (a :: rev) b hf.appPending as
    | ftype, hf => do
      let ⟨_, b, hpi⟩ ← ensureForall G (FExpr.instManyRev rev ftype)
      inferOnlyArgs G (.app f a) [a] b (hf.app hpi) as

partial def inferOnlyCore (G : FCtx) :
    (fe : FExpr) → CheckM F ℓ {t : FExpr // InferOnlySpec F ℓ G fe t}
  | .app f a => do
    let ⟨(f₀, as), hfe⟩ := (FExpr.app f a).spine
    let ⟨tf, hf⟩ ← inferOnly G f₀
    let ⟨t, h⟩ ← inferOnlyArgs G f₀ [] tf hf as
    pure ⟨t, hfe ▸ h⟩
  | .lam t b => do
    let ⟨(ds, ty), h⟩ ← inferOnlyLamTele G 0 (Nat.zero_le _) (.lam t b)
    pure ⟨FExpr.mkPi G.size ty ds, h⟩
  | .forallE t b => do
    let ⟨l, h⟩ ← inferOnlyPiTele G 0 (Nat.zero_le _) (.forallE t b)
    pure ⟨.sort l, h⟩
  | .letE t v b => inferOnlyLetTele G [] (.letE t v b)
  | .ind pos s ls ps is =>
    match hfe : F[pos]? with
    | some (.inductive _ I) =>
      pure ⟨.sort I.level{ls}, fun {_ _ _ _ _ _} hS hden he => by
        have .ind hls _ _ hη _ hls' _ _ := hden
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        have ⟨_, hl, hleq⟩ := hI.levelInst hls hls'
        refine ⟨_, .sort hl, ?_⟩
        rw [hleq]
        exact he.ind_result.conv he⟩
    | _ => throw (.reject .shape)
  | .ctor pos s c ls ps fds recFds =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .shape)
      let ctor := I.ctor ⟨s, hs⟩ ⟨c, hc⟩
      pure ⟨.ind pos s ls ps (ctor.instTargetIndices ls ps fds), by
        intro ζ E _ Γ _ _ hS hden he
        have hn := hS.size
        subst hn
        have .ctor (η := η) (s' := s') (c' := c') hls hps' hfds' hrecFds' hη hs' hc' hls' hps''
          hfds'' hrecFds'' := hden
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        obtain rfl : s' = ⟨s, hs⟩ := Fin.ext hs'
        obtain rfl : c' = ⟨c, hc⟩ := Fin.ext hc'
        have hcd := hI.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have hpsA : ArgsDenote _ ps _ := ⟨hps', hps''⟩
        have hfdsA : ArgsDenote _ fds _ := ⟨hfds', hfds''⟩
        exact ⟨_, hcd.result hls hls' hpsA hfdsA hη, he.ctor_result.conv he⟩⟩
    | _ => throw (.reject .shape)
  | .recr pos s ls l ps ms mins is maj => do
    let ⟨hsLt⟩ ← guardProofOr (s < ms.size) (.reject .shape)
    pure ⟨FExpr.motiveResult (ms[s]'hsLt) is maj, fun {_ _ _ _ _ _} _ hden he => by
      have .recr (s' := s') _ _ _ _ his' _ hs' _ _ _ hms'' _ his'' hmajd := hden
      subst hs'
      exact ⟨_, (hms'' s').motiveResult ⟨his', his''⟩ hmajd, he.recr_result.conv he⟩⟩
  | .quot pos l α r =>
    pure ⟨.sort l, fun {_ _ _ _ _ _} _ (.quot _ hl _ _) he =>
      ⟨_, .sort hl, he.quot_inv.conv he⟩⟩
  | .quotMk pos l α r a =>
    pure ⟨.quot pos l α r, fun {_ _ _ _ _ _} _ (.quotMk hη hl hαd hrd _) he =>
      ⟨_, .quot hη hl hαd hrd, he.quotMk_inv.conv he⟩⟩
  | .quotLift pos l₁ l₂ α r β f h a =>
    pure ⟨β, fun {_ _ _ _ _ _} _ (.quotLift _ _ _ _ _ hβd _ _ _) he =>
      ⟨_, hβd, he.quotLift_inv.conv he⟩⟩
  | .quotInd pos l α r β f a =>
    pure ⟨.app β a, fun {_ _ _ _ _ _} _ (.quotInd _ _ _ _ hβd _ had) he =>
      ⟨_, .app hβd had, he.quotInd_inv.conv he⟩⟩
  | .proj pos s idx e => do
    let ⟨te, hte⟩ ← inferOnly G e
    let ⟨ft, hp⟩ ← inferProj G pos s idx e te false
    pure ⟨ft, fun {_ _ _ _ _ _} hS hden he => by
      have .proj (ls' := ls') (ps' := ps') hstruct hη hs hidx hed := hden
      have he' := he
      rw [Inductive.IsStructure.projTerm_eq_recr] at he'
      have .recr _ _ _ _ _ _ hmajw _ := he'.generation
      have ⟨_, hted, hety⟩ := hte hS hed hmajw.right
      have ⟨_, _, hproj, htd, hty⟩ := hp hS hden hed hted hety
      have hd := FExpr.Denotes.proj (ls' := ls') (ps' := ps') hstruct hη hs hidx hed
      exact ⟨_, htd, (FExpr.Denotes.defeq hS.wf hS.ctxWF hproj hd hty he).right⟩⟩
  | fe => do
    let ⟨ft, h⟩ ← inferCore G fe
    pure ⟨ft, h.toOnly⟩

partial def inferLamTele (G : FCtx) (k : Nat) (hk : k ≤ G.size) :
    (fe : FExpr) →
    CheckM F ℓ {r : List FExpr × FExpr //
      InferSpec F ℓ G fe (FExpr.mkPi G.size r.2 r.1) k}
  | .lam t b => do
    let t' := t.openBVars (G.size - k) k
    let ⟨_, htt⟩ ← inferSortedLevel G t'
    let ⟨G', hG'⟩ ← pushCtx F ℓ G t'
    let ⟨(ds, ty), hr⟩ ← inferLamTele G' (k + 1) (by subst hG'; simp; omega) b
    pure ⟨(t' :: ds, ty), InferSpec.lam hk htt (hG' ▸ hr)⟩
  | fe => do
    let ⟨ty, h⟩ ← infer G (fe.openBVars (G.size - k) k)
    pure ⟨([], ty), InferSpec.base hk h⟩

partial def inferPiTele (G : FCtx) (k : Nat) (hk : k ≤ G.size) :
    (fe : FExpr) → CheckM F ℓ {l : FLevel // InferSpec F ℓ G fe (.sort l) k}
  | .forallE t b => do
    let t' := t.openBVars (G.size - k) k
    let ⟨l₁, htt⟩ ← inferSortedLevel G t'
    let ⟨G', hG'⟩ ← pushCtx F ℓ G t'
    let ⟨l₂, hr⟩ ← inferPiTele G' (k + 1) (by subst hG'; simp; omega) b
    pure ⟨.imax l₁ l₂, InferSpec.pi hk htt (hG' ▸ hr)⟩
  | fe => do
    let ⟨l, h⟩ ← inferSortedLevel G (fe.openBVars (G.size - k) k)
    pure ⟨l, InferSpec.base hk h⟩

partial def inferOnlyLamTele (G : FCtx) (k : Nat) (hk : k ≤ G.size) :
    (fe : FExpr) →
    CheckM F ℓ {r : List FExpr × FExpr //
      InferOnlySpec F ℓ G fe (FExpr.mkPi G.size r.2 r.1) k}
  | .lam t b => do
    let t' := t.openBVars (G.size - k) k
    let ⟨G', hG'⟩ ← pushCtx F ℓ G t'
    let ⟨(ds, ty), hr⟩ ← inferOnlyLamTele G' (k + 1) (by subst hG'; simp; omega) b
    pure ⟨(t' :: ds, ty), fun {_ _ _ _ _ _} hS hden he => by
      subst hG'
      have hn := hS.size
      subst hn
      have .lam htd hbd := hden
      have hd := htd.openBVars (base := G.size - k) (by omega)
      have ⟨_, ⟨_, hts⟩, hb', _⟩ := he.lam_inv
      have ⟨_, htb', hbty⟩ := hr (hS.snoc hd hts) hbd hb'
      have ⟨_, htb''⟩ := hbty.regular
      simp only [Array.size_push] at htb'
      exact ⟨_, .forallE hd (htb'.abstractAt (by omega)), .lamDF hts htb'' htb'' hbty hbty⟩⟩
  | fe => do
    let ⟨ty, h⟩ ← inferOnly G (fe.openBVars (G.size - k) k)
    pure ⟨([], ty), fun {_ _ _ _ _ _} hS hden he => by
      have hn := hS.size
      subst hn
      exact h hS (hden.openBVars (by omega)) he⟩

partial def inferOnlyLetTele (G : FCtx) (rev : List FExpr) :
    (fe : FExpr) →
    CheckM F ℓ {ty : FExpr // InferOnlySpec F ℓ G (FExpr.instManyRev rev fe) ty}
  | .letE _ v b => do
    let ⟨r, hr⟩ ← inferOnlyLetTele G (FExpr.instManyRev rev v :: rev) b
    pure ⟨r, InferOnlySpec.letPending hr⟩
  | fe => inferOnly G (FExpr.instManyRev rev fe)

partial def inferOnlyPiTele (G : FCtx) (k : Nat) (hk : k ≤ G.size) :
    (fe : FExpr) → CheckM F ℓ {l : FLevel // InferOnlySpec F ℓ G fe (.sort l) k}
  | .forallE t b => do
    let t' := t.openBVars (G.size - k) k
    let ⟨l₁, htt⟩ ← inferOnlySortedLevel G t'
    let ⟨G', hG'⟩ ← pushCtx F ℓ G t'
    let ⟨l₂, hr⟩ ← inferOnlyPiTele G' (k + 1) (by subst hG'; simp; omega) b
    pure ⟨.imax l₁ l₂, fun {_ _ _ _ _ _} hS hden he => by
      subst hG'
      have hn := hS.size
      subst hn
      have .forallE htd hbd := hden
      have hd := htd.openBVars (base := G.size - k) (by omega)
      have ⟨⟨_, ht₀⟩, ⟨_, hb₀⟩⟩ := he.forallE_inv
      have ⟨_, .sort hl₁', hts⟩ := htt hS hd ht₀
      have ⟨_, .sort hl₂', hbs⟩ := hr (hS.snoc hd hts) hbd hb₀
      exact ⟨_, .sort (.imax hl₁' hl₂'), .forallEDF hts hbs hbs⟩⟩
  | fe => do
    let ⟨l, h⟩ ← inferOnlySortedLevel G (fe.openBVars (G.size - k) k)
    pure ⟨l, fun {_ _ _ _ _ _} hS hden he => by
      have hn := hS.size
      subst hn
      exact h hS (hden.openBVars (by omega)) he⟩

partial def isTypeEqOpen (G : FCtx) (k : Nat) (hk : k ≤ G.size) (ft₁ ft₂ : FExpr) :
    CheckM F ℓ (PLift (TypeEqSpec F ℓ G ft₁ ft₂ k)) := do
  if heq : ft₁ = ft₂ then
    return ⟨fun {_ _ _ _ _ _} hS hd₁ hd₂ ⟨_, ht₁⟩ ⟨_, ht₂⟩ => by
      subst heq
      exact .ofDefEq (FExpr.Denotes.defeq hS.wf hS.ctxWF hd₁ hd₂ ht₁ ht₂)⟩
  let ⟨h⟩ ← checkTypeEq G (ft₁.openBVars (G.size - k) k) (ft₂.openBVars (G.size - k) k)
  pure ⟨fun {_ _ _ _ _ _} hS hd₁ hd₂ ht₁ ht₂ => by
    have hn := hS.size
    subst hn
    exact h hS (hd₁.openBVars (by omega)) (hd₂.openBVars (by omega)) ht₁ ht₂⟩

partial def isDefEqPiTele (G : FCtx) (k : Nat) (hk : k ≤ G.size) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (TypeEqSpec F ℓ G fe₁ fe₂ k))
  | .forallE t₁ b₁, .forallE t₂ b₂ => do
    let ⟨hdom⟩ ← isTypeEqOpen G k hk t₁ t₂
    let ⟨G', hG'⟩ ← pushCtx F ℓ G (t₁.openBVars (G.size - k) k)
    let ⟨hcod⟩ ← isDefEqPiTele G' (k + 1) (by subst hG'; simp; omega) b₁ b₂
    pure ⟨TypeEqSpec.forallE hk hdom (hG' ▸ hcod)⟩
  | fe₁, fe₂ => isTypeEqOpen G k hk fe₁ fe₂

partial def isDefEqLamTele (G : FCtx) (k : Nat) (hk : k ≤ G.size) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂ k))
  | .lam t₁ b₁, .lam t₂ b₂ => do
    let ⟨hdom⟩ ← isTypeEqOpen G k hk t₁ t₂
    let ⟨G', hG'⟩ ← pushCtx F ℓ G (t₁.openBVars (G.size - k) k)
    let ⟨hbody⟩ ← isDefEqLamTele G' (k + 1) (by subst hG'; simp; omega) b₁ b₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      subst hG'
      have hn := hS.size
      subst hn
      have .lam hdt₁ hb₁ := hd₁
      have .lam hdt₂ hb₂ := hd₂
      have ⟨_, ht₁, hb₁', hchain₁⟩ := he₁.lam_inv
      have ⟨_, ht₂, hb₂', _⟩ := he₂.lam_inv
      have hd := hdom hS hdt₁ hdt₂ ht₁ ht₂
      have ⟨_, ht₁'⟩ := ht₁
      have hb₂'' := Defeq.snocConvTy hd.symm hb₂'
      have hb := hbody (hS.snoc (hdt₁.openBVars (by omega)) ht₁') hb₁ hb₂ hb₁' hb₂''
      exact hchain₁.symm.conv (hd.lam_congr hb)⟩
  | fe₁, fe₂ => do
    let ⟨h⟩ ← isDefEq G (fe₁.openBVars (G.size - k) k) (fe₂.openBVars (G.size - k) k)
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have hn := hS.size
      subst hn
      exact h hS (hd₁.openBVars (by omega)) (hd₂.openBVars (by omega)) he₁ he₂⟩

partial def ensureSort (G : FCtx) (ft : FExpr) :
    CheckM F ℓ {l : FLevel // SortSpec F ℓ G ft l} := do
  let ⟨.sort l, hred⟩ ← whnf G ft | throw (.reject .notSort)
  pure ⟨l, fun {_ _ _ _ _} hS htd ⟨_, htu⟩ =>
    have ⟨_, .sort hl, hr⟩ := hred hS htd htu
    ⟨_, hl, .ofDefEq hr⟩⟩

partial def ensureForall (G : FCtx) (ft : FExpr) :
    CheckM F ℓ ((ft₁ : FExpr) × {b : FExpr // ForallSpec F ℓ G ft ft₁ b}) := do
  let ⟨.forallE ft₁ b, hred⟩ ← whnf G ft | throw (.reject .notForall)
  pure ⟨ft₁, b, fun {_ _ _ _ _} hS htd ⟨_, htu⟩ =>
    have ⟨_, .forallE ht₁ hb, hr⟩ := hred hS htd htu
    ⟨_, _, ht₁, hb, .ofDefEq hr⟩⟩

partial def checkParams (G : FCtx) (ι : IndSig) (fI : FBlock ι) (us : Array FLevel) (ps : FCtx) :
    CheckM F ℓ (PLift (∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄
      ⦃I : Inductive ζ ι⦄ ⦃ls : Fin ι.nlevels → RawLevel ℓ⦄ ⦃σ : Subst ζ ℓ ι.nparams n⦄
      (hus : us.size = ι.nlevels),
      Sem F G E Γ → FInductive.Denotes E fI I → Metalean.InductiveWF E I →
      (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls i)) →
      (hσ : ArgsDenote E ps σ) →
      ∃ e : Subst ζ ℓ ι.nparams n, (∀ p, FExpr.Denotes E 0
        (ps[p.val]'(hσ.size.symm ▸ p.isLt)) (e p)) ∧
        ∀ p, E[Γ] ⊢ e p : I.paramType (⟦ls ·⟧) e p)) := do
  let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
  let h ← Fin.sequenceM fun p : Fin ι.nparams =>
    checkAgainst G ps[p.cast hps.symm] (fI.paramType us ps (p.cast fI.paramsSize.symm))
  pure ⟨fun {_ _ _ _ I ls _} hus hS hI hB hus' hσ =>
    CheckSpec.fixArgs hS hps (fun e p => I.paramType (⟦ls ·⟧) e p) hσ.denotes
      (fun _ he p => hI.paramType hus hus' ⟨hps, he⟩ p)
      (fun _ p h => Inductive.paramType_isType hB p h) h.down⟩

partial def checkIdx (G : FCtx) (ι : IndSig) (fI : FBlock ι) (s : Fin ι.nsorts)
    (us : Array FLevel) (ps is : FCtx) (his : is.size = ι.nindices s) :
    CheckM F ℓ (PLift (IdxSpec F ℓ G ι fI s us ps is)) := do
  let h ← Fin.sequenceM fun i : Fin (ι.nindices s) =>
    checkAgainst G is[i.cast his.symm]
      (fI.indexType us ps (s.cast fI.indicesSize.symm) is (i.cast (fI.indexSize s).symm))
  pure ⟨fun {_ _ _ _ I ls' σ _} hus hS hI hidx hus' hps hσ his₀ =>
    have ⟨is', hisD, hisT⟩ := CheckSpec.fixArgs hS his₀.size
      (fun e i => I.indexType (⟦ls' ·⟧) s σ e i) his₀.denotes
      (fun _ he i => hI.indexType hus hus' hps s ⟨his₀.size, he⟩ i)
      (fun _ i he => Inductive.indexType_isType hidx i hS.ctxWF hσ he)
      h.down
    ⟨is', ⟨his₀.size, hisD⟩, hisT⟩⟩

partial def checkAgainst (G : FCtx) (fe ft : FExpr) :
    CheckM F ℓ (PLift (CheckSpec F ℓ G fe ft)) := do
  let ⟨te, he⟩ ← infer G fe
  let ⟨hconv⟩ ← checkTypeEq G te ft
  pure ⟨CheckSpec.ofInfer he hconv⟩

partial def checkTyped (G : FCtx) (fe ft : FExpr) :
    CheckM F ℓ (PLift (TypedSpec F ℓ G fe ft)) := do
  let ⟨_, htt⟩ ← inferSortedLevel G ft
  let ⟨hc⟩ ← checkAgainst G fe ft
  pure ⟨TypedSpec.ofCheck htt hc⟩

partial def checkTypeEq (G : FCtx) (ft₁ ft₂ : FExpr) :
    CheckM F ℓ (PLift (TypeEqSpec F ℓ G ft₁ ft₂)) := do
  let ⟨hc⟩ ← isDefEq G ft₁ ft₂
  pure ⟨fun {_ _ _ _ _ _} hS hd₁ hd₂ ⟨_, ht₁⟩ ⟨_, ht₂⟩ => .ofDefEq (hc hS hd₁ hd₂ ht₁ ht₂)⟩

partial def isDefEq (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if heq : fe₁ = fe₂ then return ⟨heq ▸ DefEqSpec.refl fe₁⟩
  if let some ⟨G₀, _, _, hx, hr₁, hr₂, hc₁, hc₂, hi₁, hi₂⟩ ← prefixDefEq G fe₁ fe₂ then
    let ⟨h⟩ ← isDefEq G₀ fe₁ fe₂
    return ⟨h.extend hr₁ hr₂ hc₁ hc₂ hi₁ hi₂ hx⟩
  if let some h ← succeededBefore G fe₁ fe₂ then return h
  let r ← isDefEqMain G fe₁ fe₂
  modify fun c =>
    { c with defEq := c.defEq.insert (G, fe₁, fe₂) r }
  pure r

partial def quickDefEq (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  if heq : fe₁ = fe₂ then return some ⟨heq ▸ DefEqSpec.refl fe₁⟩
  if let some h ← succeededBefore G fe₁ fe₂ then return some h
  quickDefEqKind G fe₁ fe₂

partial def quickDefEqKind (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂)))
  | .lam t₁ b₁, .lam t₂ b₂ => some <$> isDefEqCore G (.lam t₁ b₁) (.lam t₂ b₂)
  | .forallE t₁ b₁, .forallE t₂ b₂ => some <$> isDefEqCore G (.forallE t₁ b₁) (.forallE t₂ b₂)
  | .sort l₁, .sort l₂ => some <$> isDefEqCore G (.sort l₁) (.sort l₂)
  | .ind pos₁ s₁ ls₁ ps₁ is₁, .ind pos₂ s₂ ls₂ ps₂ is₂ =>
    some <$> isDefEqCore G (.ind pos₁ s₁ ls₁ ps₁ is₁) (.ind pos₂ s₂ ls₂ ps₂ is₂)
  | .natLit p₁ num₁, .natLit p₂ num₂ => do
    if h : p₁ = p₂ ∧ num₁ = num₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    throw (.reject .notDefEq)
  | .strLit P₁ str₁, .strLit P₂ str₂ => do
    if h : P₁ = P₂ ∧ str₁ = str₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    throw (.reject .notDefEq)
  | _, _ => pure none

partial def isDefEqMain (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let some h ← tryProofIrrel G fe₁ fe₂ then return h
  if let some h ← quickDefEqKind G fe₁ fe₂ then return h
  if fe₁.fvarRange == 0 && isBoolTrue F fe₂ then
    let ⟨fe₃, hr⟩ ← whnf G fe₁
    if heq : fe₃ = fe₂ then
      return ⟨DefEqSpec.ofRedSpec hr (RedSpec.refl fe₂) (heq ▸ DefEqSpec.refl fe₃)⟩
  let ⟨fe₃, hr₁⟩ ← whnfCore G true fe₁
  let ⟨fe₄, hr₂⟩ ← whnfCore G true fe₂
  if !(FExpr.ptrEq fe₃ fe₁ && FExpr.ptrEq fe₄ fe₂) then
    if let some ⟨h⟩ ← quickDefEq G fe₃ fe₄ then return ⟨h.ofRedSpec hr₁ hr₂⟩
  let ⟨h⟩ ← isDefEqReduced G fe₃ fe₄
  pure ⟨h.ofRedSpec hr₁ hr₂⟩

partial def isDefEqReduced (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  match ← lazyDelta G true fe₁ fe₂ with
  | .eq h => pure ⟨h⟩
  | .stuck fe₃ fe₄ hr₁ hr₂ => do
    let ⟨h⟩ ← isDefEqStuck G fe₃ fe₄
    pure ⟨h.ofRedSpec hr₁ hr₂⟩

partial def reduceProjCtor (G : FCtx) (pos s idx : Nat) {e₁ : FExpr} :
    (struct : {e₂ : FExpr // RedSpec F ℓ G e₁ e₂}) →
    Option {fe : FExpr // RedSpec F ℓ G (.proj pos s idx e₁) fe}
  | ⟨.ctor pos₂ s₂ _ _ _ fds _, h⟩ =>
    if hsel : pos₂ = pos ∧ s₂ = s ∧ idx < fds.size then
      some ⟨fds[idx]'hsel.2.2, RedSpec.trans (RedSpec.frame (.proj pos s idx) h)
        (RedSpec.projCtor hsel.1 hsel.2.1 hsel.2.2)⟩
    else none
  | _ => none

partial def reduceProjCore (G : FCtx) (pos s idx : Nat) {e₁ : FExpr} :
    {e₂ : FExpr // RedSpec F ℓ G e₁ e₂} →
    CheckM F ℓ (Option {fe : FExpr // RedSpec F ℓ G (.proj pos s idx e₁) fe})
  | ⟨.strLit P str, hr⟩ => do
    let ⟨e₂, h⟩ ← whnf G (FExpr.strLitExpand P str)
    pure (reduceProjCtor G pos s idx ⟨e₂, hr.trans (RedSpec.trans RedSpec.strLit h)⟩)
  | r => pure (reduceProjCtor G pos s idx r)

partial def lazyDeltaProj (G : FCtx) (pos s idx : Nat) (e₁ e₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G (.proj pos s idx e₁) (.proj pos s idx e₂))) := do
  match ← lazyDelta G false e₁ e₂ with
  | .eq h => pure ⟨h.proj⟩
  | .stuck e₃ e₄ hr₁ hr₂ => do
    if let some ⟨f₁, hf₁⟩ ← reduceProjCore G pos s idx ⟨e₃, hr₁⟩ then
      if let some ⟨f₂, hf₂⟩ ← reduceProjCore G pos s idx ⟨e₄, hr₂⟩ then
        let ⟨h⟩ ← isDefEq G f₁ f₂
        return ⟨h.ofRedSpec hf₁ hf₂⟩
    let ⟨h⟩ ← isDefEq G e₃ e₄
    pure ⟨(h.ofRedSpec hr₁ hr₂).proj⟩

partial def tryLazyDeltaProj (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂)))
  | .proj pos₁ s₁ idx₁ e₁, .proj pos₂ s₂ idx₂ e₂ => do
    if hsame : pos₂ = pos₁ ∧ s₂ = s₁ ∧ idx₂ = idx₁ then
      tryCatch (do
        let ⟨h⟩ ← lazyDeltaProj G pos₁ s₁ idx₁ e₁ e₂
        pure (some ⟨by obtain ⟨rfl, rfl, rfl⟩ := hsame; exact h⟩)) fun _ => pure none
    else pure none
  | _, _ => pure none

partial def isDefEqStuck (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let some h ← tryLazyDeltaProj G fe₁ fe₂ then return h
  let ⟨fe₃, hr₁⟩ ← whnfCore G false fe₁
  let ⟨fe₄, hr₂⟩ ← whnfCore G false fe₂
  if !(FExpr.ptrEq fe₃ fe₁ && FExpr.ptrEq fe₄ fe₂) then
    let ⟨h⟩ ← isDefEq G fe₃ fe₄
    return ⟨h.ofRedSpec hr₁ hr₂⟩
  isDefEqCore G fe₁ fe₂ <|> isDefEqStruct G fe₁ fe₂ <|> isDefEqUnitLike G fe₁ fe₂

partial def toCtorWhenK (G : FCtx) (pos s : Nat) (maj : FExpr) :
    CheckM F ℓ {maj₂ : FExpr // RedSpec F ℓ G maj maj₂} := do
  match hfe : F[pos]? with
  | some (.inductive ι I) =>
    let some ⟨hK⟩ := KTarget.check ι I s | return ⟨maj, RedSpec.refl maj⟩
    let ⟨ft, ht⟩ ← inferOnly G maj
    let ⟨ft₂, hr⟩ ← whnf G ft
    match hq : ft₂ with
    | .ind pos₂ s₂ ls ps is =>
      if hsame : pos₂ = pos ∧ s₂ = s then
        let fctor := I.ctor ⟨s, hK.sort⟩ ⟨0, by rw [hK.ctor]; exact Nat.zero_lt_one⟩
        let ctorTy : FExpr := .ind pos s ls ps (fctor.instTargetIndices ls ps #[])
        match ← tryCatch (some <$> isDefEq G (.ind pos₂ s₂ ls ps is) ctorTy) fun _ => pure none with
        | none => return ⟨maj, RedSpec.refl maj⟩
        | some ⟨hc⟩ =>
          return ⟨.ctor pos s 0 ls ps #[] #[], fun {ζ E n Γ _ _} hS hd he => by
            obtain ⟨rfl, rfl⟩ := hsame
            have ⟨_, hdt, hty⟩ := ht hS hd he
            have ⟨_, htu⟩ := hty.regular
            have hred : RedSpec F ℓ G ft (.ind pos₂ s₂ ls ps is) := hq ▸ hr
            have ⟨_, hdI, hTc⟩ := hred hS hdt htu
            have .ind (ls' := ls') (ps' := ps') hls hps' his' hη hs' hls' hps'' his'' := hdI
            have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
            cases hη.symm.trans hη₀
            obtain rfl : _ = (⟨s₂, hK.sort⟩ : Fin ι.nsorts) := Fin.ext hs'
            have hcd := hI.ctors ⟨s₂, hK.sort⟩ ⟨0, by rw [hK.ctor]; exact Nat.zero_lt_one⟩
            have hfE : IsEmpty (Fin (ι.ctors ⟨s₂, hK.sort⟩ ⟨0, _⟩).nfields) :=
              ⟨fun f => (hK.fields ▸ f : Fin 0).elim0⟩
            have hrE : IsEmpty (Fin (ι.ctors ⟨s₂, hK.sort⟩ ⟨0, _⟩).nrecFields) :=
              ⟨fun r => (hK.recFields ▸ r : Fin 0).elim0⟩
            have hmajT := (TypeEq.ofDefEq hTc).conv hty
            have ⟨_, hindTy⟩ := hmajT.regular
            have .ind hsortEq hpsw _ := hindTy.generation
            have hB := (hS.wf.entryWF η₀).block
            have hpsT p := Inductive.paramType_conv hB p hpsw
            have hpsA : ArgsDenote _ ps _ := ⟨hps', hps''⟩
            have hfdsA : ArgsDenote E (#[] : Array FExpr)
                (fun f => hfE.elim f : Fin _ → Expr ζ ℓ n) :=
              ⟨by simp [hK.fields], fun f => hfE.elim f⟩
            have hctorD : FExpr.Denotes _ 0 (.ctor pos₂ s₂ 0 ls ps #[] #[])
                (.ctor η₀ ⟨s₂, hK.sort⟩ ⟨0, _⟩ (⟦ls' ·⟧) ps' (fun f => hfE.elim f)
                  fun r => hrE.elim r) :=
              .ctor hls hps' (by simp [hK.fields]) (by simp [hK.recFields]) hη rfl rfl hls' hps''
                (fun f => hfE.elim f) (fun r => hrE.elim r)
            have htyD := hcd.result hls hls' hpsA hfdsA hη
            have hctorT := Defeq.ctor_congr (fds₁ := hfE.elim) (fds₂ := hfE.elim)
              (recFds₁ := hrE.elim) (recFds₂ := hrE.elim) hB hpsT hfE.elim hrE.elim
            have ⟨_, hctorTyT⟩ := hctorT.regular
            have hcc := hc hS (.ind hls hps' his' hη rfl hls' hps'' his'') htyD hindTy hctorTyT
            have hctor₂ := (TypeEq.ofDefEq hcc).symm.conv hctorT
            have ⟨l₀, hl₀, hl₀'⟩ := hI.level
            rw [hK.level] at hl₀
            have hzero : (E.get η₀).block.level{fun p : Param ι.nlevels =>
                (⟦ls' p⟧ : Level ℓ)} = Level.zero := by
              rw [← hl₀', hl₀.eq_zero]
              exact Level.inst_zero _
            rw [hzero] at hsortEq
            have hprop := hsortEq.conv hindTy
            have hm := Defeq.proofIrrel hprop hmajT hctor₂
            exact ⟨_, hctorD, Defeq.retype hS.wf hS.ctxWF hm he⟩⟩
      else return ⟨maj, RedSpec.refl maj⟩
    | _ => return ⟨maj, RedSpec.refl maj⟩
  | _ => return ⟨maj, RedSpec.refl maj⟩

partial def majorToCtor (G : FCtx) (pos s : Nat) :
    (maj : FExpr) → CheckM F ℓ {maj₂ : FExpr // RedSpec F ℓ G maj maj₂}
  | .natLit p num => do
    let ⟨maj₂, h⟩ := litToCtor F G.size (.natLit p num)
    pure ⟨maj₂, RedSpec.ofRed h⟩
  | .strLit P str => do
    let ⟨maj₂, h⟩ ← whnf G (FExpr.strLitExpand P str)
    pure ⟨maj₂, RedSpec.trans RedSpec.strLit h⟩
  | maj => etaMajor G pos s maj

partial def etaMajor (G : FCtx) (pos s : Nat) (maj : FExpr) :
    CheckM F ℓ {maj' : FExpr // RedSpec F ℓ G maj maj'} := do
  match F[pos]? with
  | some (.inductive _ I) =>
    if maj matches .ctor .. || !I.isStructure s 0 then
      return ⟨maj, RedSpec.refl maj⟩
    match ← etaStruct G maj with
    | some r => pure r
    | none => pure ⟨maj, RedSpec.refl maj⟩
  | _ => pure ⟨maj, RedSpec.refl maj⟩

partial def etaStruct (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}) :=
  tryCatch (some <$> etaStructCore G fe₁) fun _ => pure none

partial def etaStructCore (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} := do
  if fe₁ matches .ctor .. then throw (Failure.reject .notDefEq)
  let ⟨ft, ht⟩ ← inferOnly G fe₁
  let ⟨ft₂, hred⟩ ← whnf G ft
  match hq : ft₂ with
  | .ind pos s ls ps is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hstruct⟩ ← guardProofOr (I.isStructure s 0 = true) (Failure.reject .notDefEq)
      let ⟨hsc⟩ ← guardProofOr (s < I.ctors.size) (Failure.reject .notDefEq)
      let ⟨hcc⟩ ← guardProofOr (0 < (I.ctors[s]'hsc).size) (Failure.reject .notDefEq)
      let ctor := (I.ctors[s]'hsc)[0]'hcc
      let ⟨hsI⟩ ← guardProofOr (s < I.indices.size) (Failure.reject .notDefEq)
      let ⟨hps⟩ ← guardProofOr (ps.size = I.params.size) (Failure.reject .notDefEq)
      pure ⟨ctor.rebuildTerm pos s ls ps fe₁,
        fun {_ _ _ _ _ _} hS hd₁ he₁ => by
          have hn := hS.size
          subst hn
          have hred' : RedSpec F ℓ G ft (.ind pos s ls ps is) := hq ▸ hred
          have ⟨_, hdt, hty⟩ := ht hS hd₁ he₁
          have ⟨u, htu⟩ := hty.regular
          have ⟨_, .ind hls hps' his' hη hs' hls' hps'' his'', hc⟩ := hred' hS hdt htu
          have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
          cases hη.symm.trans hη₀
          subst hs'
          have hc0 : 0 < ι.nctors _ := hI.ctorsRow _ ▸ hcc
          have hstruct' := hI.isStructure _ ⟨0, hc0⟩ hstruct
          have hcd := hI.ctors _ ⟨0, hc0⟩
          have hpsA : ArgsDenote _ ps _ := ⟨hps', hps''⟩
          have hind := (TypeEq.ofDefEq hc).conv hty
          have ⟨_, hindTy⟩ := hind.regular
          have .ind _ hpsw _ := hindTy.generation
          have hpsT' p := Inductive.paramType_conv (hS.wf.entryWF η₀).block p hpsw
          have heta := Slow.structure_eta hstruct' hS.wf hS.ctxWF hpsT' hind
          exact ⟨_, FCtor.Denotes.rebuildTerm hls hls' hpsA hη hstruct' hd₁ hcd,
            Defeq.retype hS.wf hS.ctxWF heta he₁⟩⟩
    | _ => throw (Failure.reject .notDefEq)
  | _ => throw (Failure.reject .notDefEq)

partial def isDefEqStruct (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) :=
  (do
    unless fe₁ matches .ctor .. do throw (.reject .notDefEq)
    let ⟨fe₃, hη⟩ ← etaStructCore G fe₂
    let ⟨hc⟩ ← isDefEq G fe₁ fe₃
    pure ⟨hc.ofRedSpec (RedSpec.refl _) hη⟩) <|>
  do
    unless fe₂ matches .ctor .. do throw (.reject .notDefEq)
    let ⟨fe₃, hη⟩ ← etaStructCore G fe₁
    let ⟨hc⟩ ← isDefEq G fe₃ fe₂
    pure ⟨hc.ofRedSpec hη (RedSpec.refl _)⟩

partial def isDefEqUnitLike (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let some h ← tryProofIrrel G fe₁ fe₂ then return h
  let ⟨ft₁, ht₁⟩ ← inferOnly G fe₁
  let ⟨ft₂, ht₂⟩ ← inferOnly G fe₂
  let ⟨ft, hred⟩ ← whnf G ft₁
  match hq : ft with
  | .forallE dom cod =>
    let ⟨hteq⟩ ← checkTypeEq G ft₁ ft₂
    let ⟨G', hG⟩ ← pushCtx F ℓ G dom
    let ⟨hb⟩ ← isDefEqUnitLike G' (.app fe₁ (.fvar G.size)) (.app fe₂ (.fvar G.size))
    pure ⟨fun {ζ E n Γ e₁ e₂ _ _} hS hd₁ hd₂ he₁ he₂ => by
      subst hG
      have hn := hS.size
      subst hn
      have ⟨_, hdt₁, hty₁⟩ := ht₁ hS hd₁ he₁
      have ⟨_, hdt₂, hty₂⟩ := ht₂ hS hd₂ he₂
      have ⟨_, htu⟩ := hty₁.regular
      have hred' : RedSpec F ℓ G ft₁ (.forallE dom cod) := hq ▸ hred
      have ⟨_, .forallE (t' := t) hdom _, hc⟩ := hred' hS hdt₁ htu
      have hteq' := hteq hS hdt₁ hdt₂ hty₁.regular hty₂.regular
      have hf₁ := (TypeEq.ofDefEq hc).conv hty₁
      have hf₂ := (TypeEq.ofDefEq hc).conv (hteq'.symm.conv hty₂)
      have ⟨⟨_, hd⟩, ⟨_, ht⟩⟩ := hc.right.forallE_inv
      have hΔ := hS.snoc hdom hd
      have hv : FExpr.Denotes (ℓ := ℓ) E 0 (.fvar G.size) (.var (Fin.last G.size)) :=
        .fvar (by omega)
      have heq := hb hΔ (.app hd₁.wk hv) (.app hd₂.wk hv)
        (Ctx.pi_applyBound (Δ := .snoc .nil t) hΔ.ctxWF hf₁)
        (Ctx.pi_applyBound (Δ := .snoc .nil t) hΔ.ctxWF hf₂)
      have hw := hd.wk t
      have hη₁ := Defeq.eta hd ht (by simpa [Expr.wk] using hw)
        (by simpa [Expr.wk] using hf₁.wk t) hf₁
      have hη₂ := Defeq.eta hd ht (by simpa [Expr.wk] using hw)
        (by simpa [Expr.wk] using hf₂.wk t) hf₂
      exact Defeq.retype hS.wf hS.ctxWF
        (hη₁.symm.trans ((Defeq.lamDF hd ht ht heq heq).trans hη₂)) he₁⟩
  | .ind pos s ls ps is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hstruct⟩ ← guardProofOr (I.isStructure s 0 = true) (Failure.reject .notDefEq)
      let ⟨hsc⟩ ← guardProofOr (s < I.ctors.size) (Failure.reject .notDefEq)
      let ⟨hcc⟩ ← guardProofOr (0 < (I.ctors[s]'hsc).size) (Failure.reject .notDefEq)
      let ctor := (I.ctors[s]'hsc)[0]'hcc
      let ⟨hteq⟩ ← checkTypeEq G ft₁ ft₂
      let ⟨hf⟩ ← Fin.sequenceM fun f : Fin ctor.ordinary.size =>
        isDefEqUnitLike G (.proj pos s f.val fe₁) (.proj pos s f.val fe₂)
      pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
        have hn := hS.size
        subst hn
        have ⟨_, hdt₁, hty₁⟩ := ht₁ hS hd₁ he₁
        have ⟨_, hdt₂, hty₂⟩ := ht₂ hS hd₂ he₂
        have ⟨u, htu⟩ := hty₁.regular
        have hred' : RedSpec F ℓ G ft₁ (.ind pos s ls ps is) := hq ▸ hred
        have ⟨_, .ind hls hps' his' hη hs' hls' hps'' his'', hc⟩ := hred' hS hdt₁ htu
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        subst hs'
        have hc0 : 0 < ι.nctors _ := hI.ctorsRow _ ▸ hcc
        have hstruct' := hI.isStructure _ ⟨0, hc0⟩ hstruct
        have hcd := hI.ctors _ ⟨0, hc0⟩
        have hind₁ := (TypeEq.ofDefEq hc).conv hty₁
        have ⟨_, hindTy⟩ := hind₁.regular
        have .ind _ hpsw _ := hindTy.generation
        have hpsT' p := Inductive.paramType_conv (hS.wf.entryWF η₀).block p hpsw
        have hteq' := hteq hS hdt₁ hdt₂ hty₁.regular hty₂.regular
        have hind₂ := (TypeEq.ofDefEq hc).conv (hteq'.symm.conv hty₂)
        have hη₁ := Slow.structure_eta hstruct' hS.wf hS.ctxWF hpsT' hind₁
        have hη₂ := Slow.structure_eta hstruct' hS.wf hS.ctxWF hpsT' hind₂
        have heq := EqWhenTyped.ctor hS.wf hS.ctxWF
          (fun _ {_ _} h _ => h)
          (fun f {_ _} => hf (f.cast hcd.ordinarySize.symm) hS
            (.proj hstruct' hη rfl rfl hd₁) (.proj hstruct' hη rfl rfl hd₂))
          hstruct'.no_recursive.elim hη₁.right hη₂.right
        exact Defeq.retype hS.wf hS.ctxWF (hη₁.trans (heq.trans hη₂.symm)) he₁⟩
    | _ => throw (Failure.reject .notDefEq)
  | _ => throw (Failure.reject .notDefEq)

partial def inferSortedLevel (G : FCtx) (fe : FExpr) :
    CheckM F ℓ {l : FLevel // InferSpec F ℓ G fe (.sort l)} := do
  let ⟨tt, ht⟩ ← infer G fe
  let ⟨l, hl⟩ ← ensureSort G tt
  pure ⟨l, fun {_ _ _ _ _} hS hd =>
    have ⟨_, _, hd', htt, hty⟩ := ht hS hd
    have ⟨_, hl', hconv⟩ := hl hS htt hty.regular
    ⟨_, _, hd', .sort hl', hconv.conv hty⟩⟩

partial def inferOnlySortedLevel (G : FCtx) (ft : FExpr) :
    CheckM F ℓ {l : FLevel // InferOnlySpec F ℓ G ft (.sort l)} := do
  let ⟨s, hs⟩ ← inferOnly G ft
  let ⟨l, hl⟩ ← ensureSort G s
  pure ⟨l, fun {_ _ _ _ _ _} hS htd htt =>
    have ⟨_, hs', hty⟩ := hs hS htd htt
    have ⟨_, hl', hr⟩ := hl hS hs' hty.regular
    ⟨_, .sort hl', hr.conv hty⟩⟩

partial def isProp (G : FCtx) (ft : FExpr) :
    CheckM F ℓ (Option (PLift (PropSpec F ℓ G ft))) := do
  let ⟨l, hl⟩ ← inferOnlySortedLevel G ft
  if hz : l.alwaysZero then
    pure (some ⟨fun {_ _ _ _ _} hS htd ⟨_, htt⟩ => by
      have ⟨_, .sort hl', hty⟩ := hl hS htd htt
      rw [hl'.interp_eq_zero hz] at hty
      exact hty⟩)
  else pure none

partial def tryProofIrrel (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  let ⟨p₁, hp₁⟩ ← inferOnly G fe₁
  match ← isProp G p₁ with
  | none => pure none
  | some ⟨hprop⟩ => do
    let ⟨p₂, hp₂⟩ ← inferOnly G fe₂
    let ⟨hpeq⟩ ← checkTypeEq G p₁ p₂
    pure (some ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have ⟨_, hp₁', he₁'⟩ := hp₁ hS hd₁ he₁
      have ⟨_, hp₂', he₂'⟩ := hp₂ hS hd₂ he₂
      have hp := hprop hS hp₁' he₁'.regular
      have ⟨_, hpq⟩ := (hpeq hS hp₁' hp₂' he₁'.regular he₂'.regular).sort_uniq hS.wf hS.ctxWF
      have h := Defeq.proofIrrel hp he₁' (.defeqDF hpq.symm he₂')
      exact Defeq.retype hS.wf hS.ctxWF h he₁⟩)

partial def isDefEqOffset (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  match natLitExt F ℓ G fe₁, natLitExt F ℓ G fe₂ with
  | some ⟨nat₁, num₁, ⟨h₁⟩⟩, some ⟨nat₂, num₂, ⟨h₂⟩⟩ =>
    if h : nat₁ = nat₂ ∧ num₁ = num₂ then
      return some ⟨DefEqSpec.ofRedSpec h₁ h₂ (h.1 ▸ h.2 ▸ DefEqSpec.refl (.natLit nat₁ num₁))⟩
    throw (.reject .notDefEq)
  | _, _ => pure ()
  match succForm F ℓ G fe₁, succForm F ℓ G fe₂ with
  | some ⟨fe₃, h₃⟩, some ⟨fe₄, h₄⟩ =>
    let ⟨h⟩ ← isDefEqCore G fe₃ fe₄
    return some ⟨h.ofRedSpec h₃ h₄⟩
  | _, _ => return none

partial def tryUnfoldProjApp (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}) := do
  unless fe₁.appHead matches .proj .. do return none
  let ⟨fe₂, h⟩ ← whnfCore G false fe₁
  if fe₂ == fe₁ then return none
  return some ⟨fe₂, h⟩

partial def failedBefore (fe₁ fe₂ : FExpr) : CheckM F ℓ Bool := do
  let failure := (← get).failure
  return failure.contains (fe₁, fe₂) || failure.contains (fe₂, fe₁)

partial def lazyDelta (G : FCtx) (offsets : Bool) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Lazy F ℓ G fe₁ fe₂) := do
  if offsets then
    if let some ⟨h⟩ ← isDefEqOffset G fe₁ fe₂ then return .eq h
  if offsets && fe₁.fvarRange == 0 && fe₂.fvarRange == 0 then
    if let some ⟨fe₃, hr⟩ ← reduceLiteral G fe₁ then
      let ⟨h⟩ ← isDefEq G fe₃ fe₂
      return .eq (h.ofRedSpec hr (RedSpec.refl _))
    if let some ⟨fe₄, hr⟩ ← reduceLiteral G fe₂ then
      let ⟨h⟩ ← isDefEq G fe₁ fe₄
      return .eq (h.ofRedSpec (RedSpec.refl _) hr)
  match isDelta F hints fe₁, isDelta F hints fe₂ with
  | none, none => pure (.stuck fe₁ fe₂ (RedSpec.refl _) (RedSpec.refl _))
  | some _, none => do
    if let some ⟨fe₄, hr⟩ ← tryUnfoldProjApp G fe₂ then
      return Lazy.ofRed (RedSpec.refl _) hr (← lazyStep G offsets fe₁ fe₄)
    let some ⟨fe₃, hr⟩ ← unfoldDefinition G fe₁ | throw .internal
    pure (Lazy.ofRed hr (RedSpec.refl _) (← lazyStep G offsets fe₃ fe₂))
  | none, some _ => do
    if let some ⟨fe₃, hr⟩ ← tryUnfoldProjApp G fe₁ then
      return Lazy.ofRed hr (RedSpec.refl _) (← lazyStep G offsets fe₃ fe₂)
    let some ⟨fe₄, hr⟩ ← unfoldDefinition G fe₂ | throw .internal
    pure (Lazy.ofRed (RedSpec.refl _) hr (← lazyStep G offsets fe₁ fe₄))
  | some (pos₁, h₁), some (pos₂, h₂) => do
    match Hints.compare h₁ h₂ with
    | .lt => do
      let some ⟨fe₃, hr⟩ ← unfoldDefinition G fe₁ | throw .internal
      pure (Lazy.ofRed hr (RedSpec.refl _) (← lazyStep G offsets fe₃ fe₂))
    | .gt => do
      let some ⟨fe₄, hr⟩ ← unfoldDefinition G fe₂ | throw .internal
      pure (Lazy.ofRed (RedSpec.refl _) hr (← lazyStep G offsets fe₁ fe₄))
    | .eq => do
      if fe₁ matches .app .. && fe₂ matches .app .. && pos₁ == pos₂ && h₁ matches .regular _ then
        unless ← failedBefore fe₁ fe₂ do
          match ← tryCatch (some <$> isDefEqArgs G fe₁ fe₂) fun _ => pure none with
          | some ⟨h⟩ => return .eq h
          | none => modify fun c => { c with failure := c.failure.insert (fe₁, fe₂) }
      let some ⟨fe₃, hr₁⟩ ← unfoldDefinition G fe₁ | throw .internal
      let some ⟨fe₄, hr₂⟩ ← unfoldDefinition G fe₂ | throw .internal
      pure (Lazy.ofRed hr₁ hr₂ (← lazyStep G offsets fe₃ fe₄))

partial def lazyStep (G : FCtx) (offsets : Bool) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Lazy F ℓ G fe₁ fe₂) := do
  if let some ⟨h⟩ ← quickDefEq G fe₁ fe₂ then return .eq h
  lazyDelta G offsets fe₁ fe₂

partial def succeededBefore (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  match (← get).defEq.get? (G, fe₁, fe₂) with
  | some h => return some h
  | none => pure ()
  match (← get).defEq.get? (G, fe₂, fe₁) with
  | some h => return some ⟨h.down.symm⟩
  | none => pure ()
  return none

partial def isDefEqArgs (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let .const pos₁ ls₁ := fe₁.appHead then
    if let .const pos₂ ls₂ := fe₂.appHead then
      unless pos₁ == pos₂ do throw (.reject .notDefEq)
      let _ ← isDefEqLevels ls₁ ls₂
  isDefEqApp G fe₁ fe₂

partial def isDefEqApp (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂))
  | .app f a, .app g b => do
    let ⟨ha⟩ ← isDefEq G a b
    let ⟨hf⟩ ← isDefEqApp G f g
    pure ⟨DefEqSpec.app hf ha⟩
  | .const pos₁ ls₁, .const pos₂ ls₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevels ls₁ ls₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .const hls₁ hη₁ hls₁' := hd₁
      have .const hls₂ hη₂ hls₂' := hd₂
      cases hη₁.symm.trans hη₂
      rw [hl hls₁ hls₂ hls₁' hls₂'] at he₁ ⊢
      exact he₁⟩
  | fe₁, fe₂ => do
    if heq : fe₁ = fe₂ then return ⟨heq ▸ DefEqSpec.refl fe₁⟩
    throw (.reject .notDefEq)

partial def isDefEqSpine (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂))
  | .app f a, .app g b => do
    let ⟨hf⟩ ← isDefEqSpine G f g
    let ⟨ha⟩ ← isDefEq G a b
    pure ⟨DefEqSpec.app hf ha⟩
  | fe₁, fe₂ => isDefEq G fe₁ fe₂

partial def isDefEqLevels (ls₁ ls₂ : Array FLevel) :
    CheckM F ℓ (PLift (∀ {m : Nat} {ls₁' ls₂' : Fin m → RawLevel ℓ}
      (h₁ : ls₁.size = m) (h₂ : ls₂.size = m),
      (∀ i, FLevel.Denotes (ls₁[i.val]'(h₁.symm ▸ i.isLt)) (ls₁' i)) →
      (∀ i, FLevel.Denotes (ls₂[i.val]'(h₂.symm ▸ i.isLt)) (ls₂' i)) →
      (fun i => (⟦ls₁' i⟧ : Level ℓ)) = (⟦ls₂' ·⟧))) := do
  let ⟨hls⟩ ← guardProofOr (ls₁.size = ls₂.size) (.reject .notDefEq)
  let hl ← Fin.sequenceM fun i : Fin ls₁.size =>
    isDefEqLevel ℓ (ls₁[i.val]) (ls₂[i.val]'(hls ▸ i.isLt))
  pure ⟨fun h₁ _ hd₁ hd₂ => funext fun i =>
    hl.down ⟨i.val, h₁.symm ▸ i.isLt⟩ (hd₁ i) (hd₂ i)⟩

partial def isDefEqArr (G : FCtx) (xs ys : FCtx) (h : ys.size = xs.size) :
    CheckM F ℓ (PLift (∀ i : Fin xs.size,
      DefEqSpec F ℓ G (xs[i.val]'i.isLt) (ys[i.val]'(by omega)))) :=
  Fin.sequenceM fun i => isDefEq G (xs[i.val]'i.isLt) (ys[i.val]'(by omega))

partial def isDefEqCore (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂))
  | .sort l₁, .sort l₂ => do
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    pure ⟨fun {_ _ _ _ _ _ _ _} _ hd₁ hd₂ he₁ _ => by
      have .sort hl₁ := hd₁
      have .sort hl₂ := hd₂
      rw [hl hl₁ hl₂] at he₁ ⊢
      exact he₁⟩
  | .forallE ft₁ b₁, .forallE ft₂ b₂ => do
    let ⟨h⟩ ← isDefEqPiTele G 0 (Nat.zero_le _) (.forallE ft₁ b₁) (.forallE ft₂ b₂)
    pure ⟨h.toDefEq⟩
  | .lam ft₁ b₁, .lam ft₂ b₂ => do
    let ⟨h⟩ ← isDefEqLamTele G 0 (Nat.zero_le _) (.lam ft₁ b₁) (.lam ft₂ b₂)
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => h hS hd₁ hd₂ he₁ he₂⟩
  | .lam ft₁ b₁, fe₂ => do
    let ⟨tf, hf⟩ ← inferOnly G fe₂
    let ⟨ft₂, _, hpi⟩ ← ensureForall G tf
    let ⟨h⟩ ← isDefEq G (.lam ft₁ b₁) (.lam ft₂ (.app fe₂ (.bvar 0)))
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ =>
      have ⟨_, htf, hfty⟩ := hf hS hd₂ he₂
      have ⟨t₂, _, ht₂, _, hconv⟩ := hpi hS htf hfty.regular
      have hfty' := hconv.conv hfty
      have ⟨_, hty⟩ := hfty'.regular
      have hinv := hty.forallE_inv
      have ⟨_, ht₂'⟩ := hinv.1
      have ⟨_, ht₂''⟩ := hinv.2
      have heta := Defeq.eta ht₂' ht₂'' (by simpa [Expr.wk] using ht₂'.wk t₂)
        (by simpa [Expr.wk] using hfty'.wk t₂) hfty'
      have hd₃ : FExpr.Denotes _ 0 (.lam ft₂ (.app fe₂ (.bvar 0))) _ :=
        .lam ht₂ (.app hd₂.wkOpen (.bvar rfl (Nat.lt_succ_self 0)))
      have hlam := h hS hd₁ hd₃ he₁ heta.left
      hlam.trans (Defeq.retype hS.wf hS.ctxWF heta hlam.right)⟩
  | fe₁, .lam ft₂ b₂ => do
    let ⟨h⟩ ← isDefEqCore G (.lam ft₂ b₂) fe₁
    pure ⟨h.symm⟩
  | .const pos₁ ls₁, .const pos₂ ls₂ => isDefEqApp G (.const pos₁ ls₁) (.const pos₂ ls₂)
  | .fvar i, .fvar j => do
    let ⟨rfl⟩ ← guardProofOr (i = j) (.reject .notDefEq)
    pure ⟨DefEqSpec.refl _⟩
  | .app f a, .app g b => do
    unless (FExpr.app f a).appArity == (FExpr.app g b).appArity do throw (.reject .notDefEq)
    isDefEqSpine G (.app f a) (.app g b)
  | .ind pos₁ s₁ ls₁ ps₁ is₁, .ind pos₂ s₂ ls₂ ps₂ is₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (s₁ = s₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevels ls₁ ls₂
    let ⟨hp⟩ ← guardProofOr (ps₂.size = ps₁.size) (.reject .notDefEq)
    let ⟨hi⟩ ← guardProofOr (is₂.size = is₁.size) (.reject .notDefEq)
    let ⟨ep⟩ ← isDefEqArr G ps₁ ps₂ hp
    let ⟨ei⟩ ← isDefEqArr G is₁ is₂ hi
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .ind hl₁ hp₁ hi₁ hη₁ hs₁ dl₁ dp₁ di₁ := hd₁
      have .ind hl₂ _ _ hη₂ hs₂ dl₂ dp₂ di₂ := hd₂
      cases hη₁.symm.trans hη₂
      obtain rfl := Fin.ext (hs₁.trans hs₂.symm)
      rw [← hl hl₁ hl₂ dl₁ dl₂] at he₂ ⊢
      exact EqWhenTyped.ind hS.wf hS.ctxWF
        (fun i {_ _} => ep (i.cast hp₁.symm) hS (dp₁ i) (dp₂ i))
        (fun i {_ _} => ei (i.cast hi₁.symm) hS (di₁ i) (di₂ i)) he₁ he₂⟩
  | .ctor pos₁ s₁ c₁ ls₁ ps₁ fds₁ recFds₁, .ctor pos₂ s₂ c₂ ls₂ ps₂ fds₂ recFds₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (s₁ = s₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (c₁ = c₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevels ls₁ ls₂
    let ⟨hp⟩ ← guardProofOr (ps₂.size = ps₁.size) (.reject .notDefEq)
    let ⟨hf⟩ ← guardProofOr (fds₂.size = fds₁.size) (.reject .notDefEq)
    let ⟨hr⟩ ← guardProofOr (recFds₂.size = recFds₁.size) (.reject .notDefEq)
    let ⟨ep⟩ ← isDefEqArr G ps₁ ps₂ hp
    let ⟨ef⟩ ← isDefEqArr G fds₁ fds₂ hf
    let ⟨er⟩ ← isDefEqArr G recFds₁ recFds₂ hr
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .ctor hl₁ hp₁ hf₁ hr₁ hη₁ hs₁ hc₁ dl₁ dp₁ df₁ dr₁ := hd₁
      have .ctor hl₂ _ _ _ hη₂ hs₂ hc₂ dl₂ dp₂ df₂ dr₂ := hd₂
      cases hη₁.symm.trans hη₂
      obtain rfl := Fin.ext (hs₁.trans hs₂.symm)
      obtain rfl := Fin.ext (hc₁.trans hc₂.symm)
      rw [← hl hl₁ hl₂ dl₁ dl₂] at he₂ ⊢
      exact EqWhenTyped.ctor hS.wf hS.ctxWF
        (fun i {_ _} => ep (i.cast hp₁.symm) hS (dp₁ i) (dp₂ i))
        (fun i {_ _} => ef (i.cast hf₁.symm) hS (df₁ i) (df₂ i))
        (fun i {_ _} => er (i.cast hr₁.symm) hS (dr₁ i) (dr₂ i)) he₁ he₂⟩
  | .recr pos₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁, .recr pos₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨rfl⟩ ← guardProofOr (s₁ = s₂) (.reject .notDefEq)
    let ⟨hls⟩ ← isDefEqLevels ls₁ ls₂
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    let ⟨hp⟩ ← guardProofOr (ps₂.size = ps₁.size) (.reject .notDefEq)
    let ⟨hm⟩ ← guardProofOr (ms₂.size = ms₁.size) (.reject .notDefEq)
    let ⟨hc⟩ ← guardProofOr (mins₂.size = mins₁.size) (.reject .notDefEq)
    let ⟨hi⟩ ← guardProofOr (is₂.size = is₁.size) (.reject .notDefEq)
    let ⟨ep⟩ ← isDefEqArr G ps₁ ps₂ hp
    let ⟨em⟩ ← isDefEqArr G ms₁ ms₂ hm
    let ⟨ec⟩ ← isDefEqArr G mins₁ mins₂ hc
    let ⟨ei⟩ ← isDefEqArr G is₁ is₂ hi
    let ⟨ea⟩ ← isDefEq G maj₁ maj₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .recr hl₁ hp₁ hm₁ hc₁ hi₁ hη₁ hs₁ dls₁ dl₁ dp₁ dm₁ dc₁ di₁ da₁ := hd₁
      have .recr hl₂ _ _ _ _ hη₂ hs₂ dls₂ dl₂ dp₂ dm₂ dc₂ di₂ da₂ := hd₂
      cases hη₁.symm.trans hη₂
      obtain rfl := Fin.ext (hs₁.trans hs₂.symm)
      rw [← hls hl₁ hl₂ dls₁ dls₂, ← hl dl₁ dl₂] at he₂ ⊢
      exact EqWhenTyped.recr hS.wf hS.ctxWF
        (fun i {_ _} => ep (i.cast hp₁.symm) hS (dp₁ i) (dp₂ i))
        (fun i {_ _} => em (i.cast hm₁.symm) hS (dm₁ i) (dm₂ i))
        (fun t c {_ _} => ec ((Fin.encodeSigma _ ⟨t, c⟩).cast hc₁.symm) hS (dc₁ t c) (dc₂ t c))
        (fun i {_ _} => ei (i.cast hi₁.symm) hS (di₁ i) (di₂ i))
        (fun {_ _} => ea hS da₁ da₂) he₁ he₂⟩
  | .quot pos₁ l₁ α₁ r₁, .quot pos₂ l₂ α₂ r₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    let ⟨hα⟩ ← isDefEq G α₁ α₂
    let ⟨hr⟩ ← isDefEq G r₁ r₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .quot hη₁ dl₁ dα₁ dr₁ := hd₁
      have .quot hη₂ dl₂ dα₂ dr₂ := hd₂
      cases hη₁.symm.trans hη₂
      rw [← hl dl₁ dl₂] at he₂ ⊢
      exact EqWhenTyped.quot hS.wf hS.ctxWF (fun {_ _} => hα hS dα₁ dα₂)
        (fun {_ _} => hr hS dr₁ dr₂) he₁ he₂⟩
  | .quotMk pos₁ l₁ α₁ r₁ a₁, .quotMk pos₂ l₂ α₂ r₂ a₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    let ⟨hα⟩ ← isDefEq G α₁ α₂
    let ⟨hr⟩ ← isDefEq G r₁ r₂
    let ⟨ha⟩ ← isDefEq G a₁ a₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .quotMk hη₁ dl₁ dα₁ dr₁ da₁ := hd₁
      have .quotMk hη₂ dl₂ dα₂ dr₂ da₂ := hd₂
      cases hη₁.symm.trans hη₂
      rw [← hl dl₁ dl₂] at he₂ ⊢
      exact EqWhenTyped.quotMk hS.wf hS.ctxWF (fun {_ _} => hα hS dα₁ dα₂)
        (fun {_ _} => hr hS dr₁ dr₂) (fun {_ _} => ha hS da₁ da₂) he₁ he₂⟩
  | .quotLift pos₁ l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁, .quotLift pos₂ l₁' l₂' α₂ r₂ β₂ f₂ h₂ a₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨hl₁⟩ ← isDefEqLevel ℓ l₁ l₁'
    let ⟨hl₂⟩ ← isDefEqLevel ℓ l₂ l₂'
    let ⟨hα⟩ ← isDefEq G α₁ α₂
    let ⟨hr⟩ ← isDefEq G r₁ r₂
    let ⟨hβ⟩ ← isDefEq G β₁ β₂
    let ⟨hf⟩ ← isDefEq G f₁ f₂
    let ⟨hh⟩ ← isDefEq G h₁ h₂
    let ⟨ha⟩ ← isDefEq G a₁ a₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .quotLift hη₁ dl₁ dl₂ dα₁ dr₁ dβ₁ df₁ dh₁ da₁ := hd₁
      have .quotLift hη₂ dl₁' dl₂' dα₂ dr₂ dβ₂ df₂ dh₂ da₂ := hd₂
      cases hη₁.symm.trans hη₂
      rw [← hl₁ dl₁ dl₁', ← hl₂ dl₂ dl₂'] at he₂ ⊢
      exact EqWhenTyped.quotLift hS.wf hS.ctxWF (fun {_ _} => hα hS dα₁ dα₂)
        (fun {_ _} => hr hS dr₁ dr₂) (fun {_ _} => hβ hS dβ₁ dβ₂)
        (fun {_ _} => hf hS df₁ df₂) (fun {_ _} => hh hS dh₁ dh₂)
        (fun {_ _} => ha hS da₁ da₂) he₁ he₂⟩
  | .quotInd pos₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd pos₂ l₂ α₂ r₂ β₂ f₂ a₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    let ⟨hα⟩ ← isDefEq G α₁ α₂
    let ⟨hr⟩ ← isDefEq G r₁ r₂
    let ⟨hβ⟩ ← isDefEq G β₁ β₂
    let ⟨hf⟩ ← isDefEq G f₁ f₂
    let ⟨ha⟩ ← isDefEq G a₁ a₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .quotInd hη₁ dl₁ dα₁ dr₁ dβ₁ df₁ da₁ := hd₁
      have .quotInd hη₂ dl₂ dα₂ dr₂ dβ₂ df₂ da₂ := hd₂
      cases hη₁.symm.trans hη₂
      rw [← hl dl₁ dl₂] at he₂ ⊢
      exact EqWhenTyped.quotInd hS.wf hS.ctxWF (fun {_ _} => hα hS dα₁ dα₂)
        (fun {_ _} => hr hS dr₁ dr₂) (fun {_ _} => hβ hS dβ₁ dβ₂)
        (fun {_ _} => hf hS df₁ df₂) (fun {_ _} => ha hS da₁ da₂) he₁ he₂⟩
  | .strLit P str, .app (.const pos ls) a => do
    unless P.ofList = pos do throw (.reject .notDefEq)
    let ⟨h⟩ ← isDefEqCore G (FExpr.strLitExpand P str) (.app (.const pos ls) a)
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => h hS hd₁.ofStrLit hd₂ he₁ he₂⟩
  | .app (.const pos ls) a, .strLit P str => do
    let ⟨h⟩ ← isDefEqCore G (.strLit P str) (.app (.const pos ls) a)
    pure ⟨h.symm⟩
  | .strLit .., _ | _, .strLit .. => throw (.reject .notDefEq)
  | .natLit p num, fe₂ => do
    let ⟨fe₃, hr⟩ := litToCtor F G.size (.natLit p num)
    let ⟨h⟩ ← isDefEqCore G fe₃ fe₂
    pure ⟨h.ofRedSpec (RedSpec.ofRed hr) (RedSpec.refl _)⟩
  | fe₁, .natLit p num => do
    let ⟨h⟩ ← isDefEqCore G (.natLit p num) fe₁
    pure ⟨h.symm⟩
  | _, _ => throw (.reject .notDefEq)

end

def isDefEqAt (G : FCtx) (ft fe₁ fe₂ : FExpr)
    (hnt : ft.NoProj) (hn₁ : fe₁.NoProj) (hn₂ : fe₂.NoProj) :
    CheckM F ℓ (PLift (DefEqAtSpec F ℓ G ft fe₁ fe₂)) := do
  let ⟨h₁⟩ ← checkTyped F ℓ hints accel G fe₁ ft
  let ⟨h₂⟩ ← checkAgainst F ℓ hints accel G fe₂ ft
  let ⟨h⟩ ← isDefEq F ℓ hints accel G fe₁ fe₂
  pure ⟨fun {_ _ _ _ _ _ _} hS hdt hd₁ hd₂ => by
    have ⟨_, _, hd₁', hdt₁, hty₁⟩ := h₁ hS hd₁ hdt
    obtain rfl := hd₁.unique hd₁' hn₁
    obtain rfl := hdt.unique hdt₁ hnt
    have ⟨_, hd₂', hty₂⟩ := h₂.at hS hd₂ hdt hty₁.regular
    obtain rfl := hd₂.unique hd₂' hn₂
    exact h hS hd₁ hd₂ hty₁ hty₂⟩

end

end Metalean.Checker.Fast
