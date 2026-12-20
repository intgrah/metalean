/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.CheckEliminator
public import Metalean.Checker.Fast.Reduce
public import Metalean.Checker.Fast.StrLit
public import Metalean.Typing.Structure

import Metalean.Meta.IfRfl
import Metalean.Meta.Typing
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace Metalean.Checker.Fast

def FBlock.inputCtx {ι : IndSig} (I : FBlock ι) (G : FCtx) (a : FIndArgs)
    (i : Fin ι.nnestables) : FCtx :=
  G ++ FCtx.instTele I.inputs[i.cast I.inputsSize.symm] a.levels a.params G.size

variable {F : FEnv} {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {G : FCtx} {Γ : Ctx ζ ℓ 0 G.size}
  {ι : IndSig} {I : FBlock ι}

theorem FIndArgs.Denotes.inputCtx {fa : FIndArgs} {a : IndArgs ζ ℓ G.size ι}
    (i : Fin ι.nnestables) :
    FIndArgs.Denotes E fa a →
    Sem F G E Γ →
    FInductive.Denotes E I (E.get a.head).block →
    FCtx.Denotes E (I.inputCtx G fa i) (Γ ++ (E.get a.head).block.inputTele a.levels a.params i) := by
  intro hd hS hI
  have ⟨_, hl, he⟩ := hd.levels
  rw [← he]
  exact hS.ctx.append ((hI.inputs i).instTele hd.levelsSize hl hd.params)

structure KTarget (ι : IndSig) (I : FInductive) (s : Nat) : Prop where
  level : I.level = .zero
  sort : s < ι.nsorts
  single : ι.nsorts = 1
  ctor : ι.nctors ⟨s, sort⟩ = 1
  fields : (ι.ctors ⟨s, sort⟩ ⟨0, by omega⟩).nfields = 0
  recFields : (ι.ctors ⟨s, sort⟩ ⟨0, by omega⟩).nrecFields = 0

def KTarget.check (ι : IndSig) (I : FInductive) (s : Nat) : Option (PLift (KTarget ι I s)) := do
  guard ι.isK
  let ⟨hl⟩ ← guardProof (I.level = .zero)
  let ⟨hs⟩ ← guardProof (s < ι.nsorts)
  let ⟨h₁⟩ ← guardProof (ι.nsorts = 1)
  let ⟨hc⟩ ← guardProof (ι.nctors ⟨s, hs⟩ = 1)
  have h₀ : 0 < ι.nctors ⟨s, hs⟩ := by omega
  let ⟨hf⟩ ← guardProof ((ι.ctors ⟨s, hs⟩ ⟨0, h₀⟩).nfields = 0)
  let ⟨hr⟩ ← guardProof ((ι.ctors ⟨s, hs⟩ ⟨0, h₀⟩).nrecFields = 0)
  pure ⟨hl, hs, h₁, hc, hf, hr⟩

def failedBefore (fe₁ fe₂ : FExpr) : CheckM F ℓ Bool := do
  let failure := (← get).failure
  return failure.contains (fe₁, fe₂) || failure.contains (fe₂, fe₁)

def succeededBefore (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  let cache := (← get).defEq
  if let some h := cache.get? (G, fe₁, fe₂) then return some h
  return (cache.get? (G, fe₂, fe₁)).map fun h => ⟨h.down.symm⟩

variable (F ℓ) (hints : PArray Export.Hints) (accel : Accel F)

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

def appendCtx (G ts : FCtx) : CheckM F ℓ {G' : FCtx // G' = G ++ ts} :=
  go G ts.toList
where
  go (G : FCtx) : (ts : List FExpr) → CheckM F ℓ {G' : FCtx // G' = G ++ ts.toArray}
    | [] => pure ⟨G, by simp⟩
    | t :: ts => do
      let ⟨G₁, h₁⟩ ← pushCtx F ℓ G t
      let ⟨G₂, h₂⟩ ← go G₁ ts
      pure ⟨G₂, by simp [h₂, h₁]⟩

def FBlock.pushInputs {ι : IndSig} (I : FBlock ι) (G : FCtx) (a : FIndArgs)
    (i : Fin ι.nnestables) : CheckM F ℓ {G' : FCtx // G' = I.inputCtx G a i} :=
  appendCtx F ℓ G (FCtx.instTele I.inputs[i.cast I.inputsSize.symm] a.levels a.params G.size)

def IdxSpec (G : FCtx) (ι : IndSig) (fI : FInductive) (s : Fin ι.nsorts)
    (us : Array FLevel) (ps is : FCtx) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃I : Inductive ζ ι⦄
    ⦃ls' : Fin ι.nlevels → RawLevel ℓ⦄ ⦃σ : Subst ζ ℓ ι.nparams n⦄
    ⦃is₀ : Fin (ι.nindices s) → Expr ζ ℓ n⦄ (hus : us.size = ι.nlevels),
  Sem F G E Γ →
  FInductive.Denotes E fI I →
  Metalean.TeleWF E (fun _ => True) I.params (I.indices s) →
  (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls' i)) →
  ArgsDenote E ps σ →
  (∀ p, E[Γ] ⊢ σ p : I.paramType (⟦ls' ·⟧) σ p) →
  ArgsDenote E is is₀ →
  I.IdxWF E Γ s (⟦ls' ·⟧) σ is₀

def prefixInfer (G : FCtx) (fe : FExpr) :
    CheckM F ℓ (Option ((G₀ : FCtx) × (ft : FExpr) ×'
      FCtx.Extends G₀ G ∧ fe.fvarRange ≤ G₀.size ∧ fe.data.looseBVarRange.toNat = 0 ∧
        InferSpec F ℓ G₀ fe ft)) := do
  if hc : fe.data.looseBVarRange.toNat = 0 then
    unless fe.fvarRange < G.size do return none
    let some a := (← get).ancestors.get? G | return none
    if hi : fe.fvarRange < a.arr.size then
      let G₀ := a.arr[fe.fvarRange]
      unless G₀.size < G.size do return none
      if let some (.checked ⟨ft, h⟩) := (← get).infer.get? (G₀, fe) then
        return some ⟨G₀, ft, (a.spec _ hi).2, (a.spec _ hi).1, hc, h⟩
  return none

def prefixDefEq (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option ((G₀ : FCtx) × (ft₁ : FExpr) × (ft₂ : FExpr) ×'
      FCtx.Extends G₀ G ∧ fe₁.fvarRange ≤ G₀.size ∧ fe₂.fvarRange ≤ G₀.size ∧
        fe₁.data.looseBVarRange.toNat = 0 ∧ fe₂.data.looseBVarRange.toNat = 0 ∧
        InferSpec F ℓ G₀ fe₁ ft₁ ∧ InferSpec F ℓ G₀ fe₂ ft₂)) := do
  let k := max fe₁.fvarRange fe₂.fvarRange
  if hc₁ : fe₁.data.looseBVarRange.toNat = 0 then
    if hc₂ : fe₂.data.looseBVarRange.toNat = 0 then
      unless k < G.size do return none
      let some a := (← get).ancestors.get? G | return none
      if hi : k < a.arr.size then
        let G₀ := a.arr[k]
        unless G₀.size < G.size do return none
        let some (.checked ⟨ft₁, h₁⟩) := (← get).infer.get? (G₀, fe₁) | return none
        let some (.checked ⟨ft₂, h₂⟩) := (← get).infer.get? (G₀, fe₂) | return none
        have hk := (a.spec k hi).1
        return some ⟨G₀, ft₁, ft₂, (a.spec k hi).2,
          le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk, hc₁, hc₂, h₁, h₂⟩
  return none

set_option linter.longDeclaration.maxLines 1600 in
mutual
partial def whnf (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} := do
  if fe₁ matches .bvar _ | .fvar _ | .sort _ | .forallE .. | .lam .. | .ind .. | .quot .. |
      .quotMk .. | .natLit .. | .strLit .. | .byteArrayLit .. then
    return ⟨fe₁, RedSpec.refl fe₁⟩
  if let .ctor _ _ _ _ _ _ _ recFds := fe₁ then
    if recFds.isEmpty then return ⟨fe₁, RedSpec.refl fe₁⟩
  if let some ⟨G₀, _, hx, hr, hc, hinf⟩ ← prefixInfer F ℓ G fe₁ then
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
  | .ctor pos s c ls ps as fds recFds => do
    let some z := (recFds[0]? : Option FExpr) | return none
    match hfe : F[pos]?,
        hsucc : FExpr.ctor pos s c ls ps as fds recFds == FExpr.succ pos z with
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
      if let some ⟨G₀, _, hx, hr, hc, hinf⟩ ← prefixInfer F ℓ G fe₁ then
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
  | .recr pos s ls ps as vs preds secs l ms mins qs is maj₁ => do
    let r : FEliminator := ⟨⟨pos, ls, ps, as⟩, vs, preds, secs, l, ms, mins, qs⟩
    if l.alwaysZero then return ⟨_, RedSpec.refl _⟩
    let some (.inductive _ I) := F[pos]? | failure
    let ⟨maj₂, h₁⟩ ← toCtorWhenK G pos s maj₁
    let ⟨maj₃, h₂⟩ ←
      if I.level{ls}.alwaysZero then pure ⟨maj₂, RedSpec.refl _⟩ else whnf G maj₂
    let ⟨maj₄, h₃⟩ ← majorToCtor G pos s maj₃
    let hmaj := RedSpec.trans h₁ (RedSpec.trans h₂ h₃)
    match iotaStep F G.size r s is maj₄ with
    | some ⟨fe₂, hiota⟩ =>
      let ⟨fe₃, h₄⟩ ← whnfCore G cheapProj fe₂
      pure ⟨fe₃, RedSpec.trans (RedSpec.frame (.recr r s is) hmaj)
        (RedSpec.trans (RedSpec.ofRed (.single hiota)) h₄)⟩
    | none => pure ⟨r.apply s is maj₁, RedSpec.refl _⟩
  | .letE ft v b => do
    let ⟨fe₂, h⟩ ← whnfCore G cheapProj (FExpr.instAt v 0 b)
    pure ⟨fe₂, RedSpec.trans (RedSpec.ofRed (.single (.zeta ft v b))) h⟩
  | .quotLift pos l₁ l₂ α r β f g a₁ => do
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
  if let some (.checked r) := (← get).infer.get? (G, fe) then return r
  let r ← inferCore G fe
  modify fun c =>
    { c with infer := c.infer.insert (G, fe) (.checked r) }
  pure r

partial def inferProj (G : FCtx) (pos s idx : Nat) (e te : FExpr) :
    CheckM F ℓ {ft : FExpr // ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄
      ⦃a t : Expr ζ ℓ n⦄, Sem F G E Γ →
      FExpr.Denotes E 0 e a → FExpr.Denotes E 0 te t → E[Γ] ⊢ a : t →
      ∃ u, FExpr.Denotes E 0 ft u ∧ E[Γ] ⊢ .proj idx a : u} := do
  let ⟨.ind pos₂ s₂ ls ps as is, ht⟩ ← whnf G te | failure
  match hfe : F[pos]? with
  | some (.inductive ι I) =>
    let ⟨hsame⟩ ← guardProof (pos₂ = pos ∧ s₂ = s)
    let ⟨hsc⟩ ← guardProof (s < I.ctors.size)
    let ⟨hcc⟩ ← guardProof (0 < (I.ctors[s]'hsc).size)
    have hs : s < ι.nsorts := I.ctorsSize ▸ hsc
    let ⟨h⟩ ← guardProof (Projectible ι ⟨s, hs⟩ ⟨0, I.rowSize ⟨s, hs⟩ ▸ hcc⟩)
    let ⟨ft, hidx⟩ ← Option.attach
      (((I.ctors[s]'hsc)[0]'hcc).projType F ⟨pos, ls, ps, as⟩ G.size s idx e)
    pure ⟨ft,
      fun {_ _ _ _ _ _} hS hed hted hety => by
      obtain ⟨rfl, rfl⟩ := hsame
      have ⟨_, hu⟩ := hety.regular
      have ⟨_, htype, hc⟩ := ht hS hted hu
      exact hS.proj hfe hsc hcc hs h hidx hed htype ((TypeEq.ofDefEq hc).conv hety)⟩
  | _ => failure

partial def inferCore (G : FCtx) :
    (fe : FExpr) → CheckM F ℓ {t : FExpr // InferSpec F ℓ G fe t}
  | .bvar _ => failure
  | .fvar i =>
    if hi : i < G.size then pure ⟨G[i], InferSpec.fvar hi⟩
    else failure
  | .sort l => pure ⟨.sort (.succ l), InferSpec.sort l⟩
  | .const pos ls =>
    match hfe : F[pos]? with
    | some fe =>
      match hct : fe.constType? with
      | some (nlevels, t) =>
        pure ⟨t{ls}, fun {_ _ _ _ _} hS (.const hls hη hls') => by
          have ⟨_, η₀, hη₀, ht⟩ := FEnv.Denotes.constType hfe hct hS.env
          cases hη.symm.trans hη₀
          exact ⟨_, ((ht.instL hls hls').wkClosed _),
            .constDF ((hS.wf.entryWF η₀).constType _).choose_spec⟩⟩
      | none => failure
    | none => failure
  | .proj pos s idx e => do
    let ⟨te, hte⟩ ← infer G e
    let ⟨ft, hp⟩ ← inferProj G pos s idx e te
    pure ⟨ft, fun {_ _ _ _ _} hS hden => by
      have .proj hed := hden
      have ⟨_, hted, hety⟩ := hte hS hed
      exact hp hS hed hted hety⟩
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
  | .letE _ _ _ => failure
  | .ind pos s ls ps as is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨his⟩ ← guardProof (is.size = ι.nindices ⟨s, hs⟩)
      let ⟨ha⟩ ← checkIndArgs G I ⟨pos, ls, ps, as⟩
      let ⟨hisT⟩ ← checkIdx G ι I ⟨s, hs⟩ ls ps is his
      pure ⟨.sort I.level{ls}, by
        intro ζ E n Γ e hS hd
        have hn := hS.size
        subst n
        have ⟨η, hη, hI⟩ := hS.env.inductive hfe
        obtain ⟨t, _, _, _, _, rfl, rfl, hd, hi⟩ := hd.ind_inv hη
        obtain ⟨_, hls, rfl⟩ := hd.levels
        have ⟨_, hl, hleq⟩ := hI.levelInst hd.levelsSize hls
        have ⟨hepsT, heasT⟩ := ha hS hI hd
        have heisT := hisT hd.levelsSize hS hI ((hS.wf.entryWF η).block.indices t) hls hd.params hepsT hi
        exact ⟨_, .sort hl, by rw [hleq]; typing⟩⟩
    | _ => failure
  | .ctor pos s c ls ps as fds recFds =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨hc⟩ ← guardProof (c < ι.nctors ⟨s, hs⟩)
      let ctor := I.ctor ⟨s, hs⟩ ⟨c, hc⟩
      have ⟨hordSize, hrec, _⟩ := I.arity ⟨s, hs⟩ ⟨c, hc⟩
      let ⟨hfds⟩ ← guardProof (fds.size = ctor.ordinary.size)
      let ⟨hrecFds⟩ ← guardProof (recFds.size = ctor.recursive.size)
      let a : FIndArgs := ⟨pos, ls, ps, as⟩
      let ⟨ha⟩ ← checkIndArgs G I a
      let hfdsT ← Fin.sequenceM fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields =>
        checkAgainst G fds[f.cast (hfds.trans hordSize).symm]
          (ctor.ordinaryFieldExpr ls ps fds (f.cast hordSize.symm))
      let hrecFdsT ← Fin.sequenceM fun j : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields => do
        let ty := ctor.recursiveFieldExpr fds G.size F a (j.cast hrec.symm)
        let ⟨t, ht⟩ ← Option.attach ty
        let h ← checkAgainst G recFds[j.cast (hrecFds.trans hrec).symm] t
        pure ⟨show ∃ t, ty = some t ∧ CheckSpec F ℓ G recFds[j.cast (hrecFds.trans hrec).symm] t
          from ⟨t, ht, h.down⟩⟩
      pure ⟨a.ind s (ctor.instTargetIndices ls ps fds), by
        intro ζ E n Γ e hS hd
        have hn := hS.size
        subst n
        have ⟨η₀, hη, hI⟩ := hS.env.inductive hfe
        obtain ⟨t, d, _, eps, eas, efs, ers, rfl, rfl, rfl, haD, hfsD, hrsD⟩ := hd.ctor_inv hη
        obtain ⟨ls', hl, rfl⟩ := haD.levels
        have hC := hI.ctors t d
        have hW := (hS.wf.entryWF η₀).block.ctors t d
        have ⟨hepsT, heasT⟩ := ha hS hI haD
        let vs : Fin ι.nlevels → Level ℓ := fun i => ⟦ls' i⟧
        let b : IndArgs ζ ℓ G.size ι := ⟨η₀, vs, eps, eas⟩
        have hefsT := CheckSpec.fixArgs hS
          (((E.get η₀).block.ctors t d).ordinaryFieldExpr vs eps efs) hfsD
          (hC.ordinaryFieldExpr haD.levelsSize hl haD.params hfsD)
          (fun f hxs => ⟨_, hW.fieldType (ls := vs) f (previous := fun g => efs (g.castLE f.isLt.le))
            hepsT (fun g => hxs (g.castLE f.isLt.le) g.isLt)⟩)
          hfdsT.down
        have hersT (j : Fin (ι.ctors t d).nrecFields) :
            E[Γ] ⊢ ers j : ((E.get η₀).block.ctors t d).recursiveFieldExpr b efs j := by
          have ⟨t₁, ht₁, ht⟩ := hrecFdsT.down j
          have ⟨t₂, ht₂, htd⟩ := hC.recursiveFieldExpr hS.env haD hfsD j
          obtain rfl : t₂ = t₁ := Option.some.inj (ht₂.symm.trans ht₁)
          exact ht hS (hrsD.denotes j) htd (hW.recursiveFieldExpr (a := b) hS.wf hS.ctxWF j hepsT heasT hefsT)
        have hi := hC.instTargetIndices haD.levelsSize hl haD.params hfsD
        have hiT i := hW.targetIndex i (Ctor.forall_ordinarySubst le_rfl hepsT hefsT)
        exact ⟨_, haD.ind t hi, by typing⟩⟩
    | _ => failure
  | .recr pos s ls ps as vs preds secs l ms mins qs is maj =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let a : FIndArgs := ⟨pos, ls, ps, as⟩
      let r : FEliminator := ⟨a, vs, preds, secs, l, ms, mins, qs⟩
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨his⟩ ← guardProof (is.size = ι.nindices ⟨s, hs⟩)
      let ⟨ha⟩ ← checkIndArgs G I a
      let ⟨hP⟩ ← checkPredicates G I r
      for m in ms do discard <| infer G m
      for c in mins do discard <| infer G c
      let hr ← checkEliminator G I r
      let ⟨hisT⟩ ← checkIdx G ι I ⟨s, hs⟩ ls ps is his
      let ⟨hmaj⟩ ← checkAgainst G maj (a.ind s is)
      let ⟨m, hms⟩ ← Option.attach ms[qs.motiveStart + s]?
      pure ⟨FExpr.motiveResult m is maj, by
        intro ζ E n Γ e hS hd
        have hn := hS.size
        subst n
        obtain ⟨_, R, _, _, t, _, _, rfl, rfl, hR, hi, hx⟩ := FExpr.Denotes.recr_inv (fr := r) hd
        have ⟨_, hη, hI⟩ := hS.env.inductive hfe
        cases hR.args.head.symm.trans hη
        have hB := (hS.wf.entryWF R.args.head).block
        have ⟨_, hl, he⟩ := hR.args.levels
        have ⟨hps, has⟩ := ha hS hI hR.args
        have his := hisT hR.args.levelsSize hS hI (hB.indices t) hl hR.args.params (he.symm ▸ hps) hi
        rw [he] at his
        have ⟨hp, hh⟩ := hP hS hI hR hps has
        have ⟨hrec, hmotT, hminT, hqT⟩ := hr.down.sound hS hI hR
          ⟨hps, fun i => ⟨has i, rfl, hp i⟩⟩
        have hxT := hmaj hS hx (hR.args.ind t hi) (by typing)
        have ⟨m', hm', hmD⟩ := hR.motive t
        obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hms)
        exact ⟨_, FExpr.Denotes.motiveResult hmD hi hx, by typing⟩⟩
    | _ => failure
  | .quot pos l α r => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    pure ⟨.sort (.max (.succ .zero) l), fun {_ _ _ _ _} hS (.quot hη hl hαd hrd) =>
      have hαt := hα hS hαd (.sort hl) ⟨_, .sortDF⟩
      have hrt := hr hS hrd hαd.relType ⟨_, Quot.relType_congr hαt⟩
      ⟨_, .sort (.max (.succ .zero) hl), .quotDF hαt hrt⟩⟩
  | .quotMk pos l α r a => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    let ⟨ha⟩ ← checkAgainst G a α
    pure ⟨.quot pos l α r, fun {_ _ _ _ _} hS (.quotMk hη hl hαd hrd had) =>
      have hαt := hα hS hαd (.sort hl) ⟨_, .sortDF⟩
      have hrt := hr hS hrd hαd.relType ⟨_, Quot.relType_congr hαt⟩
      have hat := ha hS had hαd ⟨_, hαt⟩
      ⟨_, .quot hη hl hαd hrd, .quotMkDF hαt hrt hat⟩⟩
  | .quotLift pos l₁ l₂ α r β f h a =>
    match hfe : F[pos]? with
    | some (.init_quot eqPos) => do
      let ⟨hα⟩ ← checkAgainst G α (.sort l₁)
      let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
      let ⟨hβ⟩ ← checkAgainst G β (.sort l₂)
      let ⟨hf⟩ ← checkAgainst G f (.forallE α β)
      let ⟨hh⟩ ← checkAgainst G h (FExpr.compatType eqPos l₂ α r β f)
      let ⟨ha⟩ ← checkAgainst G a (.quot pos l₁ α r)
      pure ⟨β, fun {_ _ _ _ _} hS (.quotLift hη hl₁ hl₂ hαd hrd hβd hfd hhd had) => by
        have ⟨η₀, hη₀, hηeq⟩ := FEnv.Denotes.quot hfe hS.env
        cases hη.symm.trans hη₀
        have hαt := hα hS hαd (.sort hl₁) ⟨_, .sortDF⟩
        have hrt := hr hS hrd hαd.relType ⟨_, Quot.relType_congr hαt⟩
        have hβt := hβ hS hβd (.sort hl₂) ⟨_, .sortDF⟩
        have hft := hf hS hfd (.forallE hαd hβd.wkOpen)
          ⟨_, .forallEDF hαt (hβt.wk _) (hβt.wk _)⟩
        have hht := hh hS hhd (FExpr.Denotes.compatType hηeq hl₂ hαd hrd hβd hfd)
          ⟨_, Quot.compatType_congr (hS.wf.eqBlock _) hαt hrt hβt hft⟩
        have hat := ha hS had (.quot hη hl₁ hαd hrd) ⟨_, .quotDF hαt hrt⟩
        exact ⟨_, hβd, .quotLiftDF hαt hrt hβt hft hht hat⟩⟩
    | _ => failure
  | .quotInd pos l α r β f a => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    let ⟨hβ⟩ ← checkAgainst G β (FExpr.quotMotiveType pos l α r)
    let ⟨hf⟩ ← checkAgainst G f (FExpr.quotMinorType pos l α r β)
    let ⟨ha⟩ ← checkAgainst G a (.quot pos l α r)
    pure ⟨.app β a, fun {_ _ _ _ _} hS (.quotInd hη hl hαd hrd hβd hfd had) =>
      have hαt := hα hS hαd (.sort hl) ⟨_, .sortDF⟩
      have hrt := hr hS hrd hαd.relType ⟨_, Quot.relType_congr hαt⟩
      have hβt := hβ hS hβd (FExpr.Denotes.quotMotiveType hη hl hαd hrd) (by typing)
      have hft := hf hS hfd (FExpr.Denotes.quotMinorType hη hl hαd hrd hβd)
        ⟨_, Quot.minorType_congr hαt hrt hβt⟩
      have hat := ha hS had (.quot hη hl hαd hrd) ⟨_, .quotDF hαt hrt⟩
      ⟨_, .app hβd had, .quotIndDF hαt hrt hβt hft hat
        (.appDF (t' := .prop) (.quotDF hαt hrt) .sortDF hβt hat .sortDF)⟩⟩
  | .natLit p num => do
    bounded num
    pure ⟨FExpr.nat p, fun {_ _ _ _ _} _ (.natLit hη) =>
      ⟨_, .nat hη, Expr.natLit_typed _ num⟩⟩
  | .strLit P str => do
    let ⟨tOfNat, hOfNat⟩ ← infer G (.const P.ofNat #[])
    let ⟨.forallE dom cod, hOfList⟩ ← infer G (.const P.ofList #[]) | failure
    let ⟨.inductive ιList IList, hList⟩ ← F[P.list]?.attach | failure
    let ⟨.inductive ιChar IChar, hChar⟩ ← F[P.char]?.attach | failure
    let ⟨h⟩ ← guardProof (ιList = List.sig ∧ IList.toFInductive = FList.raw ∧ ιChar = Char.sig ∧
      IChar.level = .succ .zero ∧ tOfNat = .forallE (FExpr.nat P.nat) (FExpr.char P.char) ∧
      dom = FExpr.listChar P ∧ cod.data.looseBVarRange.toNat = 0 ∧ cod.fvarRange ≤ G.size)
    pure ⟨cod, by
      obtain ⟨rfl, hraw, rfl, hl, rfl, rfl, hc, hr⟩ := h
      exact InferSpec.strLit hOfNat hOfList hList hraw hChar hl hc hr⟩
  | .byteArrayLit P _ => do
    let ⟨t, ho⟩ ← infer G (.const P.ofNat #[])
    let ⟨.inductive ιList IList, hl⟩ ← F[P.list]?.attach | failure
    let ⟨.inductive ιUInt8 IUInt8, hu⟩ ← F[P.uint8]?.attach | failure
    let ⟨h⟩ ← guardProof (ιList = List.sig ∧ IList.toFInductive = FList.raw ∧
      ιUInt8 = .singleField ∧ IUInt8.level = .succ .zero ∧
      t = .forallE (FExpr.nat P.nat) (FExpr.uint8 P))
    let ⟨G', hg⟩ ← pushCtx F ℓ G (FExpr.listUInt8 P)
    let ⟨ty, hm⟩ ← infer G' (FExpr.byteArrayMk P (.fvar G.size))
    let ⟨ht⟩ ← guardProof (ty = FExpr.byteArray P)
    pure ⟨FExpr.byteArray P, by
      obtain ⟨rfl, hraw, rfl, hlevel, rfl⟩ := h
      subst G' ty
      exact InferSpec.byteArrayLit ho hl hraw hu hlevel hm⟩

partial def inferOnly (G : FCtx) (fe : FExpr) :
    CheckM F ℓ {ft : FExpr // InferOnlySpec F ℓ G fe ft} := do
  if fe matches .fvar _ then return ← inferOnlyCore G fe
  match (← get).infer.get? (G, fe) with
  | some (.checked ⟨ft, h⟩) => return ⟨ft, h.toOnly⟩
  | some (.inferred r) => return r
  | none => pure ()
  let r ← inferOnlyCore G fe
  modify fun c =>
    { c with infer := c.infer.insertIfNew (G, fe) (.inferred r) }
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
  | .ind pos s ls ps as is =>
    match hfe : F[pos]? with
    | some (.inductive _ I) =>
      pure ⟨.sort I.level{ls}, fun {_ _ _ _ _ _} hS hden he => by
        have .ind hls _ _ _ hη _ hls' _ _ _ _ := hden
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        have ⟨_, hl, hleq⟩ := hI.levelInst hls hls'
        refine ⟨_, .sort hl, ?_⟩
        rw [hleq]
        exact (Defeq.ind_result (a₂ := ⟨_, _, _, _⟩) he).conv he⟩
    | _ => failure
  | .ctor pos s c ls ps as fds recFds =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨hc⟩ ← guardProof (c < ι.nctors ⟨s, hs⟩)
      let ctor := I.ctor ⟨s, hs⟩ ⟨c, hc⟩
      pure ⟨.ind pos s ls ps as (ctor.instTargetIndices ls ps fds), by
        intro ζ E n Γ e t hS hd he
        have ⟨_, hη, hI⟩ := hS.env.inductive hfe
        obtain ⟨s', c', _, _, _, _, _, rfl, rfl, rfl, ha, hf, _⟩ := hd.ctor_inv hη
        obtain ⟨_, hl, rfl⟩ := ha.levels
        have hi := (hI.ctors s' c').instTargetIndices ha.levelsSize hl ha.params hf
        exact ⟨_, ha.ind s' hi, (Defeq.ctor_result (a₂ := ⟨_, _, _, _⟩) (s := s') (c := c') he).conv he⟩⟩
    | _ => failure
  | .recr pos s ls ps as vs preds secs l ms mins qs is maj => do
    let ⟨m, hm⟩ ← Option.attach ms[qs.motiveStart + s]?
    pure ⟨FExpr.motiveResult m is maj, by
      intro ζ E n Γ e t hS hd he
      let fr : FEliminator := ⟨⟨pos, ls, ps, as⟩, vs, preds, secs, l, ms, mins, qs⟩
      obtain ⟨_, r, _, _, s', _, _, rfl, rfl, hr, hi, hmaj⟩ := FExpr.Denotes.recr_inv (fr := fr) hd
      have ⟨_, hm', hmd⟩ := hr.motive s'
      obtain rfl := Option.some.inj (hm'.symm.trans hm)
      exact ⟨_, .motiveResult hmd hi hmaj, (Defeq.recr_result (F₂ := r) (s := s') he).conv he⟩⟩
  | .quot pos l α r =>
    pure ⟨.sort (.max (.succ .zero) l), fun {_ _ _ _ _ _} _ (.quot _ hl _ _) he =>
      ⟨_, .sort (.max (.succ .zero) hl), he.quot_inv.conv he⟩⟩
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
    let ⟨ft, hp⟩ ← inferProj G pos s idx e te
    pure ⟨ft, by
      intro ζ E n Γ e₀ t hS hd he
      have .proj hed := hd
      have ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := he.proj_typed hS.wf hS.ctxWF
      have ⟨_, htd, ht⟩ := hte hS hed ha
      exact hp hS hed htd ht⟩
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
    return ⟨fun {_ _ _ _ _ _} _ hd₁ hd₂ ⟨_, ht₁⟩ _ => by
      subst heq
      cases hd₁.unique hd₂
      exact .ofDefEq ht₁⟩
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
  let ⟨.sort l, hred⟩ ← whnf G ft | failure
  pure ⟨l, fun {_ _ _ _ _} hS htd ⟨_, htu⟩ =>
    have ⟨_, .sort hl, hr⟩ := hred hS htd htu
    ⟨_, hl, .ofDefEq hr⟩⟩

partial def ensureForall (G : FCtx) (ft : FExpr) :
    CheckM F ℓ ((ft₁ : FExpr) × {b : FExpr // ForallSpec F ℓ G ft ft₁ b}) := do
  let ⟨.forallE ft₁ b, hred⟩ ← whnf G ft | failure
  pure ⟨ft₁, b, fun {_ _ _ _ _} hS htd ⟨_, htu⟩ =>
    have ⟨_, .forallE ht₁ hb, hr⟩ := hred hS htd htu
    ⟨_, _, ht₁, hb, .ofDefEq hr⟩⟩

partial def checkParams (G : FCtx) (ι : IndSig) (fI : FBlock ι) (us : Array FLevel) (ps : FCtx) :
    CheckM F ℓ (PLift (∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄
      ⦃I : Inductive ζ ι⦄ ⦃ls : Fin ι.nlevels → RawLevel ℓ⦄ ⦃σ : Subst ζ ℓ ι.nparams n⦄
      (hus : us.size = ι.nlevels),
      Sem F G E Γ → FInductive.Denotes E fI I → Metalean.InductiveWF E I →
      (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls i)) →
      ArgsDenote E ps σ →
      ∀ p, E[Γ] ⊢ σ p : I.paramType (⟦ls ·⟧) σ p)) := do
  let ⟨hps⟩ ← guardProof (ps.size = ι.nparams)
  let h ← Fin.sequenceM fun p : Fin ι.nparams =>
    checkAgainst G ps[p.cast hps.symm] (fI.paramType us ps (p.cast fI.paramsSize.symm))
  pure ⟨fun {_ _ _ _ I ls σ} hus hS hI hB hus' hσ =>
    CheckSpec.fixArgs hS (I.paramType (⟦ls ·⟧) σ) hσ
      (hI.paramType hus hus' hσ) (fun p h => Inductive.paramType_isType hB p h) h.down⟩

partial def checkIdx (G : FCtx) (ι : IndSig) (fI : FBlock ι) (s : Fin ι.nsorts)
    (us : Array FLevel) (ps is : FCtx) (his : is.size = ι.nindices s) :
    CheckM F ℓ (PLift (IdxSpec F ℓ G ι fI s us ps is)) := do
  let h ← Fin.sequenceM fun i : Fin (ι.nindices s) =>
    checkAgainst G is[i.cast his.symm]
      (fI.indexType us ps (s.cast fI.indicesSize.symm) is (i.cast (fI.indexSize s).symm))
  pure ⟨fun {_ _ _ _ I ls' σ is₀} hus hS hI hidx hus' hps hσ his₀ =>
    CheckSpec.fixArgs hS (I.indexType (⟦ls' ·⟧) s σ is₀) his₀
      (hI.indexType hus hus' hps s his₀)
      (fun i he => Inductive.indexType_isType hidx i hS.ctxWF hσ he) h.down⟩

partial def checkIndArgs (G : FCtx) {ι : IndSig} (I : FBlock ι) (fa : FIndArgs) :
    CheckM F ℓ (PLift (∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃Γ : Ctx ζ ℓ 0 G.size⦄ ⦃a : IndArgs ζ ℓ G.size ι⦄,
      Sem F G E Γ →
      FInductive.Denotes E I (E.get a.head).block →
      FIndArgs.Denotes E fa a →
      (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) ∧
      ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
        a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels})) := do
  let ⟨hp⟩ ← checkParams G ι I fa.levels fa.params
  let ⟨hs⟩ ← guardProof (fa.inputs.size = ι.nnestables)
  let ha ← Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G fa i
    let t := fa.inputs[i.cast hs.symm].2.openBVars G.size (ι.arity i)
    let u := (I.inputLevels[i.cast I.inputLevelsSize.symm]){fa.levels}
    let ⟨h⟩ ← checkAgainst Δ t (.sort u)
    pure ⟨show CheckSpec F ℓ (I.inputCtx G fa i) t (.sort u) from hΔ ▸ h⟩
  pure ⟨by
    intro ζ E Γ a hS hI hd
    have hB := (hS.wf.entryWF a.head).block
    have ⟨_, hl, he⟩ := hd.levels
    have hps := hp hd.levelsSize hS hI hB hl hd.params
    rw [he] at hps
    refine ⟨hps, fun i => ?_⟩
    have hw := (hB.inputTele i hps).appendCtxWF hS.ctxWF
    have ⟨_, hu, hu'⟩ := hI.inputLevels i
    have ht := ha.down i ⟨hS.env, hS.wf, hd.inputCtx i hS hI, hw⟩
      ((hd.inputs i).openBVars rfl) (.sort (hu.inst hd.levelsSize hl)) ⟨_, .sortDF⟩
    rw [Level.mk_inst, he, hu'] at ht
    exact ht⟩

partial def checkPredicates (G : FCtx) {ι : IndSig} (I : FBlock ι) (fr : FEliminator) :
    CheckM F ℓ (PLift (∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃Γ : Ctx ζ ℓ 0 G.size⦄ ⦃r : Eliminator ζ ℓ G.size ι⦄
      ⦃ms : Fin fr.motives.size → Expr ζ ℓ G.size⦄ ⦃cs : Fin fr.minors.size → Expr ζ ℓ G.size⦄,
      Sem F G E Γ →
      FInductive.Denotes E I (E.get r.args.head).block →
      FEliminator.Denotes E fr r ms cs →
      (∀ p, E[Γ] ⊢ r.args.params p : (E.get r.args.head).block.paramType r.args.levels r.args.params p) →
      (∀ i, E[Γ ++ (E.get r.args.head).block.inputTele r.args.levels r.args.params i] ⊢
        r.args.inputs i : .sort ((E.get r.args.head).block.inputLevels i){r.args.levels}) →
      (∀ i, E[(Γ ++ (E.get r.args.head).block.inputTele r.args.levels r.args.params i).snoc (r.args.inputs i)] ⊢
        r.predicates i : .sort (r.predLevels i)) ∧
      ∀ i, E[(Γ ++ (E.get r.args.head).block.inputTele r.args.levels r.args.params i).snoc (r.args.inputs i)] ⊢
        r.sections i : r.predicates i)) := do
  let ⟨ht⟩ ← guardProof (fr.args.inputs.size = ι.nnestables)
  let ⟨hv⟩ ← guardProof (fr.predLevels.size = ι.nnestables)
  let ⟨hp⟩ ← guardProof (fr.predicates.size = ι.nnestables)
  let ⟨hb⟩ ← guardProof (fr.sections.size = ι.nnestables)
  let h ← Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G fr.args i
    let input := fr.args.inputs[i.cast ht.symm].2.openBVars G.size (ι.arity i)
    let ⟨Ξ, hΞ⟩ ← pushCtx F ℓ Δ input
    let pred := fr.predicates[i.cast hp.symm].2.openBVars G.size (ι.arity i + 1)
    let sec := fr.sections[i.cast hb.symm].2.openBVars G.size (ι.arity i + 1)
    let u := fr.predLevels[i.cast hv.symm]
    let ⟨hP⟩ ← checkAgainst Ξ pred (.sort u)
    let ⟨hh⟩ ← checkAgainst Ξ sec pred
    let Θ := (I.inputCtx G fr.args i).push input
    pure ⟨show CheckSpec F ℓ Θ pred (.sort u) ∧ CheckSpec F ℓ Θ sec pred by
      subst Ξ Δ
      exact ⟨hP, hh⟩⟩
  pure ⟨by
    intro ζ E Γ r _ _ hS hI hr hps ha
    have ⟨_, hvs, he⟩ := hr.predLevels
    apply forall_and.mp
    intro i
    have ⟨hP, hh⟩ := h.down i
    have hΔ := hr.args.inputCtx i hS hI
    have hw := ((hS.wf.entryWF r.args.head).block.inputTele i hps).appendCtxWF hS.ctxWF
    have hΞ := (Sem.mk hS.env hS.wf hΔ hw).snoc ((hr.args.inputs i).openBVars rfl) (ha i)
    have hd := (hr.predicates i).openBVars rfl
    have ht := hP hΞ hd (.sort (hvs i)) ⟨_, .sortDF⟩
    exact ⟨he ▸ ht, hh hΞ ((hr.sections i).openBVars rfl) hd ⟨_, ht⟩⟩⟩

partial def checkEliminator (G : FCtx) {ι : IndSig} (I : FBlock ι) (r : FEliminator) :
    CheckM F ℓ (PLift (FEliminator.Checked F ℓ G I r)) := do
  let ⟨hr⟩ ← I.checkRecAllowed F ℓ r.level
  let ⟨hs⟩ ← guardProof (r.choices.fields.size = Fin.sum ι.nctors)
  let hf ← Fin.sequenceM fun s : Fin ι.nsorts => Fin.sequenceM fun c : Fin (ι.nctors s) =>
    guardProof (r.choices.fields[(minorIndex ι s c).cast hs.symm].size =
      (ι.ctors s c).nrecFields)
  have hf := hf.down
  let hm ← Fin.sequenceM fun s : Fin ι.nsorts => do
    let ⟨m, h⟩ ← Option.attach r.motives[r.choices.motiveStart + s.val]?
    let t := I.motiveType G.size r (s.cast I.indicesSize.symm)
    let hm ← checkAgainst G m t
    pure ⟨show ∃ x, r.motives[r.choices.motiveStart + s.val]? = some x ∧ CheckSpec F ℓ G x t from
      ⟨m, h, hm.down⟩⟩
  let hq ← Fin.sequenceM fun s : Fin ι.nsorts => Fin.sequenceM fun c : Fin (ι.nctors s) =>
    Fin.sequenceM fun j : Fin (ι.ctors s c).nrecFields => do
      let ⟨Δ, hΔ⟩ ← appendCtx F ℓ G ((I.ctor s c).ordinaryTys r.args.levels r.args.params G.size)
      let h ← checkChoice Δ I r (r.args.params ++ FExpr.fvars G.size (ι.ctors s c).nfields)
        (I.ctor s c).recursive[j.cast (I.arity s c).recursive.symm]
        r.choices.fields[(minorIndex ι s c).cast hs.symm][j.cast (hf s c).symm]
      pure (hΔ ▸ h)
  let hc ← Fin.sequenceM fun s : Fin ι.nsorts => Fin.sequenceM fun c : Fin (ι.nctors s) => do
    let j := r.choices.minorStart + (minorIndex ι s c).val
    let ⟨b, hb⟩ ← Option.attach r.minors[j]?
    let ⟨t, ht⟩ ← Option.attach (I.caseFnType F r G.size s c)
    let hc ← checkAgainst G b t
    pure ⟨show ∃ b t, r.minors[j]? = some b ∧ I.caseFnType F r G.size s c = some t ∧
      CheckSpec F ℓ G b t from ⟨b, t, hb, ht, hc.down⟩⟩
  pure ⟨.intro hs hf hr hm.down hq.down hc.down⟩

partial def checkChoice (G : FCtx) (I : FInductive) (r : FEliminator) (args : FCtx) :
    (fd : FRecField) → (q : FChoice) → CheckM F ℓ (PLift (FChoice.Checked F ℓ G I r args fd q))
  | _, .skip => pure ⟨.skip⟩
  | .leaf .., .leaf => pure ⟨.leaf⟩
  | .input .., .input => pure ⟨.input⟩
  | .pi t u b, .pi q => do
    let ⟨Δ, hΔ⟩ ← pushCtx F ℓ G (t{r.args.levels}.instFVars args)
    let ⟨h⟩ ← checkChoice Δ I r (args.push (.fvar G.size)) b q
    pure ⟨.pi (hΔ ▸ h)⟩
  | .nested p s ls ps as is, .nested m c qs es =>
    match hJ : F[p]? with
    | some (.inductive κ J) => do
      let ⟨ha⟩ ← guardProof (as.size = κ.nnestables)
      let ⟨he⟩ ← guardProof (es.size = κ.nnestables)
      let us := ls.map (·{r.args.levels})
      let params := ps.map fun x => x{r.args.levels}.instFVars args
      let hs ← Fin.sequenceM fun i : Fin κ.nnestables => do
        let ts := FCtx.instTele J.inputs[i.cast J.inputsSize.symm] us params G.size
        let ⟨Δ, hΔ⟩ ← appendCtx F ℓ G ts
        let h ← checkChoice Δ I r
          (args ++ FExpr.fvars G.size (κ.arity i)) as[i.cast ha.symm] es[i.cast he.symm]
        pure (hΔ ▸ h)
      let xs ← Fin.mapM fun i : Fin κ.nnestables => do
        let x := as[i.cast ha.symm].interpret F I r (args ++ FExpr.fvars G.size (κ.arity i))
          (G.size + κ.arity i) es[i.cast he.symm]
        match hx : x with
        | some a => pure (⟨a, hx⟩ : {a : FLifting // x = some a})
        | none => failure
      let r' := FEliminator.ofLiftings G.size p us params (Array.ofFn fun i => (κ.arity i, (xs i).val))
        r.level r.motives r.minors ⟨m, c, qs⟩
      let h ← checkEliminator G J r'
      pure ⟨.nested ha he hJ hs.down (fun i => (xs i).property) h.down⟩
    | _ => failure
  | _, _ => failure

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
  | .ind pos₁ s₁ ls₁ ps₁ as₁ is₁, .ind pos₂ s₂ ls₂ ps₂ as₂ is₂ =>
    some <$> isDefEqCore G (.ind pos₁ s₁ ls₁ ps₁ as₁ is₁) (.ind pos₂ s₂ ls₂ ps₂ as₂ is₂)
  | .natLit p₁ num₁, .natLit p₂ num₂ => do
    if h : p₁ = p₂ ∧ num₁ = num₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    failure
  | .strLit P₁ str₁, .strLit P₂ str₂ => do
    if h : P₁ = P₂ ∧ str₁ = str₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    failure
  | .byteArrayLit P₁ bs₁, .byteArrayLit P₂ bs₂ => do
    if h : P₁ = P₂ ∧ bs₁ = bs₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    failure
  | _, _ => pure none

partial def isDefEqMain (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let some h ← quickDefEqKind G fe₁ fe₂ then return h
  if let some ⟨G₀, _, _, hx, hr₁, hr₂, hc₁, hc₂, hi₁, hi₂⟩ ← prefixDefEq F ℓ G fe₁ fe₂ then
    let ⟨h⟩ ← isDefEq G₀ fe₁ fe₂
    return ⟨h.extend hr₁ hr₂ hc₁ hc₂ hi₁ hi₂ hx⟩
  if let some h ← tryProofIrrel G fe₁ fe₂ then return h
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
  | ⟨.ctor pos₂ s₂ _ _ _ _ fds xs, h⟩ =>
    if hsel : pos₂ = pos ∧ s₂ = s ∧ idx < (fds ++ xs).size then
      some ⟨(fds ++ xs)[idx]'hsel.2.2, RedSpec.trans (RedSpec.frame (.proj pos s idx) h)
        (RedSpec.projCtor hsel.2.2)⟩
    else none
  | _ => none

partial def reduceProjCore (G : FCtx) (pos s idx : Nat) {e₁ : FExpr} :
    {e₂ : FExpr // RedSpec F ℓ G e₁ e₂} →
    CheckM F ℓ (Option {fe : FExpr // RedSpec F ℓ G (.proj pos s idx e₁) fe})
  | ⟨.strLit P str, hr⟩ => do
    if s != 0 || idx != 0 then return none
    if let some ⟨p, h⟩ := accel.string? then
      if hp : pos = p.pos ∧ s = 0 ∧ idx = 0 ∧ P = p.str then
        if let some ⟨hs⟩ ← (p.check str).run then
          return some ⟨.byteArrayLit p.bytes str.toByteArray, by
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
            exact (RedSpec.frame (.proj p.pos 0 0) hr).trans (h.reduce hs)⟩
    let ⟨e₂, h⟩ ← whnf G (FExpr.strLitExpand P str)
    pure (reduceProjCtor G pos s idx ⟨e₂, hr.trans (RedSpec.trans RedSpec.strLit h)⟩)
  | ⟨.byteArrayLit P bs, hr⟩ =>
    if pos == P.byteArray && s == 0 && idx == 0 then
      pure (reduceProjCtor G pos s idx ⟨FExpr.byteArrayLitExpand P bs, hr.trans RedSpec.byteArrayLit⟩)
    else pure none
  | r => pure (reduceProjCtor G pos s idx r)

partial def lazyDeltaProj (G : FCtx) (pos s idx : Nat) (e₁ e₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G (.proj pos s idx e₁) (.proj pos s idx e₂))) := do
  match ← lazyDelta G false e₁ e₂ with
  | .eq h => pure ⟨h.proj⟩
  | .stuck e₃ e₄ hr₁ hr₂ => do
    let ⟨e₅, hr₃⟩ ← whnf G e₃
    let ⟨e₆, hr₄⟩ ← whnf G e₄
    have h₁ := hr₁.trans hr₃
    have h₂ := hr₂.trans hr₄
    if let some ⟨f₁, hf₁⟩ ← reduceProjCore G pos s idx ⟨e₅, h₁⟩ then
      if let some ⟨f₂, hf₂⟩ ← reduceProjCore G pos s idx ⟨e₆, h₂⟩ then
        let ⟨h⟩ ← isDefEq G f₁ f₂
        return ⟨h.ofRedSpec hf₁ hf₂⟩
    let ⟨h⟩ ← isDefEq G e₅ e₆
    pure ⟨(h.ofRedSpec h₁ h₂).proj⟩

partial def tryLazyDeltaProj (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂)))
  | .proj pos₁ s₁ idx₁ e₁, .proj pos₂ s₂ idx₂ e₂ => do
    if hsame : pos₂ = pos₁ ∧ s₂ = s₁ ∧ idx₂ = idx₁ then
      optional do
        let ⟨h⟩ ← lazyDeltaProj G pos₁ s₁ idx₁ e₁ e₂
        pure ⟨by obtain ⟨rfl, rfl, rfl⟩ := hsame; exact h⟩
    else pure none
  | _, _ => pure none

partial def isDefEqStuck (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let some h ← tryLazyDeltaProj G fe₁ fe₂ then return h
  let ⟨fe₃, hr₁⟩ ← whnfCore G false fe₁
  let ⟨fe₄, hr₂⟩ ← whnfCore G false fe₂
  if fe₃ ≠ fe₁ ∨ fe₄ ≠ fe₂ then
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
    | .ind pos₂ s₂ ls ps as is =>
      if hsame : pos₂ = pos ∧ s₂ = s then
        let fctor := I.ctor ⟨s, hK.sort⟩ ⟨0, by rw [hK.ctor]; exact Nat.zero_lt_one⟩
        let ctorTy : FExpr := .ind pos s ls ps as (fctor.instTargetIndices ls ps #[])
        match ← optional (isDefEq G (.ind pos₂ s₂ ls ps as is) ctorTy) with
        | none => return ⟨maj, RedSpec.refl maj⟩
        | some ⟨hc⟩ =>
          return ⟨.ctor pos s 0 ls ps as #[] #[], by
            intro ζ E n Γ e t hS hd he
            have ⟨hpos, hs⟩ := hsame
            subst pos₂ s₂
            have ⟨_, hdt, hty⟩ := ht hS hd he
            have ⟨_, htu⟩ := hty.regular
            have hred : RedSpec F ℓ G ft (.ind pos s ls ps as is) := hq ▸ hr
            have ⟨_, hdI, hTc⟩ := hred hS hdt htu
            have ⟨η₀, hη, hI⟩ := hS.env.inductive hfe
            obtain ⟨t, _, ps', as', _, rfl, rfl, hargs, _⟩ := hdI.ind_inv hη
            obtain ⟨ls', hls, rfl⟩ := hargs.levels
            let a : IndArgs ζ ℓ n ι := ⟨η₀, (⟦ls' ·⟧), ps', as'⟩
            let c : Fin (ι.nctors t) := ⟨0, by rw [hK.ctor]; exact Nat.zero_lt_one⟩
            have hcd := hI.ctors t c
            have hfE : IsEmpty (Fin (ι.ctors t c).nfields) :=
              ⟨fun f => (hK.fields ▸ f : Fin 0).elim0⟩
            have hxE : IsEmpty (Fin (ι.ctors t c).nrecFields) :=
              ⟨fun j => (hK.recFields ▸ j : Fin 0).elim0⟩
            let fs : Subst ζ ℓ (ι.ctors t c).nfields n := hfE.elim
            let xs : Subst ζ ℓ (ι.ctors t c).nrecFields n := hxE.elim
            have hm := (TypeEq.ofDefEq hTc).conv hty
            have ⟨_, hind⟩ := hm.regular
            have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF hind
            have hfargs : ArgsDenote E #[] fs := ⟨by simp [hK.fields, c], hfE.elim⟩
            have hxargs : ArgsDenote E #[] xs := ⟨by simp [hK.recFields, c], hxE.elim⟩
            have hctorD := hargs.ctor t c hfargs hxargs
            have hi := hcd.instTargetIndices hargs.levelsSize hls hargs.params hfargs
            have hctorT := Defeq.ctor_congr (a₁ := a) (a₂ := a) (c := c)
              (fds₁ := fs) (fds₂ := fs) (recFds₁ := xs) (recFds₂ := xs)
              hS.wf (.id hS.ctxWF) rfl rfl hp ha hfE.elim hxE.elim
            have ⟨_, hctorTy⟩ := hctorT.regular
            have hcc := hc hS hdI (hargs.ind t hi) hind hctorTy
            have hctor := (TypeEq.ofDefEq hcc).symm.conv hctorT
            have ⟨l₀, hl₀, he₀⟩ := hI.level
            have hzero : (E.get η₀).block.level = .zero := by
              rw [hK.level] at hl₀
              rw [← he₀, hl₀.eq_zero]
              rfl
            have hprop := (Defeq.ind_result (a₂ := a) hind).conv hind
            have hirrel := Defeq.proofIrrel (by simpa [a, hzero, Expr.prop] using hprop) hm hctor
            exact ⟨_, hctorD, Defeq.retype hS.wf hS.ctxWF hirrel he⟩⟩
      else return ⟨maj, RedSpec.refl maj⟩
    | _ => return ⟨maj, RedSpec.refl maj⟩
  | _ => return ⟨maj, RedSpec.refl maj⟩

partial def majorToCtor (G : FCtx) (pos s : Nat) :
    (maj : FExpr) → CheckM F ℓ {maj₂ : FExpr // RedSpec F ℓ G maj maj₂}
  | .natLit p num => do
    let ⟨maj₂, h⟩ := litToCtor F G.size (.natLit p num)
    pure ⟨maj₂, RedSpec.ofRed h⟩
  | maj => etaMajor G pos s maj

partial def etaMajor (G : FCtx) (pos s : Nat) (maj : FExpr) :
    CheckM F ℓ {maj' : FExpr // RedSpec F ℓ G maj maj'} := do
  match F[pos]? with
  | some (.inductive ι _) =>
    if maj matches .ctor .. || !ι.hasEta[s]?.getD false then
      return ⟨maj, RedSpec.refl maj⟩
    match ← etaStruct G maj with
    | some r => pure r
    | none => pure ⟨maj, RedSpec.refl maj⟩
  | _ => pure ⟨maj, RedSpec.refl maj⟩

partial def etaStruct (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}) :=
  optional (etaStructCore G fe₁)

partial def etaStructCore (G : FCtx) (fe₁ : FExpr) :
    CheckM F ℓ {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂} := do
  if fe₁ matches .ctor .. then failure
  let ⟨ft, ht⟩ ← inferOnly G fe₁
  let ⟨ft₂, hred⟩ ← whnf G ft
  match hq : ft₂ with
  | .ind pos s ls ps as is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨hc⟩ ← guardProof (0 < ι.nctors ⟨s, hs⟩)
      let ⟨hstruct⟩ ← guardProof (IsStructure ι ⟨s, hs⟩ ⟨0, hc⟩)
      let ctor := I.ctor ⟨s, hs⟩ ⟨0, hc⟩
      pure ⟨ctor.rebuildTerm ⟨pos, ls, ps, as⟩ s fe₁, by
        intro ζ E n Γ e t hS hd he
        have ⟨_, hdt, hty⟩ := ht hS hd he
        have ⟨_, htu⟩ := hty.regular
        have hred' : RedSpec F ℓ G ft (.ind pos s ls ps as is) := hq ▸ hred
        have ⟨_, hdI, hTc⟩ := hred' hS hdt htu
        have ⟨η₀, hη, hI⟩ := hS.env.inductive hfe
        obtain ⟨s', ls', ps', as', _, rfl, rfl, hargs, _⟩ := hdI.ind_inv hη
        let c : Fin (ι.nctors s') := ⟨0, hc⟩
        let a : IndArgs ζ ℓ n ι := ⟨η₀, ls', ps', as'⟩
        have hcd : FCtor.Denotes E ctor ((E.get η₀).block.ctors s' c) := hI.ctors s' c
        have hm := (TypeEq.ofDefEq hTc).conv hty
        have ⟨_, hind⟩ := hm.regular
        have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF hind
        have heta := hstruct.rebuildTerm_eta hS.wf (.id hS.ctxWF) hp ha hm
        have hden : FExpr.Denotes E 0 (ctor.rebuildTerm ⟨pos, ls, ps, as⟩ s'.val fe₁)
            (hstruct.rebuildTerm a e) :=
          hargs.ctor s' c
            ⟨by simpa [FExpr.projFields] using hcd.ordinarySize, fun f => by
              simp [FExpr.projFields]
              exact .proj hd⟩
            ⟨by simpa using hcd.recursiveSize, fun j => by
              simp [hcd.ordinarySize]
              exact .proj hd⟩
        exact ⟨_, hden, Defeq.retype hS.wf hS.ctxWF heta he⟩⟩
    | _ => failure
  | _ => failure

partial def isDefEqStruct (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) :=
  (do
    unless fe₁ matches .ctor .. do failure
    let ⟨fe₃, hη⟩ ← etaStructCore G fe₂
    let ⟨hc⟩ ← isDefEq G fe₁ fe₃
    pure ⟨hc.ofRedSpec (RedSpec.refl _) hη⟩) <|>
  do
    unless fe₂ matches .ctor .. do failure
    let ⟨fe₃, hη⟩ ← etaStructCore G fe₁
    let ⟨hc⟩ ← isDefEq G fe₃ fe₂
    pure ⟨hc.ofRedSpec hη (RedSpec.refl _)⟩

partial def isDefEqUnitLike (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  let ⟨h⟩ ← isUnitLike G fe₁
  let ⟨ft₁, ht₁⟩ ← inferOnly G fe₁
  let ⟨ft₂, ht₂⟩ ← inferOnly G fe₂
  let ⟨hteq⟩ ← checkTypeEq G ft₁ ft₂
  pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
    have ⟨_, hdt₁, hty₁⟩ := ht₁ hS hd₁ he₁
    have ⟨_, hdt₂, hty₂⟩ := ht₂ hS hd₂ he₂
    have hteq' := hteq hS hdt₁ hdt₂ hty₁.regular hty₂.regular
    exact Defeq.retype hS.wf hS.ctxWF (h hS hd₁ hty₁ (hteq'.symm.conv hty₂)) he₁⟩

partial def isUnitLike (G : FCtx) (fe : FExpr) :
    CheckM F ℓ (PLift (∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄
      ⦃e₁ e₂ t : Expr ζ ℓ n⦄,
      Sem F G E Γ →
      FExpr.Denotes E 0 fe e₁ →
      E[Γ] ⊢ e₁ : t →
      E[Γ] ⊢ e₂ : t →
      E[Γ] ⊢ e₁ ≡ e₂ : t)) := do
  let ⟨ft, ht⟩ ← inferOnly G fe
  if let some ⟨hp⟩ ← isProp G ft then
    return ⟨fun {_ _ _ _ _ _ _} hS hd => hp.irrel ht hS hd⟩
  let ⟨ft', hred⟩ ← whnf G ft
  match hq : ft' with
  | .forallE dom cod =>
    let ⟨G', hG⟩ ← pushCtx F ℓ G dom
    let ⟨hb⟩ ← isUnitLike G' (.app fe (.fvar G.size))
    pure ⟨fun {ζ E n Γ e₁ e₂ _} hS hd₁ he₁ he₂ => by
      subst hG
      have hn := hS.size
      subst hn
      have ⟨_, hdt, hty⟩ := ht hS hd₁ he₁
      have ⟨_, htu⟩ := hty.regular
      have hred' : RedSpec F ℓ G ft (.forallE dom cod) := hq ▸ hred
      have ⟨_, .forallE (t' := t) hdom _, hc⟩ := hred' hS hdt htu
      have hf₁ := (TypeEq.ofDefEq hc).conv hty
      have hf₂ := (Defeq.uniqTy hS.wf hS.ctxWF he₁ hf₁).conv he₂
      have ⟨⟨_, hd⟩, ⟨_, ht⟩⟩ := hc.right.forallE_inv
      have hΔ := hS.snoc hdom hd
      have hv : FExpr.Denotes (ℓ := ℓ) E 0 (.fvar G.size) (.var (Fin.last G.size)) :=
        .fvar (by omega)
      have heq := hb hΔ (.app hd₁.wk hv)
        (Ctx.pi_applyBound (Δ := .snoc .nil t) hΔ.ctxWF hf₁)
        (Ctx.pi_applyBound (Δ := .snoc .nil t) hΔ.ctxWF hf₂)
      have hw := hd.wk t
      have hη₁ := Defeq.eta hd ht (by simpa [Expr.wk] using hw)
        (by simpa [Expr.wk] using hf₁.wk t) hf₁
      have hη₂ := Defeq.eta hd ht (by simpa [Expr.wk] using hw)
        (by simpa [Expr.wk] using hf₂.wk t) hf₂
      exact Defeq.retype hS.wf hS.ctxWF
        (hη₁.symm.trans ((Defeq.lamDF hd ht ht heq heq).trans hη₂)) he₁⟩
  | .ind pos s ls ps as is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProof (s < ι.nsorts)
      let ⟨hc⟩ ← guardProof (0 < ι.nctors ⟨s, hs⟩)
      let ⟨hstruct⟩ ← guardProof (IsStructure ι ⟨s, hs⟩ ⟨0, hc⟩)
      let ctor := I.ctor ⟨s, hs⟩ ⟨0, hc⟩
      let hf ← Fin.sequenceM fun f : Fin (ctor.ordinary.size + ctor.recursive.size) =>
        isUnitLike G (.proj pos s f.val fe)
      pure ⟨fun {ζ E n Γ e₁ e₂ _} hS hd₁ he₁ he₂ => by
        have ⟨_, hdt, hty⟩ := ht hS hd₁ he₁
        have ⟨_, htu⟩ := hty.regular
        have hred' : RedSpec F ℓ G ft (.ind pos s ls ps as is) := hq ▸ hred
        have ⟨_, hdI, hTc⟩ := hred' hS hdt htu
        have ⟨η₀, hη, hI⟩ := hS.env.inductive hfe
        obtain ⟨s', ls', ps', as', _, rfl, rfl, _, _⟩ := hdI.ind_inv hη
        let c : Fin (ι.nctors s') := ⟨0, hc⟩
        let a : IndArgs ζ ℓ n ι := ⟨η₀, ls', ps', as'⟩
        have hcd : FCtor.Denotes E ctor ((E.get η₀).block.ctors s' c) := hI.ctors s' c
        have hm₁ := (TypeEq.ofDefEq hTc).conv hty
        have hm₂ := (Defeq.uniqTy hS.wf hS.ctxWF he₁ hm₁).conv he₂
        have ⟨_, hind⟩ := hm₁.regular
        have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF hind
        have heq := hstruct.ext hS.wf (.id hS.ctxWF) hp ha hm₁ hm₂
          (fun f => by
            have hlt : f.val < ctor.ordinary.size := hcd.ordinarySize.symm ▸ f.isLt
            exact hf.down ⟨f.val, by omega⟩ hS (.proj hd₁))
          (fun j => by
            have hlt : j.val < ctor.recursive.size := hcd.recursiveSize.symm ▸ j.isLt
            exact hf.down ⟨(ι.ctors s' c).nfields + j.val, by have := hcd.ordinarySize; omega⟩ hS
              (.proj hd₁))
        exact Defeq.retype hS.wf hS.ctxWF heq he₁⟩
    | _ => failure
  | _ => failure

partial def inferSortedLevel (G : FCtx) (fe : FExpr) :
    CheckM F ℓ {l : FLevel // InferSpec F ℓ G fe (.sort l)} := do
  let ⟨tt, ht⟩ ← infer G fe
  let ⟨l, hl⟩ ← ensureSort G tt
  pure ⟨l, fun {_ _ _ _ _} hS hd =>
    have ⟨_, htt, hty⟩ := ht hS hd
    have ⟨_, hl', hconv⟩ := hl hS htt hty.regular
    ⟨_, .sort hl', hconv.conv hty⟩⟩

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
    failure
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
    let some ⟨fe₃, hr⟩ ← unfoldDefinition G fe₁ | failure
    pure (Lazy.ofRed hr (RedSpec.refl _) (← lazyStep G offsets fe₃ fe₂))
  | none, some _ => do
    if let some ⟨fe₃, hr⟩ ← tryUnfoldProjApp G fe₁ then
      return Lazy.ofRed hr (RedSpec.refl _) (← lazyStep G offsets fe₃ fe₂)
    let some ⟨fe₄, hr⟩ ← unfoldDefinition G fe₂ | failure
    pure (Lazy.ofRed (RedSpec.refl _) hr (← lazyStep G offsets fe₁ fe₄))
  | some (pos₁, h₁), some (pos₂, h₂) => do
    match Hints.compare h₁ h₂ with
    | .lt => do
      let some ⟨fe₃, hr⟩ ← unfoldDefinition G fe₁ | failure
      pure (Lazy.ofRed hr (RedSpec.refl _) (← lazyStep G offsets fe₃ fe₂))
    | .gt => do
      let some ⟨fe₄, hr⟩ ← unfoldDefinition G fe₂ | failure
      pure (Lazy.ofRed (RedSpec.refl _) hr (← lazyStep G offsets fe₁ fe₄))
    | .eq => do
      if fe₁ matches .app .. && fe₂ matches .app .. && pos₁ == pos₂ && h₁ matches .regular _ then
        unless ← failedBefore fe₁ fe₂ do
          match ← optional (isDefEqArgs G fe₁ fe₂) with
          | some ⟨h⟩ => return .eq h
          | none => modify fun c => { c with failure := c.failure.insert (fe₁, fe₂) }
      let some ⟨fe₃, hr₁⟩ ← unfoldDefinition G fe₁ | failure
      let some ⟨fe₄, hr₂⟩ ← unfoldDefinition G fe₂ | failure
      pure (Lazy.ofRed hr₁ hr₂ (← lazyStep G offsets fe₃ fe₄))

partial def lazyStep (G : FCtx) (offsets : Bool) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Lazy F ℓ G fe₁ fe₂) := do
  if let some ⟨h⟩ ← quickDefEq G fe₁ fe₂ then return .eq h
  lazyDelta G offsets fe₁ fe₂

partial def isDefEqArgs (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let .const pos₁ ls₁ := fe₁.appHead then
    if let .const pos₂ ls₂ := fe₂.appHead then
      unless pos₁ == pos₂ do failure
      let _ ← isDefEqLevels ℓ ls₁ ls₂
  isDefEqApp G fe₁ fe₂

partial def isDefEqApp (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂))
  | .app f a, .app g b => do
    let ⟨ha⟩ ← isDefEq G a b
    let ⟨hf⟩ ← isDefEqApp G f g
    pure ⟨DefEqSpec.app hf ha⟩
  | .const pos₁ ls₁, .const pos₂ ls₂ => do
    let ⟨rfl⟩ ← guardProof (pos₁ = pos₂)
    let ⟨hl⟩ ← isDefEqLevels ℓ ls₁ ls₂
    pure ⟨fun {_ _ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => by
      have .const hls₁ hη₁ hls₁' := hd₁
      have .const hls₂ hη₂ hls₂' := hd₂
      cases hη₁.symm.trans hη₂
      rw [hl hls₁ hls₂ hls₁' hls₂'] at he₁ ⊢
      exact he₁⟩
  | fe₁, fe₂ => do
    if heq : fe₁ = fe₂ then return ⟨heq ▸ DefEqSpec.refl fe₁⟩
    failure

partial def isDefEqSpine (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂))
  | .app f a, .app g b => do
    let ⟨hf⟩ ← isDefEqSpine G f g
    let ⟨ha⟩ ← isDefEq G a b
    pure ⟨DefEqSpec.app hf ha⟩
  | fe₁, fe₂ => isDefEq G fe₁ fe₂

partial def isDefEqArr (G : FCtx) (xs ys : FCtx) (h : ys.size = xs.size) :
    CheckM F ℓ (PLift (∀ i : Fin xs.size,
      DefEqSpec F ℓ G (xs[i.val]'i.isLt) (ys[i.val]'(by omega)))) :=
  Fin.sequenceM fun i => isDefEq G (xs[i.val]'i.isLt) (ys[i.val]'(by omega))

partial def isDefEqFields (G : FCtx) (xs ys : FCtx) (h : ys.size = xs.size) :
    CheckM F ℓ (PLift (∀ i : Fin xs.size, ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄
      ⦃Γ : Ctx ζ ℓ 0 n⦄ ⦃e₁ e₂ t : Expr ζ ℓ n⦄,
      Sem F G E Γ →
      FExpr.Denotes E 0 (xs[i.val]'i.isLt) e₁ →
      FExpr.Denotes E 0 (ys[i.val]'(by omega)) e₂ →
      E[Γ] ⊢ e₁ : t →
      E[Γ] ⊢ e₂ : t →
      E[Γ] ⊢ e₁ ≡ e₂ : t)) :=
  Fin.sequenceM fun i : Fin xs.size => do
    let x := xs[i.val]'i.isLt
    let y := ys[i.val]'(by omega)
    if heq : x = y then
      have hxy : DefEqSpec F ℓ G x y := heq ▸ DefEqSpec.refl x
      return ⟨fun {_ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => hxy hS hd₁ hd₂ he₁ he₂⟩
    let ⟨ft, ht⟩ ← inferOnly G x
    if let some ⟨hp⟩ ← isProp G ft then
      return ⟨fun {_ _ _ _ _ _ _} hS hd _ => hp.irrel ht hS hd⟩
    let ⟨hxy⟩ ← isDefEq G x y
    pure ⟨fun {_ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => hxy hS hd₁ hd₂ he₁ he₂⟩

partial def isDefEqIndArgs (G : FCtx) {ι : IndSig} (I : FBlock ι) (fa₁ fa₂ : FIndArgs) :
    CheckM F ℓ (PLift (∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃Γ : Ctx ζ ℓ 0 G.size⦄ ⦃a₁ a₂ : IndArgs ζ ℓ G.size ι⦄,
      Sem F G E Γ →
      FInductive.Denotes E I (E.get a₁.head).block →
      FIndArgs.Denotes E fa₁ a₁ →
      FIndArgs.Denotes E fa₂ a₂ →
      a₁.levels = a₂.levels ∧
      (∀ p, EqWhenTyped E Γ (a₁.params p) (a₂.params p)) ∧
      ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢ ok →
        EqWhenTyped E (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
          (a₁.inputs i) (a₂.inputs i))) := do
  let ⟨hl⟩ ← isDefEqLevels ℓ fa₁.levels fa₂.levels
  let ⟨hp⟩ ← guardProof (fa₂.params.size = fa₁.params.size)
  let ⟨ep⟩ ← isDefEqArr G fa₁.params fa₂.params hp
  let ⟨hs₁⟩ ← guardProof (fa₁.inputs.size = ι.nnestables)
  let ⟨hs₂⟩ ← guardProof (fa₂.inputs.size = ι.nnestables)
  let ha ← Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G fa₁ i
    let x := fa₁.inputs[i.cast hs₁.symm].2.openBVars G.size (ι.arity i)
    let y := fa₂.inputs[i.cast hs₂.symm].2.openBVars G.size (ι.arity i)
    let ⟨h⟩ ← isDefEq Δ x y
    pure ⟨show DefEqSpec F ℓ (I.inputCtx G fa₁ i) x y from hΔ ▸ h⟩
  pure ⟨by
    intro ζ E Γ a₁ a₂ hS hI hd₁ hd₂
    have ⟨_, hl₁, he₁⟩ := hd₁.levels
    have ⟨_, hl₂, he₂⟩ := hd₂.levels
    refine ⟨he₁.symm.trans ((hl hd₁.levelsSize hd₂.levelsSize hl₁ hl₂).trans he₂), ?_, ?_⟩
    · exact fun p _ _ ht₁ ht₂ => ep (p.cast hd₁.params.size.symm) hS
        (hd₁.params.denotes p) (hd₂.params.denotes p) ht₁ ht₂
    · exact fun i hw _ _ ht₁ ht₂ => ha.down i ⟨hS.env, hS.wf, hd₁.inputCtx i hS hI, hw⟩
        ((hd₁.inputs i).openBVars rfl) ((hd₂.inputs i).openBVars rfl) ht₁ ht₂⟩

partial def isDefEqOverInputs (G : FCtx) {ι : IndSig} (I : FBlock ι) (a : FIndArgs)
    (xs₁ xs₂ : Array (Nat × FExpr)) :
    CheckM F ℓ (PLift (∀ i : Fin ι.nnestables,
      ∃ (ht : i.val < a.inputs.size) (h₁ : i.val < xs₁.size) (h₂ : i.val < xs₂.size),
      DefEqSpec F ℓ ((I.inputCtx G a i).push (a.inputs[i.val].2.openBVars G.size (ι.arity i)))
        (xs₁[i.val].2.openBVars G.size (ι.arity i + 1)) (xs₂[i.val].2.openBVars G.size (ι.arity i + 1)))) := do
  let ⟨ht⟩ ← guardProof (a.inputs.size = ι.nnestables)
  let ⟨h₁⟩ ← guardProof (xs₁.size = ι.nnestables)
  let ⟨h₂⟩ ← guardProof (xs₂.size = ι.nnestables)
  Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G a i
    let input := a.inputs[i.cast ht.symm].2.openBVars G.size (ι.arity i)
    let ⟨Ξ, hΞ⟩ ← pushCtx F ℓ Δ input
    let h ← isDefEq Ξ (xs₁[i.cast h₁.symm].2.openBVars G.size (ι.arity i + 1))
      (xs₂[i.cast h₂.symm].2.openBVars G.size (ι.arity i + 1))
    pure ⟨⟨ht.symm ▸ i.isLt, h₁.symm ▸ i.isLt, h₂.symm ▸ i.isLt, hΔ ▸ hΞ ▸ h.down⟩⟩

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
    let ⟨rfl⟩ ← guardProof (i = j)
    pure ⟨DefEqSpec.refl _⟩
  | .app f a, .app g b => do
    unless (FExpr.app f a).appArity == (FExpr.app g b).appArity do failure
    isDefEqSpine G (.app f a) (.app g b)
  | .ind pos₁ s₁ ls₁ ps₁ as₁ is₁, .ind pos₂ s₂ ls₂ ps₂ as₂ is₂ => do
    let ⟨hpos⟩ ← guardProof (pos₁ = pos₂ ∧ s₁ = s₂)
    let ⟨.inductive ι I, hI⟩ ← Option.attach F[pos₁]? | failure
    let ⟨hi⟩ ← guardProof (is₂.size = is₁.size)
    let ⟨ha⟩ ← isDefEqIndArgs G I ⟨pos₁, ls₁, ps₁, as₁⟩ ⟨pos₂, ls₂, ps₂, as₂⟩
    let ⟨ei⟩ ← isDefEqArr G is₁ is₂ hi
    pure ⟨by
      intro ζ E n Γ _ _ _ _ hS hd₁ hd₂ he₁ he₂
      obtain ⟨rfl, rfl⟩ := hpos
      have hn := hS.size
      subst n
      have ⟨_, hη, hD⟩ := hS.env.inductive hI
      obtain ⟨_, _, _, _, _, rfl, rfl, ha₁, hi₁⟩ := hd₁.ind_inv hη
      obtain ⟨_, _, _, _, _, hs, rfl, ha₂, hi₂⟩ := hd₂.ind_inv hη
      obtain rfl := Fin.ext hs
      obtain ⟨rfl, hp, ht⟩ := ha hS hD ha₁ ha₂
      exact EqWhenTyped.ind hS.wf hS.ctxWF hp ht (fun i _ _ hx hy =>
        ei (i.cast hi₁.size.symm) hS (hi₁.denotes i) (hi₂.denotes i) hx hy) he₁ he₂⟩
  | .ctor pos₁ s₁ c₁ ls₁ ps₁ as₁ fds₁ recFds₁,
      .ctor pos₂ s₂ c₂ ls₂ ps₂ as₂ fds₂ recFds₂ => do
    let ⟨hpos⟩ ← guardProof (pos₁ = pos₂ ∧ s₁ = s₂ ∧ c₁ = c₂)
    let ⟨.inductive ι I, hI⟩ ← Option.attach F[pos₁]? | failure
    let ⟨hf⟩ ← guardProof (fds₂.size = fds₁.size)
    let ⟨hr⟩ ← guardProof (recFds₂.size = recFds₁.size)
    let ⟨ha⟩ ← isDefEqIndArgs G I ⟨pos₁, ls₁, ps₁, as₁⟩ ⟨pos₂, ls₂, ps₂, as₂⟩
    let ⟨ef⟩ ← isDefEqFields G fds₁ fds₂ hf
    let ⟨er⟩ ← isDefEqFields G recFds₁ recFds₂ hr
    pure ⟨by
      intro ζ E n Γ _ _ _ _ hS hd₁ hd₂ he₁ he₂
      obtain ⟨rfl, rfl, rfl⟩ := hpos
      have hn := hS.size
      subst n
      have ⟨_, hη, hD⟩ := hS.env.inductive hI
      obtain ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, ha₁, hf₁, hr₁⟩ := hd₁.ctor_inv hη
      obtain ⟨_, _, _, _, _, _, _, hs, hc, rfl, ha₂, hf₂, hr₂⟩ := hd₂.ctor_inv hη
      obtain rfl := Fin.ext hs
      obtain rfl := Fin.ext hc
      obtain ⟨rfl, hp, ht⟩ := ha hS hD ha₁ ha₂
      exact EqWhenTyped.ctor hS.wf hS.ctxWF hp ht
        (fun f _ hx hy => ef (f.cast hf₁.size.symm) hS (hf₁.denotes f) (hf₂.denotes f) hx hy)
        (fun j _ hx hy => er (j.cast hr₁.size.symm) hS (hr₁.denotes j) (hr₂.denotes j) hx hy) he₁ he₂⟩
  | .recr pos₁ s₁ ls₁ ps₁ as₁ vs₁ preds₁ secs₁ l₁ ms₁ mins₁ qs₁ is₁ maj₁,
      .recr pos₂ s₂ ls₂ ps₂ as₂ vs₂ preds₂ secs₂ l₂ ms₂ mins₂ qs₂ is₂ maj₂ => do
    let ⟨hpos⟩ ← guardProof (pos₁ = pos₂ ∧ s₁ = s₂ ∧ qs₁ = qs₂)
    let ⟨.inductive ι I, hI⟩ ← Option.attach F[pos₁]? | failure
    let a₁ : FIndArgs := ⟨pos₁, ls₁, ps₁, as₁⟩
    let a₂ : FIndArgs := ⟨pos₂, ls₂, ps₂, as₂⟩
    let ⟨hv⟩ ← isDefEqLevels ℓ vs₁ vs₂
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    let ⟨hm⟩ ← guardProof (ms₂.size = ms₁.size)
    let ⟨hc⟩ ← guardProof (mins₂.size = mins₁.size)
    let ⟨hi⟩ ← guardProof (is₂.size = is₁.size)
    let ⟨ha⟩ ← isDefEqIndArgs G I a₁ a₂
    let ⟨eP⟩ ← isDefEqOverInputs G I a₁ preds₁ preds₂
    let ⟨eh⟩ ← isDefEqOverInputs G I a₁ secs₁ secs₂
    let ⟨em⟩ ← isDefEqArr G ms₁ ms₂ hm
    let ⟨ec⟩ ← isDefEqArr G mins₁ mins₂ hc
    let ⟨ei⟩ ← isDefEqArr G is₁ is₂ hi
    let ⟨ea⟩ ← isDefEq G maj₁ maj₂
    pure ⟨by
      intro ζ E n Γ _ _ _ _ hS hd₁ hd₂ he₁ he₂
      obtain ⟨rfl, rfl, rfl⟩ := hpos
      have hn := hS.size
      subst n
      have ⟨_, hη, hD⟩ := hS.env.inductive hI
      obtain ⟨_, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩, _, _, _, _, _, rfl, rfl, hr₁, hi₁, hx₁⟩ :=
        FExpr.Denotes.recr_inv (fr := ⟨a₁, vs₁, preds₁, secs₁, l₁, ms₁, mins₁, qs₁⟩) hd₁
      obtain ⟨_, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩, _, _, _, _, _, hs, rfl, hr₂, hi₂, hx₂⟩ :=
        FExpr.Denotes.recr_inv (fr := ⟨a₂, vs₂, preds₂, secs₂, l₂, ms₂, mins₂, qs₁⟩) hd₂
      cases hη.symm.trans hr₁.args.head
      cases hη.symm.trans hr₂.args.head
      obtain rfl := Fin.ext hs
      obtain ⟨rfl, hp, ht⟩ := ha hS hD hr₁.args hr₂.args
      obtain ⟨_, hv₁, rfl⟩ := hr₁.predLevels
      obtain ⟨_, hv₂, rfl⟩ := hr₂.predLevels
      obtain ⟨_, hl₁, rfl⟩ := hr₁.level
      obtain ⟨_, hl₂, rfl⟩ := hr₂.level
      have hq₂ := hr₂.choices.cast hm hc
      dsimp only at hq₂
      rw [← hl hl₁ hl₂] at hq₂
      rw [← hv hr₁.predLevelsSize hr₂.predLevelsSize hv₁ hv₂, ← hl hl₁ hl₂] at he₂ ⊢
      have hΞ i := (hr₁.args.inputCtx i hS hD).snoc ((hr₁.args.inputs i).openBVars rfl)
      apply EqWhenTyped.recr hS.wf hS.ctxWF hr₁.choices hq₂ hp ht ?_ ?_ ?_ ?_ ?_ ?_ he₁ he₂
      · intro i hw _ _ hx hy
        have ⟨_, _, _, h⟩ := eP i
        exact h ⟨hS.env, hS.wf, hΞ i, hw⟩
          ((hr₁.predicates i).openBVars rfl) ((hr₂.predicates i).openBVars rfl) hx hy
      · intro i hw _ _ hx hy
        have ⟨_, _, _, h⟩ := eh i
        exact h ⟨hS.env, hS.wf, hΞ i, hw⟩
          ((hr₁.sections i).openBVars rfl) ((hr₂.sections i).openBVars rfl) hx hy
      · exact fun i _ _ hx hy => em i hS (hr₁.motives i) (hr₂.motives (i.cast hm.symm)) hx hy
      · exact fun i _ _ hx hy => ec i hS (hr₁.minors i) (hr₂.minors (i.cast hc.symm)) hx hy
      · exact fun i _ _ hx hy => ei (i.cast hi₁.size.symm) hS (hi₁.denotes i) (hi₂.denotes i) hx hy
      · exact fun _ _ hx hy => ea hS hx₁ hx₂ hx hy⟩
  | .quot pos₁ l₁ α₁ r₁, .quot pos₂ l₂ α₂ r₂ => do
    let ⟨rfl⟩ ← guardProof (pos₁ = pos₂)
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
    let ⟨rfl⟩ ← guardProof (pos₁ = pos₂)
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
    let ⟨rfl⟩ ← guardProof (pos₁ = pos₂)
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
    let ⟨rfl⟩ ← guardProof (pos₁ = pos₂)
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
  | .strLit .., _ | _, .strLit .. => failure
  | .byteArrayLit .., _ | _, .byteArrayLit .. => failure
  | .natLit p num, fe₂ => do
    let ⟨fe₃, hr⟩ := litToCtor F G.size (.natLit p num)
    let ⟨h⟩ ← isDefEqCore G fe₃ fe₂
    pure ⟨h.ofRedSpec (RedSpec.ofRed hr) (RedSpec.refl _)⟩
  | fe₁, .natLit p num => do
    let ⟨h⟩ ← isDefEqCore G (.natLit p num) fe₁
    pure ⟨h.symm⟩
  | _, _ => failure

end

def isDefEqAt (G : FCtx) (ft fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqAtSpec F ℓ G ft fe₁ fe₂)) := do
  let ⟨h₁⟩ ← checkTyped F ℓ hints accel G fe₁ ft
  let ⟨h₂⟩ ← checkAgainst F ℓ hints accel G fe₂ ft
  let ⟨h⟩ ← isDefEq F ℓ hints accel G fe₁ fe₂
  pure ⟨fun {_ _ _ _ _ _ _} hS hdt hd₁ hd₂ => by
    have hty₁ := h₁ hS hd₁ hdt
    exact h hS hd₁ hd₂ hty₁ (h₂ hS hd₂ hdt hty₁.regular)⟩

end Metalean.Checker.Fast
