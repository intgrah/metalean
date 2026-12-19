/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.CheckEliminator
public import Metalean.Checker.Fast.Reduce
public import Metalean.Checker.Fast.StrLit
public import Metalean.Injectivity.Inversion
public import Metalean.Typing.Structure
import Metalean.Meta.IfRfl
import Metalean.Meta.Typing
import Metalean.Typing.Env
import Metalean.Typing.Telescope
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace Metalean.Checker.Fast

def requireSome {m : Type → Type*} [Monad m] [MonadExcept Failure m] {α : Type} (e : Failure) :
    (x : Option α) → m {a : α // x = some a}
  | some a => pure ⟨a, rfl⟩
  | none => throw e

def requireScope {m : Type → Type*} [Monad m] [MonadExcept Failure m] (e : Failure)
    (xs : Array (Nat × FExpr)) (i k : Nat) : m {hi : i < xs.size // xs[i].1 = k} := do
  let ⟨hi⟩ ← guardProofOr (i < xs.size) e
  let hk ← guardProofOr (xs[i].1 = k) e
  pure ⟨hi, hk.down⟩

def FBlock.inputCtx {ι : IndSig} (I : FBlock ι) (G : FCtx) (ls : Array FLevel) (ps : FCtx)
    (i : Fin ι.nnestables) : FCtx :=
  G ++ FCtx.instTele I.inputs[i.cast I.inputsSize.symm] ls ps G.size

variable {F : FEnv} {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {G : FCtx} {Γ : Ctx ζ ℓ 0 G.size}
  {ι : IndSig} {I : FBlock ι} {B : Inductive ζ ι} {ls : Array FLevel}
  {ls' : Fin ι.nlevels → RawLevel ℓ} {ps : FCtx} {eps : Subst ζ ℓ ι.nparams G.size}

def InputsSpec (F : FEnv) (ℓ : Nat) (G : FCtx) {ι : IndSig} (I : FBlock ι) (a : FIndArgs) : Prop :=
  ∀ i : Fin ι.nnestables, ∃ hi : i.val < a.inputs.size, a.inputs[i.val].1 = ι.arity i ∧
    CheckSpec F ℓ (I.inputCtx G a.levels a.params i) (a.inputs[i.val].2.openBVars G.size (ι.arity i))
      (.sort (I.inputLevels[i.cast I.inputLevelsSize.symm]){a.levels})

theorem InputsSpec.at {pos : Nat}
    {as : Array (Nat × FExpr)} {as' : (i : Fin ι.nnestables) → Expr ζ ℓ (G.size + ι.arity i)}
    (hls : ls.size = ι.nlevels) (has : as.size = ι.nnestables) :
    InputsSpec F ℓ G I ⟨pos, ls, ps, as⟩ →
    Sem F G E Γ →
    FInductive.Denotes E I B →
    Metalean.InductiveWF E B →
    (∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)) →
    ArgsDenote E ps eps →
    (∀ p, E[Γ] ⊢ eps p : B.paramType (⟦ls' ·⟧) eps p) →
    (∀ i, FExpr.Denotes E (0 + ι.arity i) (as[i.val]'(has.symm ▸ i.isLt)).2 (as' i)) →
    ∃ eas : (i : Fin ι.nnestables) → Expr ζ ℓ (G.size + ι.arity i),
      (∀ i, FExpr.Denotes E (ι.arity i) (as[i.val]'(has.symm ▸ i.isLt)).2 (eas i)) ∧
      ∀ i, E[Γ ++ B.inputTele (⟦ls' ·⟧) eps i] ⊢
        eas i : .sort (B.inputLevels i){fun j => (⟦ls' j⟧ : Level ℓ)} := by
  intro ha hS hI hB hls' hargs hepsT had
  suffices ∀ i : Fin ι.nnestables, ∃ e,
      FExpr.Denotes E (ι.arity i) (as[i.val]'(has.symm ▸ i.isLt)).2 e ∧
      E[Γ ++ B.inputTele (⟦ls' ·⟧) eps i] ⊢ e : .sort (B.inputLevels i){fun j => (⟦ls' j⟧ : Level ℓ)} by
    have ⟨es, he⟩ := Fin.exists_forall this
    exact ⟨es, forall_and.mp he⟩
  intro i
  have ⟨_, _, hcheck⟩ := ha i
  have had := had i
  rw [Nat.zero_add] at had
  have hS' := hS.append ((hI.inputs i).instTele hls hls' hargs) (hB.inputTele i hepsT)
  have ⟨u, hu, he⟩ := hI.inputLevels i
  have hlD : FExpr.Denotes E 0 (.sort (I.inputLevels[i.cast I.inputLevelsSize.symm]){ls})
      (.sort (B.inputLevels i){fun j => (⟦ls' j⟧ : Level ℓ)} : Expr ζ ℓ (G.size + ι.arity i)) := by
    rw [← he, ← Level.mk_inst]
    exact .sort (hu.inst hls hls')
  have ⟨e, heD, heT⟩ := hcheck.at hS' (had.openBVars rfl) hlD ⟨_, .sortDF⟩
  exact ⟨e, had.unopenBVars rfl heD, heT⟩

def PredicatesSpec (F : FEnv) (ℓ : Nat) (G : FCtx) {ι : IndSig} (I : FBlock ι)
    (r : FEliminator) : Prop :=
  ∀ i : Fin ι.nnestables, ∃ (ht : i.val < r.args.inputs.size) (hv : i.val < r.predLevels.size)
    (hp : i.val < r.predicates.size) (hb : i.val < r.sections.size),
    (r.args.inputs[i.val].1 = ι.arity i ∧ r.predicates[i.val].1 = ι.arity i + 1 ∧
      r.sections[i.val].1 = ι.arity i + 1) ∧
    let Δ := (I.inputCtx G r.args.levels r.args.params i).push (r.args.inputs[i.val].2.openBVars G.size (ι.arity i))
    let pred := r.predicates[i.val].2.openBVars G.size (ι.arity i + 1)
    CheckSpec F ℓ Δ pred (.sort r.predLevels[i.val]) ∧
      CheckSpec F ℓ Δ (r.sections[i.val].2.openBVars G.size (ι.arity i + 1)) pred

theorem PredicatesSpec.at {fr : FEliminator} {r : Eliminator ζ ℓ G.size ι}
    {ms : Fin fr.motives.size → Expr ζ ℓ G.size} {cs : Fin fr.minors.size → Expr ζ ℓ G.size}
    {a : IndArgs ζ ℓ G.size ι} (hr : FEliminator.Denotes E fr r ms cs) :
    PredicatesSpec F ℓ G I fr →
    Sem F G E Γ →
    FInductive.Denotes E I (E.get a.head).block →
    FIndArgs.Denotes E fr.args a →
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    ∃ ps hs : (i : Fin ι.nnestables) → Expr ζ ℓ (G.size + ι.arity i + 1),
      (∀ i, FExpr.Denotes E (ι.arity i + 1) fr.predicates[i.cast hr.predicatesSize.symm].2 (ps i)) ∧
      (∀ i, FExpr.Denotes E (ι.arity i + 1) fr.sections[i.cast hr.sectionsSize.symm].2 (hs i)) ∧
      (∀ i, E[(Γ ++ (E.get a.head).block.inputTele a.levels a.params i).snoc (a.inputs i)] ⊢
        ps i : .sort (r.predLevels i)) ∧
      ∀ i, E[(Γ ++ (E.get a.head).block.inputTele a.levels a.params i).snoc (a.inputs i)] ⊢
        hs i : ps i := by
  intro h hS hI ha hp haT
  have ⟨ls, hls, he⟩ := ha.levels
  have ⟨vs, hvs, hv⟩ := hr.predLevels
  suffices ∀ i : Fin ι.nnestables, ∃ p b : Expr ζ ℓ (G.size + ι.arity i + 1),
      FExpr.Denotes E (ι.arity i + 1) fr.predicates[i.cast hr.predicatesSize.symm].2 p ∧
      FExpr.Denotes E (ι.arity i + 1) fr.sections[i.cast hr.sectionsSize.symm].2 b ∧
      E[(Γ ++ (E.get a.head).block.inputTele a.levels a.params i).snoc (a.inputs i)] ⊢
        p : .sort (r.predLevels i) ∧
      E[(Γ ++ (E.get a.head).block.inputTele a.levels a.params i).snoc (a.inputs i)] ⊢ b : p by
    choose ps hs hpD hsD hpT hsT using this
    exact ⟨ps, hs, hpD, hsD, hpT, hsT⟩
  intro i
  have ⟨_, _, _, _, _, hcheckP, hcheckh⟩ := h i
  rw [← he] at hp
  have hS' := hS.append ((hI.inputs i).instTele ha.levelsSize hls ha.params)
    ((hS.wf.entryWF a.head).block.inputTele i hp)
  rw [he] at hS'
  have hS'' := hS'.snoc ((ha.inputs i).openBVars rfl) (haT i)
  have ⟨p, hpD, hpT⟩ := hcheckP.at hS'' ((hr.predicates i).openBVars rfl) (.sort (hvs i)) ⟨_, .sortDF⟩
  have ⟨b, hbD, hbT⟩ := hcheckh.at hS'' ((hr.sections i).openBVars rfl) hpD ⟨_, hpT⟩
  exact ⟨p, b, (hr.predicates i).unopenBVars rfl hpD, (hr.sections i).unopenBVars rfl hbD, hv ▸ hpT, hbT⟩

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
    (i : Fin ι.nnestables) : CheckM F ℓ {G' : FCtx // G' = I.inputCtx G a.levels a.params i} :=
  appendCtx F ℓ G (FCtx.instTele I.inputs[i.cast I.inputsSize.symm] a.levels a.params G.size)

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
      .quotMk .. | .natLit .. | .strLit .. then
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
    let some (.inductive _ I) := F[pos]? | throw (.reject .shape)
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

partial def inferProj (G : FCtx) (pos s idx : Nat) (e te : FExpr) (checkStruct : Bool) :
    CheckM F ℓ {ft : FExpr // ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ ⦃n : Nat⦄ ⦃Γ : Ctx ζ ℓ 0 n⦄
      ⦃e₀ a t : Expr ζ ℓ n⦄, Sem F G E Γ →
      FExpr.Denotes E 0 (.proj pos s idx e) e₀ →
      FExpr.Denotes E 0 e a → FExpr.Denotes E 0 te t → E[Γ] ⊢ a : t →
      ∃ b u, FExpr.Denotes E 0 (.proj pos s idx e) b ∧
        FExpr.Denotes E 0 ft u ∧ E[Γ] ⊢ b : u} := do
  let ⟨.ind pos₂ s₂ ls ps as is, ht⟩ ← whnf G te | throw (.reject .shape)
  match hfe : F[pos]? with
  | some (.inductive ι I) =>
    let ⟨hsame⟩ ← guardProofOr (pos₂ = pos ∧ s₂ = s) (.reject .shape)
    if checkStruct && !I.isStructure F s 0 then throw (.reject .shape)
    let ⟨hsc⟩ ← guardProofOr (s < I.ctors.size) (.reject .shape)
    let ⟨hcc⟩ ← guardProofOr (0 < (I.ctors[s]'hsc).size) (.reject .shape)
    let ⟨ft, hidx⟩ ← requireSome (.reject .shape)
      (((I.ctors[s]'hsc)[0]'hcc).projType F ⟨pos, ls, ps, as⟩ G.size s idx e)
    pure ⟨ft,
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
    pure ⟨ft, fun {ζ E n _ _} hS hden => by
      have ⟨_, hed⟩ : ∃ x : Expr ζ ℓ n, FExpr.Denotes E 0 e x := by
        cases hden with
        | proj _ _ _ _ hd | projRecursive _ _ _ _ hd => exact ⟨_, hd⟩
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
  | .ind pos s ls ps as is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      let ⟨hpsT⟩ ← checkParams G ι I ls ps
      let ha ← checkInputs G I ⟨pos, ls, ps, as⟩
      let ⟨hisT⟩ ← checkIdx G ι I ⟨s, hs⟩ ls ps is his
      pure ⟨.sort I.level{ls}, by
        intro ζ E n Γ e hS hd
        have hn := hS.size
        subst n
        have .ind (s' := s') (ls' := ls') hls hps has his' hη hs' hls' hpd hscope had hid := hd
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        obtain rfl : s' = (⟨s, hs⟩ : Fin ι.nsorts) := Fin.ext hs'
        have hB := (hS.wf.entryWF η₀).block
        have ⟨_, hl, hleq⟩ := hI.levelInst hls hls'
        have ⟨eps, hargs, hepsT⟩ := hpsT hls hS hI hB hls' ⟨hps, hpd⟩
        have ⟨eis, heisD, heisT⟩ := hisT hls hS hI (hB.indices _) hls' hargs hepsT ⟨his', hid⟩
        let vs : Fin ι.nlevels → Level ℓ := fun i => ⟦ls' i⟧
        have ⟨eas, heasD, heasT⟩ := ha.down.at hls has hS hI hB hls' hargs hepsT had
        let a : IndArgs ζ ℓ G.size ι := ⟨η₀, vs, eps, eas⟩
        exact ⟨a.ind ⟨s, hs⟩ eis, _, .ind hls hps has his' hη rfl hls' hargs.denotes hscope
          (fun i => by simpa using heasD i) heisD.denotes,
          .sort hl, by
            rw [hleq]
            typing⟩⟩
    | _ => throw (.reject .shape)
  | .ctor pos s c ls ps as fds recFds =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .shape)
      let ctor := I.ctor ⟨s, hs⟩ ⟨c, hc⟩
      have ⟨hordSize, hrec, _⟩ := I.arity ⟨s, hs⟩ ⟨c, hc⟩
      let ⟨hfds⟩ ← guardProofOr (fds.size = ctor.ordinary.size) (.reject .arity)
      let ⟨hrecFds⟩ ← guardProofOr (recFds.size = ctor.recursive.size) (.reject .arity)
      let ⟨hpsT⟩ ← checkParams G ι I ls ps
      let a : FIndArgs := ⟨pos, ls, ps, as⟩
      let ha ← checkInputs G I a
      let hfdsT ← Fin.sequenceM fun f : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nfields =>
        checkAgainst G fds[f.cast (hfds.trans hordSize).symm]
          (ctor.ordinaryFieldExpr ls ps fds (f.cast hordSize.symm))
      let hrecFdsT ← Fin.sequenceM fun j : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields => do
        let ty := ctor.recursiveFieldExpr fds G.size F a (j.cast hrec.symm)
        let ⟨t, ht⟩ ← requireSome (.reject .shape) ty
        let h ← checkAgainst G recFds[j.cast (hrecFds.trans hrec).symm] t
        pure ⟨show ∃ t, ty = some t ∧ CheckSpec F ℓ G recFds[j.cast (hrecFds.trans hrec).symm] t
          from ⟨t, ht, h.down⟩⟩
      pure ⟨a.ind s (ctor.instTargetIndices ls ps fds), by
        intro ζ E n Γ e hS hd
        have hn := hS.size
        subst n
        have .ctor (s' := s') (c' := c') (ls' := ls') hls hps has hfs hrs
          hη hs' hc' hl hpd hscope had hfd hrd := hd
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        obtain rfl : s' = (⟨s, hs⟩ : Fin ι.nsorts) := Fin.ext hs'
        obtain rfl : c' = (⟨c, hc⟩ : Fin (ι.nctors ⟨s, hs⟩)) := Fin.ext hc'
        have hB := (hS.wf.entryWF η₀).block
        have hC : FCtor.Denotes E ctor ((E.get η₀).block.ctors ⟨s, hs⟩ ⟨c, hc⟩) :=
          hI.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have hW := hB.ctors ⟨s, hs⟩ ⟨c, hc⟩
        have ⟨eps, hargs, hepsT⟩ := hpsT hls hS hI hB hl ⟨hps, hpd⟩
        have ⟨eas, heasD, heasT⟩ := ha.down.at hls has hS hI hB hl hargs hepsT had
        let vs : Fin ι.nlevels → Level ℓ := fun i => ⟦ls' i⟧
        let b : IndArgs ζ ℓ G.size ι := ⟨η₀, vs, eps, eas⟩
        have haD : FIndArgs.Denotes E a b := ⟨hη₀, hls, ⟨ls', hl, rfl⟩, hargs, has, hscope, heasD⟩
        have ⟨efs, hfsD, hefsT⟩ := CheckSpec.fixArgs hS
          (((E.get η₀).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).ordinaryFieldExpr vs eps) ⟨hfs, hfd⟩
          (fun _ hxs => hC.ordinaryFieldExpr hls hl hargs hxs)
          (fun xs f hxs => ⟨_, hW.fieldType (ls := vs) f (previous := fun g => xs (g.castLE f.isLt.le))
            hepsT (fun g => hxs (g.castLE f.isLt.le) g.isLt)⟩)
          hfdsT.down
        have hrecT (j : Fin (ι.ctors ⟨s, hs⟩ ⟨c, hc⟩).nrecFields) :
            ∃ x : Expr ζ ℓ G.size,
              FExpr.Denotes E 0 (recFds[j.val]'(hrs.symm ▸ j.isLt)) x ∧
              E[Γ] ⊢ x : ((E.get η₀).block.ctors ⟨s, hs⟩ ⟨c, hc⟩).recursiveFieldExpr b efs j := by
          have ⟨t₁, ht₁, ht⟩ := hrecFdsT.down j
          have ⟨t₂, ht₂, htd⟩ := hC.recursiveFieldExpr hS.env haD hfsD j
          obtain rfl : t₂ = t₁ := Option.some.inj (ht₂.symm.trans ht₁)
          exact ht.at hS (hrd j) htd (hW.recursiveFieldExpr (a := b) hS.wf hS.ctxWF j hepsT heasT hefsT)
        choose ers hersD hersT using hrecT
        have hi := hC.instTargetIndices hls hl hargs hfsD
        have hiT i := hW.targetIndex i (Ctor.forall_ordinarySubst le_rfl hepsT hefsT)
        exact ⟨_, _, haD.ctor ⟨s, hs⟩ ⟨c, hc⟩ hfsD ⟨hrs, hersD⟩, haD.ind ⟨s, hs⟩ hi, by typing⟩⟩
    | _ => throw (.reject .shape)
  | .recr pos s ls ps as vs preds secs l ms mins qs is maj =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let a : FIndArgs := ⟨pos, ls, ps, as⟩
      let r : FEliminator := ⟨a, vs, preds, secs, l, ms, mins, qs⟩
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨his⟩ ← guardProofOr (is.size = ι.nindices ⟨s, hs⟩) (.reject .arity)
      let ⟨hpsT⟩ ← checkParams G ι I ls ps
      let ha ← checkInputs G I a
      let hP ← checkPredicates G I r
      let hm ← Fin.mapM fun i : Fin ms.size => infer G ms[i]
      let hc ← Fin.mapM fun i : Fin mins.size => infer G mins[i]
      let hr ← checkEliminator G I r
      let ⟨hisT⟩ ← checkIdx G ι I ⟨s, hs⟩ ls ps is his
      let ⟨hmaj⟩ ← checkAgainst G maj (a.ind s is)
      let ⟨m, hms⟩ ← requireSome (.reject .arity) ms[qs.motiveStart + s]?
      pure ⟨FExpr.motiveResult m is maj, by
        intro ζ E n Γ e hS hd
        have hn := hS.size
        subst n
        have ⟨κ, R, _, _, t, _, _, ht, _, hR, hi, hx⟩ :=
          FExpr.Denotes.recr_inv (fr := r) hd
        have ⟨η, hη, hI⟩ := hS.env.inductive hfe
        have hκ : κ = ι := Sig.inductive.inj (congrArg Sigma.fst (Option.some.inj (hR.args.head.symm.trans hη)))
        subst κ
        have ht' : t = (⟨s, hs⟩ : Fin ι.nsorts) := Fin.ext ht
        subst t
        have hB := (hS.wf.entryWF η).block
        have ⟨ls', hl, _⟩ := hR.args.levels
        have ⟨eps, hps, hpsT'⟩ := hpsT hR.args.levelsSize hS hI hB hl hR.args.params
        have ⟨eas, hasD, hasT⟩ := ha.down.at hR.args.levelsSize hR.args.inputsSize
          hS hI hB hl hps hpsT' (fun i => by simpa using hR.args.inputs i)
        let b : IndArgs ζ ℓ G.size ι := ⟨η, (⟦ls' ·⟧), eps, eas⟩
        have hb : FIndArgs.Denotes E a b :=
          ⟨hη, hR.args.levelsSize, ⟨ls', hl, rfl⟩, hps, hR.args.inputsSize, hR.args.arity, hasD⟩
        have ⟨ep, eh, hpd, hsd, hpt, hst⟩ :=
          hP.down.at hR hS hI hb hpsT' hasT
        have hmot (i : Fin ms.size) :
            ∃ x : Expr ζ ℓ G.size, FExpr.Denotes E 0 ms[i] x ∧ ∃ t, E[Γ] ⊢ x : t := by
          have ⟨x, t, hx, _, ht⟩ := (hm i).property hS (hR.motives i)
          exact ⟨x, hx, t, ht⟩
        have hmin (i : Fin mins.size) :
            ∃ x : Expr ζ ℓ G.size, FExpr.Denotes E 0 mins[i] x ∧ ∃ t, E[Γ] ⊢ x : t := by
          have ⟨x, t, hx, _, ht⟩ := (hc i).property hS (hR.minors i)
          exact ⟨x, hx, t, ht⟩
        choose xs hxs hxt using hmot
        choose ys hys hyt using hmin
        have ⟨mot, min, choices, hq⟩ :=
          hR.choices.wf R.level (Array.ofFn xs) (Array.ofFn ys) (by simp [r]) (by simp [r])
        let R' : Eliminator ζ ℓ G.size ι :=
          ⟨b, R.predLevels, ep, eh, R.level, mot, min, choices⟩
        have hR' : FEliminator.Denotes E r R' xs ys :=
          ⟨hb, hR.level, hR.predLevelsSize, hR.predLevels, hR.predicatesSize, hR.predicateArity, hpd,
            hR.sectionsSize, hR.sectionArity, hsd, hxs, hys, hq⟩
        have ⟨hrec, hmotT, hminT, hqT⟩ := hr.down.sound hS hI hR' hxt hyt
          ⟨hpsT', fun i => ⟨hasT i, rfl, hpt i⟩⟩
        have ⟨eis, hisD, hisT'⟩ := hisT hR.args.levelsSize hS hI (hB.indices ⟨s, hs⟩) hl hps hpsT' hi
        have ⟨x, hxD, hxT⟩ := hmaj.at hS hx (hb.ind ⟨s, hs⟩ hisD) (by typing)
        have ⟨m', hm', hmD⟩ := hR'.motive ⟨s, hs⟩
        obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hms)
        exact ⟨_, _, hR'.apply ⟨s, hs⟩ hisD hxD, FExpr.Denotes.motiveResult hmD hisD hxD, by typing⟩⟩
    | _ => throw (.reject .shape)
  | .quot pos l α r => do
    let ⟨hα⟩ ← checkAgainst G α (.sort l)
    let ⟨hr⟩ ← checkAgainst G r (FExpr.relType α)
    pure ⟨.sort (.max (.succ .zero) l), fun {_ _ _ _ _} hS (.quot hη hl hαd hrd) =>
      have ⟨_, hα'D, hα'T⟩ := hα.at hS hαd (.sort hl) ⟨_, .sortDF⟩
      have ⟨_, hr'D, hr'T⟩ := hr.at hS hrd hα'D.relType ⟨_, Quot.relType_congr hα'T⟩
      ⟨_, _, .quot hη hl hα'D hr'D, .sort (.max (.succ .zero) hl), .quotDF hα'T hr'T⟩⟩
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
    | _ => throw (.reject .shape)
  | .ctor pos s c ls ps as fds recFds =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hs⟩ ← guardProofOr (s < ι.nsorts) (.reject .shape)
      let ⟨hc⟩ ← guardProofOr (c < ι.nctors ⟨s, hs⟩) (.reject .shape)
      let ctor := I.ctor ⟨s, hs⟩ ⟨c, hc⟩
      pure ⟨.ind pos s ls ps as (ctor.instTargetIndices ls ps fds), by
        intro ζ E n Γ e t hS hd he
        cases hd with
        | @ctor _ _ _ _ _ ι' η s' c' _ ls' _ _ _ _ as' ps' fs' rs'
            hls hps has hfs _ hη hs' hc' hl hp ha hu hf _ =>
          have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
          cases hη₀.symm.trans hη
          obtain rfl : s' = ⟨s, hs⟩ := Fin.ext hs'
          obtain rfl : c' = ⟨c, hc⟩ := Fin.ext hc'
          let a : IndArgs ζ ℓ n ι := ⟨η₀, (⟦ls' ·⟧), ps', as'⟩
          have hargs := (hI.ctors ⟨s, hs⟩ ⟨c, hc⟩).instTargetIndices hls hl ⟨hps, hp⟩ ⟨hfs, hf⟩
          exact ⟨_, .ind hls hps has hargs.size hη₀ rfl hl hp ha hu hargs.denotes,
            (Defeq.ctor_result (a₂ := a) (s := ⟨s, hs⟩) (c := ⟨c, hc⟩) he).conv he⟩⟩
    | _ => throw (.reject .shape)
  | .recr pos s ls ps as vs preds secs l ms mins qs is maj => do
    let ⟨m, hm⟩ ← requireSome (.reject .shape) ms[qs.motiveStart + s]?
    pure ⟨FExpr.motiveResult m is maj, by
      intro ζ E n Γ e t hS hd he
      cases hd with
      | @recr _ _ _ _ ι η s' _ ls' _ l' _ _ _ _ _ ps' _ as' _ vs' _ _ preds' secs'
          ms' _ _ ms₀ mins₀ qs' is' maj' _ _ _ _ _ _ his _ hs _ _ _ _ _ _ _ _ _ _ hms _ hq hi hmaj =>
        have .intro hmot _ _ _ := hq
        have ⟨hb, hb'⟩ := Array.getElem_of_getElem? hm
        have hslot : ms' ⟨qs.motiveStart + s, hb⟩ = ms₀ s' := by
          simpa [hs, Array.getElem?_ofFn, hb] using hmot s'
        have hmd : FExpr.Denotes E 0 (ms[qs.motiveStart + s]'hb) (ms' ⟨qs.motiveStart + s, hb⟩) :=
          hms ⟨qs.motiveStart + s, hb⟩
        rw [hb', hslot] at hmd
        let r : Eliminator ζ ℓ n ι :=
          ⟨⟨η, (⟦ls' ·⟧), ps', as'⟩, (⟦vs' ·⟧), preds', secs', ⟦l'⟧, ms₀, mins₀, qs'⟩
        exact ⟨_, .motiveResult hmd ⟨his, hi⟩ hmaj,
          (Defeq.recr_result (F₂ := r) (s := s') (is₂ := is') (maj₂ := maj') he).conv he⟩⟩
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
    let ⟨ft, hp⟩ ← inferProj G pos s idx e te false
    pure ⟨ft, by
      intro ζ E n Γ e₀ t hS hd he
      have ⟨a, u, hed, ha⟩ : ∃ a u : Expr ζ ℓ n, FExpr.Denotes E 0 e a ∧ E[Γ] ⊢ a : u := by
        cases hd with
        | proj hstruct _ _ _ hed =>
          rw [hstruct.projTerm_eq_recr] at he
          have ⟨_, _, _, _, _, _, _, _, _, hmaj⟩ := Defeq.recr_typed hS.wf hS.ctxWF he
          exact ⟨_, _, hed, hmaj⟩
        | projRecursive hstruct _ _ _ hed =>
          simp only [Inductive.IsStructure.projRecursive] at he
          have ⟨_, _, _, _, _, _, _, _, _, hmaj⟩ := Defeq.recr_typed hS.wf hS.ctxWF he
          exact ⟨_, _, hed, hmaj⟩
      have ⟨_, htd, ht⟩ := hte hS hed ha
      have ⟨_, _, hd', htd', ht'⟩ := hp hS hd hed htd ht
      exact ⟨_, htd', (FExpr.Denotes.defeq hS.wf hS.ctxWF hd' hd ht' he).right⟩⟩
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
      ArgsDenote E ps σ →
      ∃ e, ArgsDenote E ps e ∧ ∀ p, E[Γ] ⊢ e p : I.paramType (⟦ls ·⟧) e p)) := do
  let ⟨hps⟩ ← guardProofOr (ps.size = ι.nparams) (.reject .arity)
  let h ← Fin.sequenceM fun p : Fin ι.nparams =>
    checkAgainst G ps[p.cast hps.symm] (fI.paramType us ps (p.cast fI.paramsSize.symm))
  pure ⟨fun {_ _ _ _ I ls _} hus hS hI hB hus' hσ =>
    CheckSpec.fixArgs hS (I.paramType (⟦ls ·⟧)) hσ
      (fun _ he => hI.paramType hus hus' he)
      (fun _ p h => Inductive.paramType_isType hB p h) h.down⟩

partial def checkIdx (G : FCtx) (ι : IndSig) (fI : FBlock ι) (s : Fin ι.nsorts)
    (us : Array FLevel) (ps is : FCtx) (his : is.size = ι.nindices s) :
    CheckM F ℓ (PLift (IdxSpec F ℓ G ι fI s us ps is)) := do
  let h ← Fin.sequenceM fun i : Fin (ι.nindices s) =>
    checkAgainst G is[i.cast his.symm]
      (fI.indexType us ps (s.cast fI.indicesSize.symm) is (i.cast (fI.indexSize s).symm))
  pure ⟨fun {_ _ _ _ I ls' σ _} hus hS hI hidx hus' hps hσ his₀ =>
    CheckSpec.fixArgs hS (I.indexType (⟦ls' ·⟧) s σ) his₀
      (fun _ he => hI.indexType hus hus' hps s he)
      (fun _ i he => Inductive.indexType_isType hidx i hS.ctxWF hσ he)
      h.down⟩

partial def checkInputs (G : FCtx) {ι : IndSig} (I : FBlock ι) (a : FIndArgs) :
    CheckM F ℓ (PLift (InputsSpec F ℓ G I a)) :=
  Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨hi, hk⟩ ← requireScope (.reject .arity) a.inputs i (ι.arity i)
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G a i
    let ht ← checkAgainst Δ (a.inputs[i.val].2.openBVars G.size (ι.arity i))
      (.sort (I.inputLevels[i.cast I.inputLevelsSize.symm]){a.levels})
    pure ⟨⟨hi, hk, hΔ ▸ ht.down⟩⟩

partial def checkPredicates (G : FCtx) {ι : IndSig} (I : FBlock ι) (r : FEliminator) :
    CheckM F ℓ (PLift (PredicatesSpec F ℓ G I r)) :=
  Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨ht, hk⟩ ← requireScope (.reject .arity) r.args.inputs i (ι.arity i)
    let ⟨hv⟩ ← guardProofOr (i.val < r.predLevels.size) (.reject .arity)
    let ⟨hp, hj⟩ ← requireScope (.reject .arity) r.predicates i (ι.arity i + 1)
    let ⟨hb, hd⟩ ← requireScope (.reject .arity) r.sections i (ι.arity i + 1)
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G r.args i
    let input := r.args.inputs[i.val].2.openBVars G.size (ι.arity i)
    let ⟨Ξ, hΞ⟩ ← pushCtx F ℓ Δ input
    let pred := r.predicates[i.val].2.openBVars G.size (ι.arity i + 1)
    let hP ← checkAgainst Ξ pred (.sort r.predLevels[i.val])
    let hh ← checkAgainst Ξ (r.sections[i.val].2.openBVars G.size (ι.arity i + 1)) pred
    pure ⟨⟨ht, hv, hp, hb, ⟨hk, hj, hd⟩, hΔ ▸ hΞ ▸ hP.down, hΔ ▸ hΞ ▸ hh.down⟩⟩

partial def checkEliminator (G : FCtx) {ι : IndSig} (I : FBlock ι) (r : FEliminator) :
    CheckM F ℓ (PLift (FEliminator.Checked F ℓ G I r)) := do
  let ⟨hr⟩ ← I.checkRecAllowed F ℓ r.level
  let ⟨hs⟩ ← guardProofOr (r.choices.fields.size = Fin.sum ι.nctors) (.reject .arity)
  let hf ← Fin.sequenceM fun s : Fin ι.nsorts => Fin.sequenceM fun c : Fin (ι.nctors s) =>
    guardProofOr (r.choices.fields[(minorIndex ι s c).cast hs.symm].size =
      (ι.ctors s c).nrecFields) (Failure.reject .arity)
  have hf := hf.down
  let hm ← Fin.sequenceM fun s : Fin ι.nsorts => do
    let ⟨m, h⟩ ← requireSome (.reject .arity) r.motives[r.choices.motiveStart + s.val]?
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
    let ⟨b, hb⟩ ← requireSome (.reject .arity) r.minors[j]?
    let ⟨t, ht⟩ ← requireSome (.reject .shape) (I.caseFnType F r G.size s c)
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
      let ⟨ha⟩ ← guardProofOr (as.size = κ.nnestables) (.reject .arity)
      let ⟨he⟩ ← guardProofOr (es.size = κ.nnestables) (.reject .arity)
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
        | none => throw (.reject .shape)
      let r' := FEliminator.ofLiftings G.size p us params (Array.ofFn fun i => (κ.arity i, (xs i).val))
        r.level r.motives r.minors ⟨m, c, qs⟩
      let h ← checkEliminator G J r'
      pure ⟨.nested ha he hJ hs.down (fun i => (xs i).property) h.down⟩
    | _ => throw (.reject .shape)
  | _, _ => throw (.reject .shape)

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
    throw (.reject .notDefEq)
  | .strLit P₁ str₁, .strLit P₂ str₂ => do
    if h : P₁ = P₂ ∧ str₁ = str₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    throw (.reject .notDefEq)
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
        match ← tryCatch (some <$> isDefEq G (.ind pos₂ s₂ ls ps as is) ctorTy) fun _ => pure none with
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
            have .ind (s' := s') (ls' := ls') (ps' := ps') (as' := as')
              hls hps has his hη hs' hls' hpd hscope had hid := hdI
            have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
            cases hη.symm.trans hη₀
            obtain rfl : s' = (⟨s, hK.sort⟩ : Fin ι.nsorts) := Fin.ext hs'
            let a : IndArgs ζ ℓ n ι := ⟨η₀, (⟦ls' ·⟧), ps', as'⟩
            let c : Fin (ι.nctors ⟨s, hK.sort⟩) := ⟨0, by rw [hK.ctor]; exact Nat.zero_lt_one⟩
            have hcd := hI.ctors ⟨s, hK.sort⟩ c
            have hfE : IsEmpty (Fin (ι.ctors ⟨s, hK.sort⟩ c).nfields) :=
              ⟨fun f => (hK.fields ▸ f : Fin 0).elim0⟩
            have hxE : IsEmpty (Fin (ι.ctors ⟨s, hK.sort⟩ c).nrecFields) :=
              ⟨fun j => (hK.recFields ▸ j : Fin 0).elim0⟩
            let fs : Subst ζ ℓ (ι.ctors ⟨s, hK.sort⟩ c).nfields n := hfE.elim
            let xs : Subst ζ ℓ (ι.ctors ⟨s, hK.sort⟩ c).nrecFields n := hxE.elim
            have hm := (TypeEq.ofDefEq hTc).conv hty
            have ⟨_, hind⟩ := hm.regular
            have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF hind
            have hctorD : FExpr.Denotes E 0 (.ctor pos s 0 ls ps as #[] #[])
                (a.ctor ⟨s, hK.sort⟩ c fs xs) :=
              .ctor hls hps has (by simp [hK.fields, c]) (by simp [hK.recFields, c]) hη rfl rfl
                hls' hpd hscope had hfE.elim hxE.elim
            have hargs : ArgsDenote E ps ps' := ⟨hps, hpd⟩
            have hfargs : ArgsDenote E #[] fs := ⟨by simp [hK.fields, c], hfE.elim⟩
            have hi := hcd.instTargetIndices hls hls' hargs hfargs
            have hctorTyD : FExpr.Denotes E 0 ctorTy
                (a.ind ⟨s, hK.sort⟩ (((E.get η₀).block.ctors ⟨s, hK.sort⟩ c).targetIndex
                  a.levels a.params fs)) :=
              .ind hls hps has hi.size hη rfl hls' hpd hscope had hi.denotes
            have hctorT := Defeq.ctor_congr (a₁ := a) (a₂ := a) (c := c)
              (fds₁ := fs) (fds₂ := fs) (recFds₁ := xs) (recFds₂ := xs)
              hS.wf (.id hS.ctxWF) rfl rfl hp ha hfE.elim hxE.elim
            have ⟨_, hctorTy⟩ := hctorT.regular
            have hcc := hc hS (.ind hls hps has his hη rfl hls' hpd hscope had hid) hctorTyD hind hctorTy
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
  | .strLit P str => do
    let ⟨maj₂, h⟩ ← whnf G (FExpr.strLitExpand P str)
    pure ⟨maj₂, RedSpec.trans RedSpec.strLit h⟩
  | maj => etaMajor G pos s maj

partial def etaMajor (G : FCtx) (pos s : Nat) (maj : FExpr) :
    CheckM F ℓ {maj' : FExpr // RedSpec F ℓ G maj maj'} := do
  match F[pos]? with
  | some (.inductive _ I) =>
    if maj matches .ctor .. || !I.isStructure F s 0 then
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
  | .ind pos s ls ps as is =>
    match hfe : F[pos]? with
    | some (.inductive ι I) => do
      let ⟨hstruct⟩ ← guardProofOr (I.isStructure F s 0 = true) (Failure.reject .notDefEq)
      let ⟨hsc⟩ ← guardProofOr (s < I.ctors.size) (Failure.reject .notDefEq)
      let ⟨hcc⟩ ← guardProofOr (0 < (I.ctors[s]'hsc).size) (Failure.reject .notDefEq)
      let ctor := (I.ctors[s]'hsc)[0]'hcc
      let ⟨hsI⟩ ← guardProofOr (s < I.indices.size) (Failure.reject .notDefEq)
      let ⟨hps⟩ ← guardProofOr (ps.size = I.params.size) (Failure.reject .notDefEq)
      pure ⟨ctor.rebuildTerm ⟨pos, ls, ps, as⟩ s fe₁, by
        intro ζ E n Γ e t hS hd he
        have ⟨_, hdt, hty⟩ := ht hS hd he
        have ⟨_, htu⟩ := hty.regular
        have hred' : RedSpec F ℓ G ft (.ind pos s ls ps as is) := hq ▸ hred
        have ⟨_, hdI, hTc⟩ := hred' hS hdt htu
        have .ind (s' := s') (ls' := ls') (ps' := ps') (as' := as')
          hls hps' has _ hη hs' hls' hpd hscope had _ := hdI
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        subst s
        have hc0 : 0 < ι.nctors s' := hI.ctorsRow s' ▸ hcc
        let c : Fin (ι.nctors s') := ⟨0, hc0⟩
        let a : IndArgs ζ ℓ n ι := ⟨η₀, (⟦ls' ·⟧), ps', as'⟩
        have hstruct' := hI.isStructure hS.env s' c hstruct
        have hcd : FCtor.Denotes E ctor ((E.get η₀).block.ctors s' c) := hI.ctors s' c
        have hm := (TypeEq.ofDefEq hTc).conv hty
        have ⟨_, hind⟩ := hm.regular
        have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF hind
        have heta := hstruct'.rebuildTerm_eta hS.wf (.id hS.ctxWF) hp ha hm
        have hden : FExpr.Denotes E 0 (ctor.rebuildTerm ⟨pos, ls, ps, as⟩ s'.val fe₁)
            (hstruct'.rebuildTerm a e) := by
          unfold FCtor.rebuildTerm FExpr.projFields Inductive.IsStructure.rebuildTerm IndArgs.ctor
          exact .ctor hls hps' has (by simpa using hcd.ordinarySize) (by simpa using hcd.recursiveSize)
            hη rfl rfl hls' hpd hscope had
            (fun f => by
              simp
              exact .proj hstruct' hη rfl rfl hd)
            (fun j => by
              simp [hcd.ordinarySize]
              exact .projRecursive hstruct' hη rfl rfl hd)
        exact ⟨_, hden, Defeq.retype hS.wf hS.ctxWF heta he⟩⟩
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
      let ⟨hstruct⟩ ← guardProofOr (I.isStructure F s 0 = true) (Failure.reject .notDefEq)
      let ⟨hsc⟩ ← guardProofOr (s < I.ctors.size) (Failure.reject .notDefEq)
      let ⟨hcc⟩ ← guardProofOr (0 < (I.ctors[s]'hsc).size) (Failure.reject .notDefEq)
      let ctor := (I.ctors[s]'hsc)[0]'hcc
      let hf ← Fin.sequenceM fun f : Fin (ctor.ordinary.size + ctor.recursive.size) =>
        isUnitLike G (.proj pos s f.val fe)
      pure ⟨fun {ζ E n Γ e₁ e₂ _} hS hd₁ he₁ he₂ => by
        have ⟨_, hdt, hty⟩ := ht hS hd₁ he₁
        have ⟨_, htu⟩ := hty.regular
        have hred' : RedSpec F ℓ G ft (.ind pos s ls ps as is) := hq ▸ hred
        have ⟨_, hdI, hTc⟩ := hred' hS hdt htu
        have .ind (s' := s') (ls' := ls') (ps' := ps') (as' := as')
          _ _ _ _ hη hs' _ _ _ _ _ := hdI
        have ⟨η₀, hη₀, hI⟩ := hS.env.inductive hfe
        cases hη.symm.trans hη₀
        subst s
        have hc0 : 0 < ι.nctors s' := hI.ctorsRow s' ▸ hcc
        let c : Fin (ι.nctors s') := ⟨0, hc0⟩
        let a : IndArgs ζ ℓ n ι := ⟨η₀, (⟦ls' ·⟧), ps', as'⟩
        have hstruct' := hI.isStructure hS.env s' c hstruct
        have hcd : FCtor.Denotes E ctor ((E.get η₀).block.ctors s' c) := hI.ctors s' c
        have hm₁ := (TypeEq.ofDefEq hTc).conv hty
        have hm₂ := (Defeq.uniqTy hS.wf hS.ctxWF he₁ hm₁).conv he₂
        have ⟨_, hind⟩ := hm₁.regular
        have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := a) hS.wf hS.ctxWF hind
        have heq := hstruct'.ext hS.wf (.id hS.ctxWF) hp ha hm₁ hm₂
          (fun f => by
            have hlt : f.val < ctor.ordinary.size := hcd.ordinarySize.symm ▸ f.isLt
            exact hf.down ⟨f.val, by omega⟩ hS (.proj hstruct' hη rfl rfl hd₁))
          (fun j => by
            have hlt : j.val < ctor.recursive.size := hcd.recursiveSize.symm ▸ j.isLt
            exact hf.down ⟨(ι.ctors s' c).nfields + j.val, by have := hcd.ordinarySize; omega⟩ hS
              (.projRecursive hstruct' hη rfl rfl hd₁))
        exact Defeq.retype hS.wf hS.ctxWF heq he₁⟩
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

partial def isDefEqArgs (G : FCtx) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂)) := do
  if let .const pos₁ ls₁ := fe₁.appHead then
    if let .const pos₂ ls₂ := fe₂.appHead then
      unless pos₁ == pos₂ do throw (.reject .notDefEq)
      let _ ← isDefEqLevels ℓ ls₁ ls₂
  isDefEqApp G fe₁ fe₂

partial def isDefEqApp (G : FCtx) :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G fe₁ fe₂))
  | .app f a, .app g b => do
    let ⟨ha⟩ ← isDefEq G a b
    let ⟨hf⟩ ← isDefEqApp G f g
    pure ⟨DefEqSpec.app hf ha⟩
  | .const pos₁ ls₁, .const pos₂ ls₂ => do
    let ⟨rfl⟩ ← guardProofOr (pos₁ = pos₂) (.reject .notDefEq)
    let ⟨hl⟩ ← isDefEqLevels ℓ ls₁ ls₂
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
      return ⟨fun {_ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ =>
        FExpr.Denotes.defeq (fe := x) hS.wf hS.ctxWF hd₁ (heq ▸ hd₂) he₁ he₂⟩
    let ⟨ft, ht⟩ ← inferOnly G x
    if let some ⟨hp⟩ ← isProp G ft then
      return ⟨fun {_ _ _ _ _ _ _} hS hd _ => hp.irrel ht hS hd⟩
    let ⟨hxy⟩ ← isDefEq G x y
    pure ⟨fun {_ _ _ _ _ _ _} hS hd₁ hd₂ he₁ he₂ => hxy hS hd₁ hd₂ he₁ he₂⟩

partial def isDefEqInputs (G : FCtx) {ι : IndSig} (I : FBlock ι) (a : FIndArgs)
    (bs : Array (Nat × FExpr)) :
    CheckM F ℓ (PLift (∀ i : Fin ι.nnestables, ∃ (h₁ : i.val < a.inputs.size) (h₂ : i.val < bs.size),
      a.inputs[i.val].1 = ι.arity i ∧ bs[i.val].1 = ι.arity i ∧
      DefEqSpec F ℓ (I.inputCtx G a.levels a.params i)
        (a.inputs[i.val].2.openBVars G.size (ι.arity i)) (bs[i.val].2.openBVars G.size (ι.arity i)))) :=
  Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨h₁, hk₁⟩ ← requireScope (.reject .notDefEq) a.inputs i (ι.arity i)
    let ⟨h₂, hk₂⟩ ← requireScope (.reject .notDefEq) bs i (ι.arity i)
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G a i
    let h ← isDefEq Δ (a.inputs[i.val].2.openBVars G.size (ι.arity i)) (bs[i.val].2.openBVars G.size (ι.arity i))
    pure ⟨⟨h₁, h₂, hk₁, hk₂, hΔ ▸ h.down⟩⟩

partial def isDefEqOverInputs (G : FCtx) {ι : IndSig} (I : FBlock ι) (a : FIndArgs)
    (xs₁ xs₂ : Array (Nat × FExpr)) :
    CheckM F ℓ (PLift (∀ i : Fin ι.nnestables,
      ∃ (ht : i.val < a.inputs.size) (h₁ : i.val < xs₁.size) (h₂ : i.val < xs₂.size),
      (a.inputs[i.val].1 = ι.arity i ∧ xs₁[i.val].1 = ι.arity i + 1 ∧ xs₂[i.val].1 = ι.arity i + 1) ∧
      DefEqSpec F ℓ ((I.inputCtx G a.levels a.params i).push (a.inputs[i.val].2.openBVars G.size (ι.arity i)))
        (xs₁[i.val].2.openBVars G.size (ι.arity i + 1)) (xs₂[i.val].2.openBVars G.size (ι.arity i + 1)))) :=
  Fin.sequenceM fun i : Fin ι.nnestables => do
    let ⟨ht, hk⟩ ← requireScope (.reject .notDefEq) a.inputs i (ι.arity i)
    let ⟨h₁, hk₁⟩ ← requireScope (.reject .notDefEq) xs₁ i (ι.arity i + 1)
    let ⟨h₂, hk₂⟩ ← requireScope (.reject .notDefEq) xs₂ i (ι.arity i + 1)
    let ⟨Δ, hΔ⟩ ← I.pushInputs F ℓ G a i
    let input := a.inputs[i.val].2.openBVars G.size (ι.arity i)
    let ⟨Ξ, hΞ⟩ ← pushCtx F ℓ Δ input
    let h ← isDefEq Ξ (xs₁[i.val].2.openBVars G.size (ι.arity i + 1))
      (xs₂[i.val].2.openBVars G.size (ι.arity i + 1))
    pure ⟨⟨ht, h₁, h₂, ⟨hk, hk₁, hk₂⟩, hΔ ▸ hΞ ▸ h.down⟩⟩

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
  | .ind pos₁ s₁ ls₁ ps₁ as₁ is₁, .ind pos₂ s₂ ls₂ ps₂ as₂ is₂ => do
    let ⟨hpos⟩ ← guardProofOr (pos₁ = pos₂ ∧ s₁ = s₂) (.reject .notDefEq)
    let ⟨.inductive ι I, hI⟩ ← requireSome (.reject .shape) F[pos₁]? | throw (.reject .shape)
    let ⟨hl⟩ ← isDefEqLevels ℓ ls₁ ls₂
    let ⟨hp⟩ ← guardProofOr (ps₂.size = ps₁.size) (.reject .notDefEq)
    let ⟨hi⟩ ← guardProofOr (is₂.size = is₁.size) (.reject .notDefEq)
    let ⟨ep⟩ ← isDefEqArr G ps₁ ps₂ hp
    let ea ← isDefEqInputs G I ⟨pos₁, ls₁, ps₁, as₁⟩ as₂
    let ⟨ei⟩ ← isDefEqArr G is₁ is₂ hi
    pure ⟨by
      intro ζ E n Γ _ _ _ _ hS hd₁ hd₂ he₁ he₂
      obtain ⟨rfl, rfl⟩ := hpos
      have hn := hS.size
      subst n
      have ⟨_, hη, hD⟩ := hS.env.inductive hI
      have .ind hl₁ hp₁ _ hi₁ hη₁ hs₁ hdl₁ hdp₁ _ hda₁ hdi₁ := hd₁
      have .ind hl₂ _ _ _ hη₂ hs₂ hdl₂ hdp₂ _ hda₂ hdi₂ := hd₂
      cases hη.symm.trans hη₁
      cases hη.symm.trans hη₂
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      rw [← hl hl₁ hl₂ hdl₁ hdl₂] at he₂ ⊢
      simp only [Nat.zero_add] at hda₁ hda₂
      apply EqWhenTyped.ind hS.wf hS.ctxWF ?_ ?_ ?_ he₁ he₂
      · exact fun p _ _ ht₁ ht₂ => ep ⟨p.val, hp₁.symm ▸ p.isLt⟩ hS (hdp₁ p) (hdp₂ p) ht₁ ht₂
      · intro i hw _ _ ht₁ ht₂
        have ⟨_, _, _, _, h⟩ := ea.down i
        have hΔ := hS.ctx.append ((hD.inputs i).instTele hl₁ hdl₁ ⟨hp₁, hdp₁⟩)
        exact h ⟨hS.env, hS.wf, hΔ, hw⟩ ((hda₁ i).openBVars rfl) ((hda₂ i).openBVars rfl) ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ei ⟨i.val, hi₁.symm ▸ i.isLt⟩ hS (hdi₁ i) (hdi₂ i) ht₁ ht₂⟩
  | .ctor pos₁ s₁ c₁ ls₁ ps₁ as₁ fds₁ recFds₁,
      .ctor pos₂ s₂ c₂ ls₂ ps₂ as₂ fds₂ recFds₂ => do
    let ⟨hpos⟩ ← guardProofOr (pos₁ = pos₂ ∧ s₁ = s₂ ∧ c₁ = c₂) (.reject .notDefEq)
    let ⟨.inductive ι I, hI⟩ ← requireSome (.reject .shape) F[pos₁]? | throw (.reject .shape)
    let ⟨hl⟩ ← isDefEqLevels ℓ ls₁ ls₂
    let ⟨hp⟩ ← guardProofOr (ps₂.size = ps₁.size) (.reject .notDefEq)
    let ⟨hf⟩ ← guardProofOr (fds₂.size = fds₁.size) (.reject .notDefEq)
    let ⟨hr⟩ ← guardProofOr (recFds₂.size = recFds₁.size) (.reject .notDefEq)
    let ⟨ep⟩ ← isDefEqArr G ps₁ ps₂ hp
    let ea ← isDefEqInputs G I ⟨pos₁, ls₁, ps₁, as₁⟩ as₂
    let ⟨ef⟩ ← isDefEqFields G fds₁ fds₂ hf
    let ⟨er⟩ ← isDefEqFields G recFds₁ recFds₂ hr
    pure ⟨by
      intro ζ E n Γ _ _ _ _ hS hd₁ hd₂ he₁ he₂
      obtain ⟨rfl, rfl, rfl⟩ := hpos
      have hn := hS.size
      subst n
      have ⟨_, hη, hD⟩ := hS.env.inductive hI
      have .ctor hl₁ hp₁ _ hf₁ hr₁ hη₁ hs₁ hc₁ hdl₁ hdp₁ _ hda₁ hdf₁ hdr₁ := hd₁
      have .ctor hl₂ _ _ _ _ hη₂ hs₂ hc₂ hdl₂ hdp₂ _ hda₂ hdf₂ hdr₂ := hd₂
      cases hη.symm.trans hη₁
      cases hη.symm.trans hη₂
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      obtain rfl := Fin.ext (hc₂.trans hc₁.symm)
      rw [← hl hl₁ hl₂ hdl₁ hdl₂] at he₂ ⊢
      simp only [Nat.zero_add] at hda₁ hda₂
      apply EqWhenTyped.ctor hS.wf hS.ctxWF ?_ ?_ ?_ ?_ he₁ he₂
      · exact fun p _ _ ht₁ ht₂ => ep ⟨p.val, hp₁.symm ▸ p.isLt⟩ hS (hdp₁ p) (hdp₂ p) ht₁ ht₂
      · intro i hw _ _ ht₁ ht₂
        have ⟨_, _, _, _, h⟩ := ea.down i
        have hΔ := hS.ctx.append ((hD.inputs i).instTele hl₁ hdl₁ ⟨hp₁, hdp₁⟩)
        exact h ⟨hS.env, hS.wf, hΔ, hw⟩ ((hda₁ i).openBVars rfl) ((hda₂ i).openBVars rfl) ht₁ ht₂
      · exact fun f _ ht₁ ht₂ => ef ⟨f.val, hf₁.symm ▸ f.isLt⟩ hS (hdf₁ f) (hdf₂ f) ht₁ ht₂
      · exact fun j _ ht₁ ht₂ => er ⟨j.val, hr₁.symm ▸ j.isLt⟩ hS (hdr₁ j) (hdr₂ j) ht₁ ht₂⟩
  | .recr pos₁ s₁ ls₁ ps₁ as₁ vs₁ preds₁ secs₁ l₁ ms₁ mins₁ qs₁ is₁ maj₁,
      .recr pos₂ s₂ ls₂ ps₂ as₂ vs₂ preds₂ secs₂ l₂ ms₂ mins₂ qs₂ is₂ maj₂ => do
    let ⟨hpos⟩ ← guardProofOr (pos₁ = pos₂ ∧ s₁ = s₂ ∧ qs₁ = qs₂) (.reject .notDefEq)
    let ⟨.inductive ι I, hI⟩ ← requireSome (.reject .shape) F[pos₁]? | throw (.reject .shape)
    let a : FIndArgs := ⟨pos₁, ls₁, ps₁, as₁⟩
    let hv ← isDefEqLevels ℓ vs₁ vs₂
    let ⟨hls⟩ ← isDefEqLevels ℓ ls₁ ls₂
    let ⟨hl⟩ ← isDefEqLevel ℓ l₁ l₂
    let ⟨hp⟩ ← guardProofOr (ps₂.size = ps₁.size) (.reject .notDefEq)
    let ⟨hm⟩ ← guardProofOr (ms₂.size = ms₁.size) (.reject .notDefEq)
    let ⟨hc⟩ ← guardProofOr (mins₂.size = mins₁.size) (.reject .notDefEq)
    let ⟨hi⟩ ← guardProofOr (is₂.size = is₁.size) (.reject .notDefEq)
    let ⟨ep⟩ ← isDefEqArr G ps₁ ps₂ hp
    let eA ← isDefEqInputs G I a as₂
    let eP ← isDefEqOverInputs G I a preds₁ preds₂
    let eh ← isDefEqOverInputs G I a secs₁ secs₂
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
      have .recr hl₁ hp₁ _ hv₁ _ _ hi₁ hη₁ hs₁ hdl₁ hdu₁ hdp₁ _ hda₁ hdv₁ _ hdP₁ _ hdh₁
        hdm₁ hdmn₁ hq₁ hdi₁ hdmaj₁ := hd₁
      have .recr hl₂ _ _ hv₂ _ _ _ hη₂ hs₂ hdl₂ hdu₂ hdp₂ _ hda₂ hdv₂ _ hdP₂ _ hdh₂
        hdm₂ hdmn₂ hq₂ hdi₂ hdmaj₂ := hd₂
      cases hη.symm.trans hη₁
      cases hη.symm.trans hη₂
      obtain rfl := Fin.ext (hs₂.trans hs₁.symm)
      rw [← hls hl₁ hl₂ hdl₁ hdl₂, ← hv.down hv₁ hv₂ hdv₁ hdv₂, ← hl hdu₁ hdu₂] at he₂ ⊢
      rw [← hl hdu₁ hdu₂, Array.ofFn_congr hm, Array.ofFn_congr hc] at hq₂
      simp only [Nat.zero_add] at hda₁ hda₂ hdP₁ hdP₂ hdh₁ hdh₂
      have hΔ i := hS.ctx.append ((hD.inputs i).instTele hl₁ hdl₁ ⟨hp₁, hdp₁⟩)
      have hΞ i := (hΔ i).snoc ((hda₁ i).openBVars rfl)
      apply EqWhenTyped.recr hS.wf hS.ctxWF hq₁ hq₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he₁ he₂
      · exact fun p _ _ ht₁ ht₂ => ep ⟨p.val, hp₁.symm ▸ p.isLt⟩ hS (hdp₁ p) (hdp₂ p) ht₁ ht₂
      · intro i hw _ _ ht₁ ht₂
        have ⟨_, _, _, _, h⟩ := eA.down i
        exact h ⟨hS.env, hS.wf, hΔ i, hw⟩ ((hda₁ i).openBVars rfl) ((hda₂ i).openBVars rfl) ht₁ ht₂
      · intro i hw _ _ ht₁ ht₂
        have ⟨_, _, _, _, h⟩ := eP.down i
        exact h ⟨hS.env, hS.wf, hΞ i, hw⟩ ((hdP₁ i).openBVars rfl) ((hdP₂ i).openBVars rfl) ht₁ ht₂
      · intro i hw _ _ ht₁ ht₂
        have ⟨_, _, _, _, h⟩ := eh.down i
        exact h ⟨hS.env, hS.wf, hΞ i, hw⟩ ((hdh₁ i).openBVars rfl) ((hdh₂ i).openBVars rfl) ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => em i hS (hdm₁ i) (hdm₂ (i.cast hm.symm)) ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ec i hS (hdmn₁ i) (hdmn₂ (i.cast hc.symm)) ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ei ⟨i.val, hi₁.symm ▸ i.isLt⟩ hS (hdi₁ i) (hdi₂ i) ht₁ ht₂
      · exact fun _ _ ht₁ ht₂ => ea hS hdmaj₁ hdmaj₂ ht₁ ht₂⟩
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

end Metalean.Checker.Fast
