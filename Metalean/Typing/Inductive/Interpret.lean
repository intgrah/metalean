/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Lifting
public import Metalean.Typing.Inductive.Motive
public import Metalean.Typing.Inductive.RecField

import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem LiftingEq.const {t₁ t₂ : Expr ζ ℓ n} {u : Level ℓ} :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u →
    LiftingEq E Γ u (.const t₁ u) (.const t₂ u) := by
  intro ht
  have hv : E[Γ.snoc t₁] ⊢ .var (Fin.last n) : t₁.wk := by
    rw [← Ctx.get_last]
    exact .var (by simpa using! ht.left.wk t₁)
  exact ⟨⟨ht, rfl, ht.wk t₁⟩, hv⟩

variable {k : Nat} {Θ : Ctx ζ ℓ n (n + k)}

theorem PredicateEq.inputs_wkN :
    (∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)) →
    ∀ i, PredicateEq E ((Γ ++ Θ) ++ (E.get F₁.args.head).block.inputTele F₁.args.levels
      (F₁.args.params.comp (Subst.wkN k)) i) ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}
      (inputLifting (F₁.subst (Subst.wkN k)) i) (inputLifting (F₂.subst (Subst.wkN k)) i) := by
  intro h i
  have hσ := (Subst.renames_wkN (Γ := Γ) Θ).liftN
    ((E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
  simpa using (h i).subst_renames hσ

structure PredicatesWF (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  params : ∀ p, E[Γ] ⊢ F.args.params p :
    (E.get F.args.head).block.paramType F.args.levels F.args.params p
  inputs : ∀ i, PredicateEq E (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i)
    ((E.get F.args.head).block.inputLevels i){F.args.levels} (inputLifting F i) (inputLifting F i)

theorem PredicatesWF.wkN {F : Eliminator ζ ℓ n ι} (h : PredicatesWF E Γ F) :
    PredicatesWF E (Γ ++ Θ) (F.subst (Subst.wkN k)) :=
  ⟨Defeq.params_wkN h.params, PredicateEq.inputs_wkN h.inputs⟩

theorem Defeq.sections_wkN :
    (∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i) →
    let G₁ := F₁.subst (Subst.wkN k)
    let G₂ := F₂.subst (Subst.wkN k)
    ∀ i, E[((Γ ++ Θ) ++ (E.get G₁.args.head).block.inputTele G₁.args.levels G₁.args.params i).snoc
      (G₁.args.inputs i)] ⊢ G₁.sections i ≡ G₂.sections i : G₁.predicates i := by
  intro hh G₁ G₂ i
  have hσ := (Subst.renames_wkN (Γ := Γ) Θ).liftN
    ((E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
  simpa [G₁, G₂, Eliminator.subst, IndArgs.subst] using! (hh i).subst_renames hσ.lift

theorem Defeq.motives_wkN :
    (∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E) →
    ∀ s, E[Γ ++ Θ] ⊢ (F₁.motive s).subst (Subst.wkN k) ≡ (F₂.motive s).subst (Subst.wkN k) :
      (F₁.subst (Subst.wkN k)).motiveType s E := by
  intro hm s
  have h := (hm s).wkN (Δ := Θ)
  rw [Eliminator.motiveType_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst] at h
  exact h

theorem Defeq.minors_wkN :
    (∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c) →
    ∀ s c, E[Γ ++ Θ] ⊢ (F₁.minor s c).subst (Subst.wkN k) ≡ (F₂.minor s c).subst (Subst.wkN k) :
      (F₁.subst (Subst.wkN k)).caseFnType E s c := by
  intro hc s c
  have h := (hc s c).wkN (Δ := Θ)
  rw [Eliminator.caseFnType_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst] at h
  exact h

theorem ChoiceEq.choices_wkN :
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j)) →
    let G₁ := F₁.subst (Subst.wkN k)
    let G₂ := F₂.subst (Subst.wkN k)
    ∀ s c j, ChoiceEq E
      ((Γ ++ Θ) ++ ((E.get G₁.args.head).block.ctors s c).ordinaryFieldTele G₁.args.levels G₁.args.params)
      (G₁.subst (Subst.wkN _)) (G₂.subst (Subst.wkN _))
      (G₁.args.recField E s c j) (G₂.args.recField E s c j)
      (G₁.choices s c j) (G₂.choices s c j) := by
  intro hq G₁ G₂ s c j
  have hσ := (Subst.renames_wkN (Γ := Γ) Θ).liftN
    (((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
  have h := ChoiceEq.subst_renames hσ (hq s c j)
  simp only [Eliminator.wkN_subst, IndArgs.recField_subst, Ctor.ordinaryFieldTele_subst] at h
  exact h

theorem LiftingEq.ofEliminator (F₁ F₂ : Eliminator ζ ℓ n ι)
    {s : Fin ι.nsorts} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
    (hu : F₁.level = F₂.level) :
    F₁.args.head = F₂.args.head →
    F₁.args.levels = F₂.args.levels →
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i ≡ F₂.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}) →
    E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i) →
    PredicateEq E Γ (E.get F₁.args.head).block.level{F₁.args.levels}
      (.ofEliminator F₁ s is₁) (.ofEliminator F₂ s is₂) ∧
    ((∀ i, LiftingEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)) →
    (E.get F₁.args.head).block.RecAllowed E F₁.level →
    (∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E) →
    (∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j)) →
    LiftingEq E Γ (E.get F₁.args.head).block.level{F₁.args.levels}
      (.ofEliminator F₁ s is₁) (.ofEliminator F₂ s is₂)) := by
  intro hη hl hp ha hm hi
  let t := F₁.args.ind s is₁
  have ht := Defeq.indDF hη hl hp ha hi
  have hx : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
    rw [← Ctx.get_last]
    exact .var (by simpa using! ht.left.wk t)
  have hm' : E[Γ.snoc t] ⊢ (F₁.subst Subst.wk).motive s ≡ (F₂.subst Subst.wk).motive s :
      (F₁.subst Subst.wk).motiveType s E := by
    simpa [← Expr.subst_wk, Eliminator.subst] using hm.wk t
  have hi' (i) : E[Γ.snoc t] ⊢ (is₁ i).wk ≡ (is₂ i).wk :
      (E.get F₁.args.head).block.indexType F₁.args.levels s
        (F₁.args.subst Subst.wk).params (fun i => (is₁ i).wk) i := by
    simpa [IndArgs.subst, Subst.comp, ← Expr.subst_wk] using! (hi i).wk t
  have hx' : E[Γ.snoc t] ⊢ .var (Fin.last n) :
      (F₁.args.subst Subst.wk).ind s (fun i => (is₁ i).wk) := by
    simpa [t, ← Expr.subst_wk, Subst.comp] using! hx
  have h : PredicateEq E Γ (E.get F₁.args.head).block.level{F₁.args.levels}
      (.ofEliminator F₁ s is₁) (.ofEliminator F₂ s is₂) :=
    ⟨ht, hu, by
      simpa [Lifting.ofEliminator, Eliminator.subst, ← Expr.subst_wk] using!
        motiveResult_congr hm' hi' hx'⟩
  let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil t
  exact ⟨h, fun hh hr hm hc hq => ⟨h, by
    have hP := PredicateEq.inputs_wkN (Θ := Θ) fun i => (hh i).toPredicateEq
    simpa [Lifting.ofEliminator, Eliminator.subst, ← Expr.subst_wk] using!
      Defeq.recr (F₂ := F₂.subst Subst.wk) hη hl (Defeq.params_wkN hp) (fun i => (hP i).type)
        (funext fun i => (hP i).level) (fun i => (hP i).predicate)
        (Defeq.sections_wkN fun i => (hh i).value) hu hr
        (Defeq.motives_wkN hm) (Defeq.minors_wkN hc) (ChoiceEq.choices_wkN (Θ := Θ) hq) hi' hx'⟩⟩

theorem LiftingEq.input (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {i : Fin ι.nnestables}
    {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n} :
    (∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i) →
    (∀ j, E[Γ] ⊢ xs₁ j ≡ xs₂ j :
      (E.get F₁.args.head).block.inputType F₁.args.levels F₁.args.params i xs₁ j) →
    let u := ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}
    let b₁ := (RecField.input xs₁).interpret E F₁ .input
    let b₂ := (RecField.input xs₂).interpret E F₂ .input
    PredicateEq E Γ u b₁ b₂ ∧
    (E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i →
    LiftingEq E Γ u b₁ b₂) := by
  intro hp hP hx u b₁ b₂
  have hΓΔ := ((hE.entryWF F₁.args.head).block.inputTele i hp).appendCtxWF hΓ
  have hσ := SubstEq.extendFamily (Δ := (E.get F₁.args.head).block.inputTele
    F₁.args.levels F₁.args.params i) (SubstWF.id hΓ) (by simpa using hx)
  exact ⟨hP.substitution_congr hΓΔ hσ,
    fun hh => LiftingEq.substitution_congr hΓΔ ⟨hP, hh⟩ hσ⟩

variable {I : Inductive ζ ι} {Δ : Ctx ζ ι.nlevels 0 m}
  {ps : Subst ζ ι.nlevels ι.nparams m} {d : FieldSig ι.toIndArity}
  {fd : RecField ζ ι.nlevels m d} {σ₁ σ₂ : Subst ζ ℓ m n}

theorem RecFieldWF.skip {a₁ a₂ : IndArgs ζ ℓ n ι}
    (h : RecFieldWF E I Δ ps fd) (hE : EnvWF E) (hhead : (E.get a₁.head).block = I)
    (hΔ : E[Δ] ⊢ ok) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (hp₁ : Subst.comp ps{a₁.levels} σ₁ = a₁.params)
    (hp₂ : Subst.comp ps{a₁.levels} σ₂ = a₂.params)
    (hη : a₁.head = a₂.head)
    (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (hσ : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Δ{a₁.levels}) :
    LiftingEq E Γ (fd.level E I Level.param){a₁.levels}
      ((fd{a₁.levels}.subst σ₁).skip E a₁) ((fd{a₁.levels}.subst σ₂).skip E a₂) := by
  subst I
  have ht := h.instantiatedType_congr hE rfl hΔ hΓ hp₁ hp₂ hη hl hp ha hσ
  simpa [RecField.skip, RecField.instantiatedType, ← hη, ← hl] using! LiftingEq.const ht

theorem RecFieldWF.interpret {q₁ q₂ : FieldElim ζ ℓ n d}
    (h : RecFieldWF E I Δ ps fd)
    (hd : ChoiceEq E Γ F₁ F₂ (fd{F₁.args.levels}.subst σ₁) (fd{F₁.args.levels}.subst σ₂) q₁ q₂)
    (hE : EnvWF E) (hhead : (E.get F₁.args.head).block = I)
    (hΔ : E[Δ] ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hp₁ : Subst.comp ps{F₁.args.levels} σ₁ = F₁.args.params)
    (hp₂ : Subst.comp ps{F₁.args.levels} σ₂ = F₂.args.params) :
    F₁.args.head = F₂.args.head →
    F₁.args.levels = F₂.args.levels →
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)) →
    F₁.level = F₂.level →
    (∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E) →
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Δ{F₁.args.levels} →
    PredicateEq E Γ (fd.level E I Level.param){F₁.args.levels}
      ((fd{F₁.args.levels}.subst σ₁).interpret E F₁ q₁)
      ((fd{F₁.args.levels}.subst σ₂).interpret E F₂ q₂) ∧
    ((∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i) →
    (E.get F₁.args.head).block.RecAllowed E F₁.level →
    (∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j)) →
    LiftingEq E Γ (fd.level E I Level.param){F₁.args.levels}
      ((fd{F₁.args.levels}.subst σ₁).interpret E F₁ q₁)
      ((fd{F₁.args.levels}.subst σ₂).interpret E F₂ q₂)) := by
  intro hη hl hp hP hu hm hσ
  have hfd := h
  induction h generalizing n with
    (
      cases hd
      case skip =>
        have hs := hfd.skip hE hhead hΔ (.id hΓ) hp₁ hp₂ hη hl hp (fun i => (hP i).type) hσ
        simp only [RecField.interpret_skip]
        exact ⟨hs.toPredicateEq, fun _ _ _ _ => hs⟩)
  | @pi m Δ ps t u d b ht hb ih =>
    case pi hd =>
      let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{F₁.args.levels}.subst σ₁)
      have ht' := ht.instLevel F₁.args.levels
      have ht₁ := ht'.substitution_congr (hΔ.instLevel _) hσ
      have hb' := ih hd hhead (.snoc hΔ ⟨_, ht⟩) (.snoc hΓ ⟨_, ht₁.left⟩)
        (params_lift hp₁) (params_lift hp₂)
        hη hl (Defeq.params_wkN (Θ := Θ) hp) (PredicateEq.inputs_wkN (Θ := Θ) hP) hu
        (Defeq.motives_wkN (Θ := Θ) hm) (hσ.lift ⟨_, ht'⟩) hb
      rw [RecField.level, Level.inst_imax]
      exact ⟨PredicateEq.pi hΓ ht₁ hb'.1, fun hh hr hc hq =>
        LiftingEq.pi hΓ ht₁ (hb'.2 (Defeq.sections_wkN (Θ := Θ) hh) hr
          (Defeq.minors_wkN (Θ := Θ) hc) (ChoiceEq.choices_wkN (Θ := Θ) hq))⟩
  | @leaf _ _ t ps is hi =>
    case leaf =>
      let is₁ := Subst.comp is{F₁.args.levels} σ₁
      let is₂ := Subst.comp is{F₁.args.levels} σ₂
      have hi' (i) : E[Γ] ⊢ is₁ i ≡ is₂ i :
          (E.get F₁.args.head).block.indexType F₁.args.levels t F₁.args.params is₁ i := by
        rw [hhead, ← hp₁]
        simpa using! ((hi i).instLevel F₁.args.levels).substitution_congr (hΔ.instLevel _) hσ
      rw [RecField.level, Level.inst_id, ← hhead]
      have ⟨h, k⟩ := LiftingEq.ofEliminator F₁ F₂ hu hη hl hp (fun i => (hP i).type) (hm t) hi'
      exact ⟨h, fun hh hr hc hq => k (fun i => ⟨hP i, hh i⟩) hr hm hc hq⟩
  | @input _ _ i ps xs hx =>
    case input =>
      let xs₁ := Subst.comp xs{F₁.args.levels} σ₁
      let xs₂ := Subst.comp xs{F₁.args.levels} σ₂
      have hx' (j) : E[Γ] ⊢ xs₁ j ≡ xs₂ j :
          (E.get F₁.args.head).block.inputType F₁.args.levels F₁.args.params i xs₁ j := by
        rw [hhead, ← hp₁]
        simpa using! ((hx j).instLevel F₁.args.levels).substitution_congr (hΔ.instLevel _) hσ
      rw [RecField.level, Level.inst_id, ← hhead]
      have ⟨h, k⟩ := LiftingEq.input hE hΓ (fun p => (hp p).left) (hP i) hx'
      exact ⟨h, fun hh _ _ _ => k (hh i)⟩
  | @nested m Δ ps κ fields t θ ds args us qs is hqs hargs hlevels hi ih =>
    case nested u ms₁ ms₂ mins₁ mins₂ qs₁ qs₂ es₁ es₂ hr' hm' hc' he hq' =>
      let ls := F₁.args.levels
      rw [RecField.level, Level.inst_inst]
      let G₁ := Eliminator.ofLiftings θ us{ls} (Subst.comp qs{ls} σ₁)
        (fun i => ((args i){ls}.subst (σ₁.liftN (κ.arity i))).interpret E
          (F₁.subst (Subst.wkN (κ.arity i))) (es₁ i)) ⟨u, ms₁, mins₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings θ us{ls} (Subst.comp qs{ls} σ₂)
        (fun i => ((args i){ls}.subst (σ₂.liftN (κ.arity i))).interpret E
          (F₂.subst (Subst.wkN (κ.arity i))) (es₂ i)) ⟨u, ms₂, mins₂, qs₂⟩
      let is₁ := Subst.comp is{ls} σ₁
      let is₂ := Subst.comp is{ls} σ₂
      have hp' (p) : E[Γ] ⊢ G₁.args.params p ≡ G₂.args.params p :
          (E.get θ).block.paramType us{ls} G₁.args.params p := by
        simpa using! ((hqs p).instLevel ls).substitution_congr (hΔ.instLevel _) hσ
      have hB := (hE.entryWF θ).block
      have hargs' (i : Fin κ.nnestables) :=
        ih i (he i) hhead ((hB.inputTele i hqs).appendCtxWF hΔ)
          ((hB.inputTele i fun p => (hp' p).left).appendCtxWF hΓ)
          (params_lift hp₁) (params_lift hp₂)
          hη hl (Defeq.params_wkN hp) (PredicateEq.inputs_wkN hP) hu
          (Defeq.motives_wkN hm) (hB.liftInput i hqs hσ) (hargs i)
      have hP' (i : Fin κ.nnestables) := by
        have h := (hargs' i).1
        rw [hlevels i, Level.inst_inst] at h
        exact h
      have hi' (i) : E[Γ] ⊢ is₁ i ≡ is₂ i :
          (E.get θ).block.indexType us{ls} t G₁.args.params is₁ i := by
        simpa using! ((hi i).instLevel ls).substitution_congr (hΔ.instLevel _) hσ
      have ⟨h, k⟩ := LiftingEq.ofEliminator G₁ G₂ rfl rfl rfl hp' (fun i => (hP' i).type) (hm' t) hi'
      exact ⟨h, fun hh hr hc hq => k (fun i => ⟨hP' i,
        ((hargs' i).2 (Defeq.sections_wkN hh) hr
          (Defeq.minors_wkN hc) (ChoiceEq.choices_wkN hq)).value⟩) hr' hm' hc' hq'⟩

theorem Eliminator.field_congr (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields) :
    F₁.args.head = F₂.args.head →
    F₁.args.levels = F₂.args.levels →
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)) →
    F₁.level = F₂.level →
    (∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E) →
    ChoiceEq E (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j) (F₁.choices s c j) (F₂.choices s c j) →
    let C := (E.get F₁.args.head).block.ctors s c
    let Δ := Γ ++ C.ordinaryFieldTele F₁.args.levels F₁.args.params
    let u := ((C.recursive j).level E (E.get F₁.args.head).block Level.param){F₁.args.levels}
    PredicateEq E Δ u (F₁.field E s c j) (F₂.field E s c j) ∧
    ((∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i) →
    (E.get F₁.args.head).block.RecAllowed E F₁.level →
    (∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j)) →
    LiftingEq E Δ u (F₁.field E s c j) (F₂.field E s c j)) := by
  intro hη hl hp hP hu hm hq' C Δ u
  have hB := (hE.entryWF F₁.args.head).block
  have hC := hB.ctors s c
  have hΘ := hC.ordinaryFieldTele fun p => (hp p).left
  have hσ := (paramSubstEq hp).liftN
    (hC.ordinaryTele F₁.args.levels)
  rw [← Ctx.instL_append] at hσ
  unfold IndArgs.recField at hq'
  rw [← hη, ← hl] at hq'
  have ⟨h, k⟩ := (hC.recursive j).interpret hq' hE rfl (hC.ordinaryCtx hB) (hΘ.appendCtxWF hΓ)
    (by simp [Eliminator.subst, IndArgs.subst]) (by simp [Eliminator.subst, IndArgs.subst])
    hη hl (Defeq.params_wkN hp) (PredicateEq.inputs_wkN hP) hu (Defeq.motives_wkN hm) hσ
  exact ⟨by simpa [field, IndArgs.recField, ← hη, ← hl, u, C] using! h,
    fun hh hr hc hq => by
      simpa [field, IndArgs.recField, ← hη, ← hl, u, C] using!
        k (Defeq.sections_wkN hh) hr (Defeq.minors_wkN hc) (ChoiceEq.choices_wkN hq)⟩

end Metalean
