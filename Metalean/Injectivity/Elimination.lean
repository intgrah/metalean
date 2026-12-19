/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Choice
public import Metalean.Injectivity.Field
public import Metalean.Injectivity.Lifting

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

structure EliminatorJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n)
    (Γ : Ctx ζ ℓ 0 m) (F₁ F₂ : Eliminator ζ ℓ m ι) : Prop where
  head : F₁.args.head = F₂.args.head
  levels : F₁.args.levels = F₂.args.levels
  params : ∀ p, Judgment E Δ Γ (F₁.args.params p) (F₂.args.params p)
    ((E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
  inputs : ∀ i, Judgment E Δ (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
    (F₁.args.inputs i) (F₂.args.inputs i) (.sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels})
  predLevels : F₁.predLevels = F₂.predLevels
  predicates : ∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
    (F₁.args.inputs i)] ⊢ F₁.predicates i ≡ F₂.predicates i : .sort (F₁.predLevels i)
  sections : ∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
    (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i
  approx : ∀ i, Approximates E Δ r
    ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
    (F₁.sections i) (F₂.sections i)
  level : F₁.level = F₂.level
  allowed : (E.get F₁.args.head).block.RecAllowed E F₁.level
  motives : ∀ s, Judgment E Δ Γ (F₁.motive s) (F₂.motive s) (F₁.motiveType s E)
  minors : ∀ s c, Judgment E Δ Γ (F₁.minor s c) (F₂.minor s c) (F₁.caseFnType E s c)
  choices : ∀ s c j, FieldElim.Rel E (fun {_} => Judgment E Δ)
    (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
    (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
    (F₁.args.recField E s c j) (F₂.args.recField E s c j)
    (F₁.choices s c j) (F₂.choices s c j)

theorem EliminatorJudgment.mono {r' : Evaluation ζ ℓ n}
    (h : EliminatorJudgment E Δ r Γ F₁ F₂) (hr : r' ≤ r) :
    EliminatorJudgment E Δ r' Γ F₁ F₂ :=
  { h with approx := fun i => (h.approx i).mono hr }

theorem EliminatorJudgment.liftings (h : EliminatorJudgment E Δ r Γ F₁ F₂) (i : Fin ι.nnestables) :
    LiftingEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i) :=
  ⟨⟨(h.inputs i).eq, congrFun h.predLevels i, h.predicates i⟩, h.sections i⟩

theorem EliminatorJudgment.wkN {k : Nat} (h : EliminatorJudgment E Δ r Γ F₁ F₂)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (Ξ : Ctx ζ ℓ m (m + k)) :
    EliminatorJudgment E Δ r (Γ ++ Ξ) (F₁.subst (Subst.wkN k)) (F₂.subst (Subst.wkN k)) :=
  have hp p := (h.params p).eq.left
  have hP := PredicateEq.inputs_wkN (Θ := Ξ) fun i => (h.liftings i).toPredicateEq
  ⟨h.head, h.levels, Judgment.params_wkN h.params, Judgment.inputs_wkN hE hΓ hp h.inputs,
    h.predLevels, fun i => (hP i).predicate, Defeq.sections_wkN h.sections,
    Approximates.sections_wkN hE hΓ hp (fun i => (h.inputs i).eq.left) h.approx,
    h.level, h.allowed,
    fun s => by
      have j := (h.motives s).wkN (Ξ := Ξ)
      rw [Eliminator.motiveType_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst] at j
      exact j,
    fun s c => by
      have j := (h.minors s c).wkN (Ξ := Ξ)
      rw [Eliminator.caseFnType_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst] at j
      exact j,
    FieldElim.Rel.choices_wkN hE hΓ hp h.choices⟩

def PreservesElimination (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n) : Prop :=
  ∀ {m : Nat} {Γ : Ctx ζ ℓ 0 m} {ι : IndSig} {s : Fin ι.nsorts}
    {F₁ F₂ : Eliminator ζ ℓ m ι}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m},
  E[Γ] ⊢ ok →
  Block E Δ (E.get F₁.args.head).block →
  EliminatorJudgment E Δ r Γ F₁ F₂ →
  (∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
    ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i)) →
  Judgment E Δ Γ maj₁ maj₂ (F₁.args.ind s is₁) →
  Approximates E Δ r Γ (F₁.apply s is₁ maj₁) (F₂.apply s is₂ maj₂)

theorem PreservesElimination.ofEliminator (h : PreservesElimination E Δ r)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i)) :
    LiftingEq E Γ (E.get F₁.args.head).block.level{F₁.args.levels}
        (.ofEliminator F₁ s is₁) (.ofEliminator F₂ s is₂) ∧
      Approximates E Δ r (Γ.snoc (F₁.args.ind s is₁))
        (Lifting.ofEliminator F₁ s is₁).value (Lifting.ofEliminator F₂ s is₂).value := by
  have ⟨hη, hl, hp, ha, _, _, _, _, hu, hr, hm, hc, hq⟩ := hF
  have he := (LiftingEq.ofEliminator F₁ F₂ hu
    hη hl (fun p => (hp p).eq) (fun i => (ha i).eq) (hm s).eq (fun i => (hi i).eq)).2
    hF.liftings hr (fun s => (hm s).eq) (fun s c => (hc s c).eq) (fun s c j => (hq s c j).eq)
  let t := F₁.args.ind s is₁
  let Θ : Ctx ζ ℓ m (m + 1) := .snoc .nil t
  let G₁ := F₁.subst Subst.wk
  have hΓ' : E[Γ.snoc t] ⊢ ok := .snoc hΓ ⟨_, he.type.left⟩
  have hi' i : Judgment E Δ (Γ.snoc t) (is₁ i).wk (is₂ i).wk
      ((E.get G₁.args.head).block.indexType G₁.args.levels s G₁.args.params (fun i => (is₁ i).wk) i) := by
    have hj := (hi i).wkN (Ξ := Θ)
    simp only [Expr.wkN_eq_subst, Inductive.indexType_subst] at hj
    simp only [← Expr.subst_wk]
    exact hj
  have hx : Judgment E Δ (Γ.snoc t) (.var (Fin.last m)) (.var (Fin.last m))
      (G₁.args.ind s (fun i => (is₁ i).wk)) := by
    have hj := Judgment.id (Δ := Δ) hΓ' (Fin.last m)
    rw [Expr.subst_id, Ctx.get_last, ← Expr.subst_wk, IndArgs.ind_subst] at hj
    simpa [t, G₁, Eliminator.subst, Subst.comp, ← Expr.subst_wk] using! hj
  exact ⟨he, h hΓ' j (hF.wkN hE hΓ Θ) hi' hx⟩

end Metalean
