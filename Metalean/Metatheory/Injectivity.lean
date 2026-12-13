/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context
public import Metalean.Typing.Env.Defs
import Metalean.Fundamental

@[expose] public section

namespace Metalean

open Relation OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

private noncomputable def valuationStep (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :
    Val ζ ℓ n n →𝒄 Val ζ ℓ n n :=
  .ofFun fun ρ i => project E Γ (name E Γ (Γ.get i) (.var i)) (eval E Γ (Γ.get i) Subst.id ρ, ρ i)

private theorem Defeq.observe (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a b A : Expr ζ ℓ n}
    (h : E[Γ] ⊢ a ≡ b : A) :
    let ρ := ContinuousHom.leastFix (valuationStep E Γ)
    head (eval E Γ a Subst.id ρ) = head (eval E Γ b Subst.id ρ) := by
  let ρ := ContinuousHom.leastFix (valuationStep E Γ)
  have v : Admissible E Γ Γ Subst.id ρ := by
    refine ⟨hΓ, hΓ, .id hΓ, fun i => ?_⟩
    rw [Expr.subst_id]
    exact congrFun (ContinuousHom.leastFix_eq (valuationStep E Γ)).symm i
  exact congrArg head ((sound hE h).agrees v.refl)

private theorem TypeEq.observe (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a b : Expr ζ ℓ n}
    (h : E[Γ] ⊢ a ≡ b typ) :
    let ρ := ContinuousHom.leastFix (valuationStep E Γ)
    head (eval E Γ a Subst.id ρ) = head (eval E Γ b Subst.id ρ) := by
  induction h using TransGen.trans_induction_on with
  | single h => exact h.choose_spec.observe hE hΓ
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TypeEq.sort_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level ℓ}
    (h : E[Γ] ⊢ .sort l₁ ≡ .sort l₂ typ) : l₁ = l₂ := by
  simpa [eval_eq E Γ (.sort _), evaluate, Layer.head] using h.observe hE hΓ

theorem TypeEq.forallE_inj
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ →
    E[Γ] ⊢ t₁ ≡ t₂ typ ∧ E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ ∧ E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' typ := by
  intro hE hΓ h
  apply piName_inj h.left h.right
  simpa [eval_pi, piName] using h.observe hE hΓ

theorem Defeq.ind_inj {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {X : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ : X →
    ls₁ = ls₂ ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ ps₁ p) ∧
      ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls₁ s ps₁ is₁ i := by
  intro hE hΓ h
  apply indName_inj hE h.left h.right
  simpa [eval_eq E Γ (.ind ..), evaluate] using h.observe hE hΓ

theorem TypeEq.quot_inj
    {η : Head ζ .quot} {l₁ l₂ : Level ℓ} {α α' r r' : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quot η l₁ α r ≡ .quot η l₂ α' r' typ →
    l₁ = l₂ ∧ E[Γ] ⊢ α ≡ α' : .sort l₁ ∧ E[Γ] ⊢ r ≡ r' : Quot.relType α := by
  intro hE hΓ h
  apply quotName_inj h.left h.right
  simpa [eval_eq E Γ (.quot ..), evaluate, Layer.head, quotName] using h.observe hE hΓ

theorem TypeEq.forallE_congr {t : Expr ζ ℓ n} {l : Level ℓ}
    {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ t : .sort l →
    E[Γ.snoc t] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ .forallE t t₁' ≡ .forallE t t₂' typ := by
  intro ht h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (.forallEDF ht h h)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem TypeEq.instCongr {t v : Expr ζ ℓ n}
    {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ v : t →
    E[Γ.snoc t] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ t₁'.inst v ≡ t₂'.inst v typ := by
  intro hΓ hv h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact .ofDefEq (h.substitution (SubstWF.inst hΓ hv))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Metalean
