/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Fundamental

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n}

def reflectVars (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Val ζ ℓ n n →𝒄 Val ζ ℓ n n :=
  .ofFun fun ρ i => project E Γ (name E Γ (Γ.get i) (.var i))
    (eval E Γ (Γ.get i) Subst.id ρ, pack (.ne (.var i)))

def valuation (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Val ζ ℓ n n :=
  ContinuousHom.leastFix (reflectVars E Γ)

def value (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : V ζ ℓ n :=
  eval E Γ a Subst.id (valuation E Γ)

theorem valuation_eq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (i : Fin n) :
    valuation E Γ i = project E Γ (name E Γ (Γ.get i) (.var i))
      (value E Γ (Γ.get i), pack (.ne (.var i))) :=
  congrFun (ContinuousHom.leastFix_eq (reflectVars E Γ)) i

theorem admissible (hΓ : E[Γ] ⊢ ok) : Admissible E Γ Γ Subst.id (valuation E Γ) := by
  refine ⟨hΓ, hΓ, .id hΓ, fun i => ?_⟩
  rw [Expr.subst_id, valuation_eq]
  exact project_idempotent ..

theorem value_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A) :
    value E Γ a = value E Γ b :=
  (sound hE he).agrees (admissible hΓ).refl

theorem typeValue_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ) :
    value E Γ A = value E Γ B := by
  induction he using Relation.TransGen.trans_induction_on with
  | single he =>
    have ⟨_, he⟩ := he
    exact value_eq hE hΓ he
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Metalean
