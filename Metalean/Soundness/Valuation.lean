/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Substitution
public import Metalean.Typing.Telescope

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {ℓ n m : Nat}

structure Admissible (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) : Prop where
  source : E[Γ] ⊢ ok
  target : E[Δ] ⊢ ok
  typed : E[Δ] ⊢ σ ⊣ Γ
  fixed : ∀ i, project E Δ (name E Δ ((Γ.get i).subst σ) (σ i))
    (eval E Δ (Γ.get i) σ ρ, ρ i) = ρ i

structure Related (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (σ τ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) : Prop where
  left : Admissible E Δ Γ σ ρ
  right : Admissible E Δ Γ τ ρ
  eq : E[Δ] ⊢ σ ≡ τ ⊣ Γ

variable {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {a b A : Expr ζ ℓ m} {u : Level ℓ}

theorem Admissible.refl (v : Admissible E Δ Γ σ ρ) : Related E Δ Γ σ σ ρ :=
  ⟨v, v, v.typed⟩

theorem Related.symm (v : Related E Δ Γ σ τ ρ) : Related E Δ Γ τ σ ρ :=
  ⟨v.right, v.left, v.eq.symm v.left.source⟩

theorem Related.sub (v : Related E Δ Γ σ τ ρ) (h : E[Γ] ⊢ a ≡ b : A) :
    E[Δ] ⊢ a.subst σ ≡ b.subst τ : A.subst σ :=
  h.substitution_congr v.left.source v.eq

theorem Related.type (v : Related E Δ Γ σ τ ρ) (h : E[Γ] ⊢ a ≡ b : .sort u) :
    E[Δ] ⊢ a.subst σ ≡ b.subst τ typ :=
  .ofDefEq (v.sub h)

theorem Related.name (v : Related E Δ Γ σ τ ρ) (h : E[Γ] ⊢ a ≡ b : A) :
    name E Δ (A.subst σ) (a.subst σ) = name E Δ (A.subst τ) (b.subst τ) :=
  name_eq ((IsType.typeEq h.regular).substitution_congr v.left.source v.eq) (v.sub h)

theorem Admissible.extend (v : Admissible E Δ Γ σ ρ) {t : Expr ζ ℓ n} {x : V ζ ℓ n}
    (hA : E[Γ] ⊢ A typ) (ht : E[Δ] ⊢ t : A.subst σ)
    (hx : project E Δ (name E Δ (A.subst σ) t) (eval E Δ A σ ρ, x) = x) :
    Admissible E Δ (Γ.snoc A) (σ.extend t) (Fin.snoc ρ x) := by
  refine ⟨.snoc v.source hA, v.target, SubstEq.extend ht v.typed, ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend, eval_wk]
  | cast i => simpa [Expr.wk_subst_extend, eval_wk] using v.fixed i

end Metalean
