/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Determinism
public import Metalean.Normalisation.World

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A B C : Expr ζ ℓ n} {u v : Level ℓ} {x y : Form E ℓ n .normal}

structure Coherent (E : Env ζ) (ℓ : Nat) : Prop where
  types : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {A B x y u v}, E[Γ] ⊢ ok →
    E[Γ] ⊢ A ≡ B typ → E[Γ] ⊢ A ⇓ x : .sort u → E[Γ] ⊢ B ⇓ y : .sort v → x = y

structure TypeNorm (Γ : Ctx ζ ℓ 0 n) (A B : Expr ζ ℓ n) (u : Level ℓ)
    (x : Form E ℓ n .normal) : Prop where
  left : E[Γ] ⊢ A ⇓ x : .sort u
  right : E[Γ] ⊢ B ⇓ x : .sort u

theorem TypeNorm.trans (h₁ : TypeNorm Γ A B u x) (h₂ : TypeNorm Γ B C v y) :
    TypeNorm Γ A C u x := by
  obtain rfl := h₁.right.level_unique h₂.left
  obtain rfl := h₁.right.unique h₂.left
  exact ⟨h₁.left, h₂.right⟩

end Metalean.Normalisation
