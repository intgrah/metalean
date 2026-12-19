/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Inversion
public import Metalean.Injectivity.Reflection

import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.spine_inj {a₁ a₂ : Expr ζ ℓ n} {z₁ z₂ : Layer.Spine ζ ℓ n} {u₁ u₂ : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a₁ ≡ a₂ typ)
    (h₁ : Reflects E Γ (valuation E Γ) a₁ z₁ (.sort u₁))
    (h₂ : Reflects E Γ (valuation E Γ) a₂ z₂ (.sort u₂)) : z₁ = z₂ := by
  have e := congrArg unpack (typeValue_eq hE hΓ he)
  simp only [value, h₁.sort, h₂.sort] at e
  split at e <;> split at e <;> cases e <;> rfl

theorem TypeEq.var_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {i₁ i₂ : Fin n}
    (h : E[Γ] ⊢ .var i₁ ≡ .var i₂ typ) : i₁ = i₂ := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  exact Layer.Spine.var.inj (h.spine_inj hE hΓ (.var hE hΓ h₁) (.var hE hΓ h₂))

theorem TypeEq.const_inj {k : Nat} {kind : ConstKind} {η₁ η₂ : Head ζ (.const kind k)}
    {ls₁ ls₂ : Fin k → Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hk : kind ≠ .def)
    (h : E[Γ] ⊢ .const η₁ ls₁ ≡ .const η₂ ls₂ typ) : η₁ = η₂ ∧ ls₁ = ls₂ := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  simpa using h.spine_inj hE hΓ (.conv hE hΓ (.const hk h₁) h₁.const_inv.symm)
    (.conv hE hΓ (.const hk h₂) h₂.const_inv.symm)

theorem TypeEq.var_app_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {i₁ i₂ : Fin n}
    {a₁ a₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ .app (.var i₁) a₁ ≡ .app (.var i₂) a₂ typ) :
    i₁ = i₂ ∧ ∃ A, E[Γ] ⊢ a₁ ≡ a₂ : A := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  have ⟨_, _, hf₁, ha₁, ht₁⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, ht₂⟩ := h₂.app_inv
  have e := h.spine_inj hE hΓ
    (.conv hE hΓ (.app hE (admissible hΓ) (.var hE hΓ hf₁) ha₁) ht₁.symm)
    (.conv hE hΓ (.app hE (admissible hΓ) (.var hE hΓ hf₂) ha₂) ht₂.symm)
  have ⟨hi, ha⟩ := Layer.Spine.app.inj e
  obtain rfl := Layer.Spine.var.inj hi
  have ⟨hd, _, _⟩ := (hf₁.var_inv.trans hf₂.var_inv.symm).forallE_inj hE hΓ
  exact ⟨rfl, _, of_name_eq hd ha₁ ha₂ ha⟩

end Metalean
