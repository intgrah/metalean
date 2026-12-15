/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context
public import Metalean.Typing.Env.Defs
import Metalean.Soundness.Reflection

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.sort_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level ℓ}
    (h : E[Γ] ⊢ .sort l₁ ≡ .sort l₂ typ) : l₁ = l₂ := by
  simpa [value, eval_eq E Γ (.sort _), evaluate] using congrArg unpack (typeValue_eq hE hΓ h)

theorem TypeEq.forallE_inj
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ →
    E[Γ] ⊢ t₁ ≡ t₂ typ ∧ E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ ∧ E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' typ := by
  intro hE hΓ h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_pi, pi] at e
  have ⟨hd, hc, _⟩ := e
  exact piName_inj h.left h.right congr(Expr.forallE $hd $hc)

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
  have e := congrArg unpack (value_eq hE hΓ h)
  simp [value, eval_eq E Γ (.ind ..), evaluate, inductiveCode] at e
  have ⟨hl, hp, hi, _⟩ := e
  exact indName_inj hE h.left h.right congr(Expr.ind η s $hl $hp $hi)

theorem TypeEq.quot_inj
    {η : Head ζ .quot} {l₁ l₂ : Level ℓ} {α α' r r' : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quot η l₁ α r ≡ .quot η l₂ α' r' typ →
    l₁ = l₂ ∧ E[Γ] ⊢ α ≡ α' : .sort l₁ ∧ E[Γ] ⊢ r ≡ r' : Quot.relType α := by
  intro hE hΓ h
  apply quotName_inj h.left h.right
  simpa [value, eval_eq E Γ (.quot ..), evaluate, quotName] using
    congrArg unpack (typeValue_eq hE hΓ h)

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
