/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}

/--
`E[Γ] ⊢ A ≡ B typ` means that a nonempty chain of definitional equalities connects
`A` and `B`. Each equality is at a sort, which may vary along the chain.
-/
def TypeEq (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  Relation.TransGen fun t₁ t₂ => ∃ u, E[Γ] ⊢ t₁ ≡ t₂ : .sort u

@[inherit_doc] notation:65 E "[" Γ "]" " ⊢ " t₁:51 " ≡ " t₂:51 " typ" => TypeEq E Γ t₁ t₂

variable {e₁ e₂ t t₁ t₂ t₃ : Expr ζ ℓ n}

namespace TypeEq

theorem ofDefEq :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u →
    E[Γ] ⊢ t₁ ≡ t₂ typ :=
  fun h => .single ⟨u, h⟩

theorem symm :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₂ ≡ t₁ typ :=
  fun h => Relation.TransGen.mono (fun _ _ ⟨u, he⟩ => ⟨u, he.symm⟩) _ _
    (Relation.TransGen.swap _ _ h)

theorem trans :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₂ ≡ t₃ typ →
    E[Γ] ⊢ t₁ ≡ t₃ typ :=
  Relation.TransGen.trans

theorem conv :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₂ := by
  intro h
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact .defeqDF h
  | trans _ _ ih₁ ih₂ => exact fun d => ih₂ (ih₁ d)

theorem left :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₁ typ := by
  intro h
  have ⟨_, ⟨u, h⟩, _⟩ := Relation.TransGen.head'_iff.mp h
  exact ⟨u, h.left⟩

theorem right :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ] ⊢ t₂ typ :=
  fun h => h.symm.left

end TypeEq

theorem IsType.typeEq {t : Expr ζ ℓ n} :
    E[Γ] ⊢ t typ →
    E[Γ] ⊢ t ≡ t typ :=
  fun ⟨_, h⟩ => .ofDefEq h

theorem Defeq.snocConvTy {t₁ t₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ t₁ ≡ t₂ typ)
    {e₁ e₂ t' : Expr ζ ℓ (n + 1)} :
    E[Γ.snoc t₁] ⊢ e₁ ≡ e₂ : t' →
    E[Γ.snoc t₂] ⊢ e₁ ≡ e₂ : t' := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h => have ⟨_, h⟩ := h; exact h.snocConv
  | trans _ _ ih₁ ih₂ => exact fun d => ih₂ (ih₁ d)

theorem TypeEq.snocConvTy {t₁ t₂ : Expr ζ ℓ n}
    {e₁ e₂ : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ.snoc t₁] ⊢ e₁ ≡ e₂ typ →
    E[Γ.snoc t₂] ⊢ e₁ ≡ e₂ typ :=
  fun h => Relation.TransGen.mono (fun _ _ ⟨u, he⟩ => ⟨u, Defeq.snocConvTy h he⟩) _ _

theorem TypeEq.substitution_congr {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ n m} :
    SubstCongr E Δ Γ σ₁ σ₂ →
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Δ] ⊢ t₁.subst σ₁ ≡ t₂.subst σ₂ typ := by
  intro hσ h
  have ⟨_, ht₂⟩ := h.right
  have h₁ : E[Δ] ⊢ t₁.subst σ₁ ≡ t₂.subst σ₁ typ :=
    Relation.TransGen.lift (Expr.subst σ₁)
      (fun _ _ ⟨u, he⟩ => ⟨u, he.substitution_congr hσ.left⟩) _ _ h
  exact h₁.trans (.ofDefEq (ht₂.substitution_congr hσ))

theorem TypeEq.forallE_dom {t₁ t₂ : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)} {v : Level ℓ}
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc t₁] ⊢ t' : .sort v →
    E[Γ] ⊢ .forallE t₁ t' ≡ .forallE t₂ t' typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact fun hb => .ofDefEq (.forallEDF h hb (Defeq.snocConvTy (.ofDefEq h) hb))
  | trans h₁ _ ih₁ ih₂ => exact fun hb => (ih₁ hb).trans (ih₂ (Defeq.snocConvTy h₁ hb))

theorem TypeEq.lam_congr {t₁ t₂ : Expr ζ ℓ n} {t' e₁' e₂' : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t' →
    E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t' := by
  intro h he
  induction h using Relation.TransGen.trans_induction_on generalizing e₁' with
  | single h =>
    have ⟨_, h⟩ := h
    have ⟨_, ht⟩ := he.regular
    exact .lamDF h ht (h.snocConv ht) he (h.snocConv he)
  | trans h₁ _ ih₁ ih₂ =>
    have ⟨_, ht⟩ := he.regular
    exact (ih₁ he).trans ((TypeEq.forallE_dom h₁ ht).symm.conv
      (ih₂ (Defeq.snocConvTy h₁ he.right)))

theorem TypeEq.forallE_cod {t : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} {u : Level ℓ} :
    E[Γ] ⊢ t : .sort u →
    E[Γ.snoc t] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ .forallE t t₁' ≡ .forallE t t₂' typ :=
  fun ht => Relation.TransGen.lift (Expr.forallE t)
    (fun _ _ ⟨_, h⟩ => ⟨_, .forallEDF ht h h⟩) _ _

theorem TypeEq.forallE_congr {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ →
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ :=
  fun hd hc =>
    have ⟨_, ht⟩ := hd.left
    have ⟨_, ht'⟩ := hc.right
    (TypeEq.forallE_cod ht hc).trans (hd.forallE_dom ht')

section

variable {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}

theorem TypeEq.substitution {σ : Subst ζ ℓ n m} {t₁ t₂ : Expr ζ ℓ n} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁] ⊢ t₁ ≡ t₂ typ →
    E[Γ₂] ⊢ t₁.subst σ ≡ t₂.subst σ typ :=
  fun hσ => Relation.TransGen.lift (Expr.subst σ)
    (fun _ _ ⟨u, h⟩ => ⟨u, h.substitution hσ⟩) _ _

theorem SubstWF.snocConv {t₁ t₂ : Expr ζ ℓ m} {σ : Subst ζ ℓ n (m + 1)} :
    E[Γ₂] ⊢ t₁ ≡ t₂ typ →
    E[Γ₂.snoc t₁] ⊢ σ ⊣ Γ₁ →
    E[Γ₂.snoc t₂] ⊢ σ ⊣ Γ₁ :=
  fun h hσ v => Defeq.snocConvTy h (hσ v)

end

end Metalean
