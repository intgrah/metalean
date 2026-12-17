/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Execution
public import Metalean.Normalisation.Fundamental
import Metalean.Injectivity.Inversion

@[expose] public section

namespace Metalean.Checker.Slow

open Normalisation Program

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e t A : Expr ζ ℓ n} {u : Level ℓ}

def normalise (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (he : E[Γ] ⊢ e : t) :
    {x // E[Γ] ⊢ e ⇓ x : t} :=
  run Query.body (ask (.term Γ e t)) (by
    have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ he
    exact ⟨x, (executes hx).1, hx⟩)

def normaliseType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    {r : (Form E ℓ n .normal × Level ℓ) × Expr ζ ℓ n //
      (E[Γ] ⊢ t ⇓ r.1.1 : .sort r.1.2) ∧ (E[Γ] ⊢ t ↠ r.2 : .sort r.1.2)} :=
  run Query.body (ask (.type Γ t)) (by
    have ⟨u, ht⟩ := ht
    have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ ht
    have ⟨b, hr, hb⟩ := (executes hx).2 u rfl
    exact ⟨((x, u), b), hb, hx, hr⟩)

def isDefEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  let r₁ := normalise hE hΓ e₁ t he₁
  let r₂ := normalise hE hΓ e₂ t he₂
  decidable_of_iff (r₁.val = r₂.val)
    ⟨fun h => r₁.property.defeq hE hΓ (h.symm ▸ r₂.property),
      fun h => r₁.property.eq_of_defeq hE hΓ h r₂.property⟩

def checkTypeEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n)
    (ht₁ : E[Γ] ⊢ t₁ typ) (ht₂ : E[Γ] ⊢ t₂ typ) :
    Decidable (E[Γ] ⊢ t₁ ≡ t₂ typ) :=
  let r₁ := normaliseType hE hΓ t₁ ht₁
  let r₂ := normaliseType hE hΓ t₂ ht₂
  decidable_of_iff (r₁.val.1.1 = r₂.val.1.1) (by
    have h₁ := r₁.property.1
    have h₂ := r₂.property.1
    exact ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
      fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩)

theorem normalType_shape {x : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ t ≡ A typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) :
    ∃ v, E[Γ] ⊢ (normaliseType hE hΓ t he.left).val.2 ⇓ᵥ x : .sort v := by
  have ⟨hn, hw⟩ := (normaliseType hE hΓ t he.left).property
  have ⟨_, hr, hc⟩ := hn.type_inv
  rw [hr.unique hw, hn.eq_of_defeq hE hΓ (he.sortEq hE hΓ hn.typed) ha] at hc
  exact ⟨_, hc⟩

theorem normalType_typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ e : (normaliseType hE hΓ t he.regular).val.2 :=
  (TypeEq.ofDefEq (normaliseType hE hΓ t he.regular).property.2.defeq).conv he

def expectSort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun u => E[Γ] ⊢ e : .sort u :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) :
        (normaliseType hE hΓ t ht.regular).val.2 = .sort u := by
      have ⟨_, hc⟩ := normalType_shape hE hΓ (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      grind [cases Canonical]
    have hw := normalType_typed hE hΓ ht
    generalize (normaliseType hE hΓ t ht.regular).val.2 = T at hw hs
    cases T with
    | sort u => exact .isTrue u hw
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu

def expectForall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun AB : Expr ζ ℓ n × Expr ζ ℓ (n + 1) => E[Γ] ⊢ e : .forallE AB.1 AB.2 :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (he : E[Γ] ⊢ e : .forallE A B) :
        ∃ d c, (normaliseType hE hΓ t ht.regular).val.2 = .forallE d c := by
      have hn := (normaliseType hE hΓ (.forallE A B) he.regular).property.1
      have ⟨_, _, _, _, _, _, h⟩ := forallE_inv hn
      have ⟨_, hc⟩ := normalType_shape hE hΓ (Defeq.uniqTy hE hΓ ht he) hn
      rw [h] at hc
      grind [cases Canonical]
    have hw := normalType_typed hE hΓ ht
    generalize (normaliseType hE hΓ t ht.regular).val.2 = T at hw hs
    cases T with
    | forallE A B => exact .isTrue (A, B) hw
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he

end Metalean.Checker.Slow
