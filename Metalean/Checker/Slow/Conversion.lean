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
  {e t A : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u : Level ℓ}

def normalise (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (he : E[Γ] ⊢ e : t) :
    Form E ℓ n .normal :=
  (run Query.body (ask (.term Γ e t)) (by
    have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ he
    exact ⟨x, (executes hx).1⟩)).val

theorem normalise_correct (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ e ⇓ normalise hE hΓ e t he : t := by
  have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ he
  rw [normalise, (executes hx).1.run_eq]
  exact hx

def normaliseType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Form E ℓ n .normal :=
  (run Query.body (ask (.type Γ t)) (by
    have ⟨u, ht⟩ := ht
    have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ ht
    exact ⟨(x, u), ((executes hx).2 u rfl).1⟩)).val.1

theorem normaliseType_correct (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : .sort u) :
    E[Γ] ⊢ t ⇓ normaliseType hE hΓ t ⟨u, ht⟩ : .sort u := by
  have ⟨x, hx⟩ := (validity hE ℓ).total hE hΓ ht
  rw [normaliseType, ((executes hx).2 u rfl).1.run_eq]
  exact hx

def isDefEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  decidable_of_iff (normalise hE hΓ e₁ t he₁ = normalise hE hΓ e₂ t he₂) (by
    have h₁ := normalise_correct hE hΓ he₁
    have h₂ := normalise_correct hE hΓ he₂
    exact ⟨fun h => h₁.defeq hE hΓ (h.symm ▸ h₂), fun h => h₁.eq_of_defeq hE hΓ h h₂⟩)

def checkTypeEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n)
    (ht₁ : E[Γ] ⊢ t₁ typ) (ht₂ : E[Γ] ⊢ t₂ typ) :
    Decidable (E[Γ] ⊢ t₁ ≡ t₂ typ) :=
  decidable_of_iff (normaliseType hE hΓ t₁ ht₁ = normaliseType hE hΓ t₂ ht₂) (by
    have ⟨_, ht₁⟩ := ht₁
    have ⟨_, ht₂⟩ := ht₂
    have h₁ := normaliseType_correct hE hΓ ht₁
    have h₂ := normaliseType_correct hE hΓ ht₂
    exact ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
      fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ ht₁) h₂⟩)

def whnfType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Expr ζ ℓ n :=
  (run (Query.body (E := E)) (ask (.head Γ t)) (by
    have ⟨u, ht⟩ := ht
    have ⟨_, hx⟩ := (validity hE ℓ).total hE hΓ ht
    have ⟨T, hr, _⟩ := hx.type_inv
    exact ⟨T, ((executes hx).2 u rfl).2 T hr⟩)).val

theorem whnfType_correct (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ t : .sort u) :
    E[Γ] ⊢ t ↠ whnfType hE hΓ t ⟨u, ht⟩ : .sort u := by
  have hx := normaliseType_correct hE hΓ ht
  have ⟨T, hr, _⟩ := hx.type_inv
  rw [whnfType, (((executes hx).2 u rfl).2 T hr).run_eq]
  exact hr

theorem whnfType_typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ e : whnfType hE hΓ t he.regular := by
  have ⟨_, ht⟩ := he.regular
  exact (TypeEq.ofDefEq (whnfType_correct hE hΓ ht).defeq).conv he

theorem whnfType_canonical {x : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ t ≡ A typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) :
    E[Γ] ⊢ whnfType hE hΓ t he.left ⇓ᵥ x : .sort u := by
  have ht := (he.symm.sortEq hE hΓ ha.typed).symm
  have hn := normaliseType_correct hE hΓ ht.left
  have ⟨_, hr, hc⟩ := hn.type_inv
  rwa [hr.unique (whnfType_correct hE hΓ ht.left), hn.eq_of_defeq hE hΓ ht ha] at hc

def expectSort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun u => E[Γ] ⊢ e : .sort u :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) :
        whnfType hE hΓ t ht.regular = .sort u := by
      have hc := whnfType_canonical hE hΓ (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      grind [cases Canonical]
    have hw := whnfType_typed hE hΓ ht
    generalize whnfType hE hΓ t ht.regular = T at hw hs
    cases T with
    | sort u => exact .isTrue u hw
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu

theorem whnfType_forall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ e : t)
    (he : E[Γ] ⊢ e : .forallE A B) :
    ∃ A' B', whnfType hE hΓ t ht.regular = .forallE A' B' := by
  have ⟨_, hpi⟩ := he.regular
  have hn := normaliseType_correct hE hΓ hpi
  have ⟨_, _, _, _, _, _, heq⟩ := forallE_inv hn
  have hc := whnfType_canonical hE hΓ (Defeq.uniqTy hE hΓ ht he) hn
  rw [heq] at hc
  generalize whnfType hE hΓ t ht.regular = T at hc ⊢
  cases hc
  exact ⟨_, _, rfl⟩

def expectForall (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (r : DecidableExists fun t => E[Γ] ⊢ e : t) :
    DecidableExists fun AB : Expr ζ ℓ n × Expr ζ ℓ (n + 1) => E[Γ] ⊢ e : .forallE AB.1 AB.2 :=
  r.bind (fun h => ⟨_, h⟩) fun t ht => by
    have hs := fun A B => whnfType_forall (A := A) (B := B) hE hΓ ht
    have hw := whnfType_typed hE hΓ ht
    generalize whnfType hE hΓ t ht.regular = T at hw hs
    cases T with
    | forallE A B => exact .isTrue (A, B) hw
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he

end Metalean.Checker.Slow
