/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Fundamental
public import Metalean.Normalisation.Uniqueness

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A B : Expr ζ ℓ n}

structure Reification (E : Env ζ) (ℓ : Nat) where
  reify {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Form E ℓ n .normal
  normal : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A}, E[Γ] ⊢ ok →
    E[Γ] ⊢ a : A → E[Γ] ⊢ reify Γ a nf
  sound : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A}, E[Γ] ⊢ ok →
    E[Γ] ⊢ a : A → Represents Γ a A (reify Γ a)
  complete : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a b A}, E[Γ] ⊢ ok →
    E[Γ] ⊢ a ≡ b : A → reify Γ a = reify Γ b
  proof : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {p a}, E[Γ] ⊢ ok →
    E[Γ] ⊢ p : .prop → E[Γ] ⊢ a : p → reify Γ a = .proof (reify Γ p)
  sort : ∀ {n} {Γ : Ctx ζ ℓ 0 n} (u), E[Γ] ⊢ ok →
    reify Γ (.sort u) = .sort u
  forallE : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {A B}, E[Γ] ⊢ ok →
    E[Γ] ⊢ .forallE A B typ →
    reify Γ (.forallE A B) = .forallE (reify Γ A) (reify (Γ.snoc A) B)

namespace Reification

variable (R : Reification E ℓ)

theorem typeEq (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ A ≡ B typ) :
    R.reify Γ A = R.reify Γ B := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    exact R.complete hΓ h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem defeq_iff (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) (hb : E[Γ] ⊢ b : A) :
    E[Γ] ⊢ a ≡ b : A ↔ R.reify Γ a = R.reify Γ b := by
  refine ⟨R.complete hΓ, fun h => ?_⟩
  exact (R.sound hΓ ha).defeq hΓ (h.symm ▸ R.sound hΓ hb)

theorem typeEq_iff (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ A typ) (hb : E[Γ] ⊢ B typ) :
    E[Γ] ⊢ A ≡ B typ ↔ R.reify Γ A = R.reify Γ B := by
  refine ⟨R.typeEq hΓ, fun h => ?_⟩
  have ⟨_, ha⟩ := ha
  have ⟨_, hb⟩ := hb
  have h₁ := (R.sound hΓ ha).sound (.id hΓ)
  have h₂ := (R.sound hΓ hb).sound (.id hΓ)
  rw [h] at h₁
  exact (TypeEq.ofDefEq h₁).trans (.ofDefEq h₂.symm)

theorem idempotent (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    R.reify Γ ((R.reify Γ a).denote Γ) = R.reify Γ a :=
  R.complete hΓ ((R.sound hΓ ha).sound (.id hΓ)).symm

end Reification

noncomputable def reify (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) :
    Form E ℓ n .normal :=
  letI : Nonempty (Form E ℓ n .normal) := ⟨.sort .zero⟩
  Classical.epsilon fun x => ∃ A, E[Γ] ⊢ a ⇓ x : A

namespace Fundamental

variable (h : Fundamental E ℓ)
include h

theorem reify_eq {a' : Form E ℓ n .normal} (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a ⇓ a' : A) :
    reify E Γ a = a' := by
  let _ : Nonempty (Form E ℓ n .normal) := ⟨.sort .zero⟩
  have he : ∃ B, E[Γ] ⊢ a ⇓ reify E Γ a : B :=
    Classical.epsilon_spec (p := fun y => ∃ B, E[Γ] ⊢ a ⇓ y : B) ⟨a', A, ha⟩
  exact h.unique hΓ he.choose_spec ha

theorem computes (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ a ⇓ reify E Γ a : A := by
  have ⟨_, hx⟩ := h.total hΓ ha
  rw [h.reify_eq hΓ hx]
  exact hx

theorem complete (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A) :
    reify E Γ a = reify E Γ b :=
  h.eq_of_defeq hΓ he (h.computes hΓ he.left) (h.computes hΓ he.right)

noncomputable def reification (h : Fundamental E ℓ) : Reification E ℓ where
  reify := reify E
  normal := fun hΓ ha => (h.sound hΓ (h.computes hΓ ha)).2
  sound := fun hΓ ha => h.represents hΓ (h.computes hΓ ha)
  complete := h.complete
  proof := by
    intro n Γ p a hΓ hp ha
    have ⟨_, hx, hy⟩ := h.proof hΓ hp ha
    rw [h.reify_eq hΓ hx, h.reify_eq hΓ hy]
  sort := fun u hΓ => h.reify_eq hΓ (normal_sort _ _ u)
  forallE := by
    intro n Γ A B hΓ ht
    have ⟨_, ht⟩ := ht
    have ⟨_, _, _, _, hd, hc, he⟩ := forallE_inv (h.computes hΓ ht)
    rw [he, h.reify_eq hΓ hd, h.reify_eq (hΓ.snoc ⟨_, hd.typed⟩) hc]

end Fundamental

theorem fundamental (hE : EnvWF E) (ℓ : Nat) : Fundamental E ℓ := by
  refine ⟨(validity hE ℓ).total hE, ?_, fun hΓ he => Normalises.eq_of_defeq hE hΓ he⟩
  intro n Γ a A x hΓ ha
  exact ((ha.read hE).here hΓ).symm

noncomputable def normalisation (hE : EnvWF E) (ℓ : Nat) : Reification E ℓ :=
  (fundamental hE ℓ).reification

end Metalean.Normalisation
