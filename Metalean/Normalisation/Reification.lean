/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Fundamental

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A B : Expr ζ ℓ n}

/--
Reification assigns a normal form representing each well-typed term in a well-formed
context. Definitionally equal terms at a common type receive the same normal form.
-/
structure Reification (E : Env ζ) (ℓ : Nat) where
  reify {n : Nat} (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : Nf E ℓ n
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
    Nf E ℓ n :=
  letI : Nonempty (Nf E ℓ n) := ⟨.sort .zero⟩
  Classical.epsilon fun x => ∃ A, E[Γ] ⊢ a ⇓ x : A

theorem Normalises.reify_eq {x : Nf E ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a ⇓ x : A) : reify E Γ a = x :=
  have : Nonempty (Nf E ℓ n) := ⟨.sort .zero⟩
  have he : ∃ B, E[Γ] ⊢ a ⇓ reify E Γ a : B :=
    Classical.epsilon_spec (p := fun y => ∃ B, E[Γ] ⊢ a ⇓ y : B) ⟨x, A, ha⟩
  Normalises.eq_of_defeq hE hΓ he.choose_spec.typed he.choose_spec ha

theorem computes (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ a ⇓ reify E Γ a : A := by
  have ⟨_, hx⟩ := Normalisation.normalisation hE hΓ ha
  rw [hx.reify_eq hE hΓ]
  exact hx

noncomputable def reification (hE : EnvWF E) (ℓ : Nat) : Reification E ℓ where
  reify := reify E
  normal hΓ ha := (((computes hE hΓ ha).read hE).here hΓ).1
  sound hΓ ha := (computes hE hΓ ha).represents hE hΓ
  complete hΓ he := Normalises.eq_of_defeq hE hΓ he (computes hE hΓ he.left)
    (computes hE hΓ he.right)
  proof hΓ hp ha := (Normalises.of_proof ha (computes hE hΓ hp)).reify_eq hE hΓ
  sort u hΓ := (normal_sort _ _ u).reify_eq hE hΓ
  forallE {n} Γ A B hΓ ht := by
    have ⟨_, ht⟩ := ht
    have ⟨_, _, _, _, hd, hc, he⟩ := forallE_inv (computes hE hΓ ht)
    rw [he, hd.reify_eq hE hΓ, hc.reify_eq hE (hΓ.snoc ⟨_, hd.typed⟩)]

end Metalean.Normalisation
