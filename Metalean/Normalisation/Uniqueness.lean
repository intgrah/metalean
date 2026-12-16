/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Determinism
public import Metalean.NormalForm.Normal
public import Metalean.Normalisation.World

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A B C : Expr ζ ℓ n} {u v : Level ℓ} {x y : Form E ℓ n .normal}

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

structure Fundamental (E : Env ζ) (ℓ : Nat) : Prop where
  total : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A}, E[Γ] ⊢ ok →
    E[Γ] ⊢ a : A → ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A
  sound : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A x}, E[Γ] ⊢ ok →
    E[Γ] ⊢ a ⇓ x : A → Represents Γ a A x ∧ E[Γ] ⊢ x nf
  eq_of_defeq : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a b A B x y}, E[Γ] ⊢ ok →
    E[Γ] ⊢ a ≡ b : A → E[Γ] ⊢ a ⇓ x : A → E[Γ] ⊢ b ⇓ y : B → x = y

namespace Fundamental

variable (h : Fundamental E ℓ)
include h

theorem commonAt {u : Level ℓ} (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A)
    (ht : E[Γ] ⊢ A ≡ B : .sort u) :
    ∃ x : Form E ℓ n .normal, (E[Γ] ⊢ a ⇓ x : A) ∧ E[Γ] ⊢ b ⇓ x : B := by
  have ⟨_, ha⟩ := h.total hΓ he.left
  have ⟨_, hb⟩ := h.total hΓ (.defeqDF ht he.right)
  obtain rfl := h.eq_of_defeq hΓ he ha hb
  exact ⟨_, ha, hb⟩

theorem common (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A) :
    ∃ x : Form E ℓ n .normal, (E[Γ] ⊢ a ⇓ x : A) ∧ E[Γ] ⊢ b ⇓ x : A := by
  have ⟨_, ht⟩ := he.regular
  exact h.commonAt hΓ he ht

theorem proof {p : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok) (hp : E[Γ] ⊢ p : .prop) (ha : E[Γ] ⊢ a : p) :
    ∃ x, (E[Γ] ⊢ p ⇓ x : .prop) ∧ (E[Γ] ⊢ a ⇓ .proof x : p) := by
  have ⟨_, ht⟩ := h.total hΓ hp
  exact ⟨_, ht, .of_proof ha ht⟩

theorem types (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ A ≡ B typ) :
    ∃ u, ∃ A' : Form E ℓ n .normal, TypeNorm Γ A B u A' := by
  induction ht using Relation.TransGen.trans_induction_on with
  | single ht =>
    have ⟨_, ht⟩ := ht
    have ⟨_, ha, hb⟩ := h.common hΓ ht
    exact ⟨_, _, ha, hb⟩
  | trans _ _ ih₁ ih₂ =>
    have ⟨_, _, h₁⟩ := ih₁
    have ⟨_, _, h₂⟩ := ih₂
    exact ⟨_, _, h₁.trans h₂⟩

theorem coherent : Coherent E ℓ := by
  constructor
  intro n Γ A B x y u v hΓ ht hx hy
  have ⟨_, _, ha, hb⟩ := h.types hΓ ht
  obtain rfl := hx.level_unique ha
  obtain rfl := hy.level_unique hb
  exact (hx.unique ha).trans (hb.unique hy)

theorem represents {a' : Form E ℓ n .normal} (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a ⇓ a' : A) :
    Represents Γ a A a' :=
  (h.sound hΓ ha).1

theorem compareFamilies {A₁ A₂ : Expr ζ ℓ n} {B₁ B₂ : Expr ζ ℓ (n + 1)}
    {d : Form E ℓ n .normal} {c : Form E ℓ (n + 1) .normal} {u₁ u₂ v₁ v₂ : Level ℓ}
    (hΓ : E[Γ] ⊢ ok) (hd₁ : E[Γ] ⊢ A₁ ⇓ d : .sort u₁) (hd₂ : E[Γ] ⊢ A₂ ⇓ d : .sort u₂)
    (hc₁ : E[Γ.snoc A₁] ⊢ B₁ ⇓ c : .sort v₁) (hc₂ : E[Γ.snoc A₂] ⊢ B₂ ⇓ c : .sort v₂) :
    E[Γ] ⊢ A₁ ≡ A₂ typ ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ := by
  have he := (TypeEq.ofDefEq ((h.represents hΓ hd₁).sound (.id hΓ))).trans
    (.ofDefEq ((h.represents hΓ hd₂).sound (.id hΓ)).symm)
  have hσ := Extension.snocConv hΓ he.symm
  have h₁ := (h.represents hσ.target hc₁).sound (.id hσ.target)
  have h₂ := (h.represents (.snoc hΓ he.right) hc₂).sound hσ.typed
  exact ⟨he, (TypeEq.ofDefEq h₁).trans (.ofDefEq h₂.symm)⟩

theorem convert {x : Form E ℓ n .normal} (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ) :
    E[Γ] ⊢ a ⇓ x : A →
    E[Γ] ⊢ a ⇓ x : B := by
  intro ha
  have ⟨_, hb⟩ := h.total hΓ (he.conv ha.typed)
  rw [h.eq_of_defeq hΓ ha.typed ha hb]
  exact hb

theorem unique {a₁ a₂ : Form E ℓ n .normal} (hΓ : E[Γ] ⊢ ok)
    (h₁ : E[Γ] ⊢ a ⇓ a₁ : A) (h₂ : E[Γ] ⊢ a ⇓ a₂ : B) : a₁ = a₂ :=
  h.eq_of_defeq hΓ h₁.typed h₁ h₂

end Fundamental

end Metalean.Normalisation
