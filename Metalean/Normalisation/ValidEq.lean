/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Quotient

import Metalean.Typing.Inductive
import Metalean.Typing.Quot
import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}

structure ValidEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a b A : Expr ζ ℓ n) : Prop where
  defeq : E[Γ] ⊢ a ≡ b : A
  left : E[Γ] ⊨ a : A
  right : E[Γ] ⊨ b : A

variable {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} {u : Level ℓ}
  {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ τ : Subst ζ ℓ m n}

variable (hE : EnvWF E)
include hE

theorem ValidEq.of_valid (he : E[Γ] ⊢ a ≡ b : A) (ha : E[Γ] ⊨ a : A) (hb : E[Γ] ⊨ b : B) :
    ValidEq E Γ a b A := by
  refine ⟨he, ha, ⟨fun w => ?_⟩⟩
  have .intro hr _ := ha.subst w
  exact (hb.subst w).conv hE w.target (.universe hr) (he.right.substitution w.typed)

theorem ValidEq.rightAt (h : ValidEq E Γ a b A) (ht : E[Γ] ⊨ B : .sort u)
    (he : E[Γ] ⊢ A ≡ B : .sort u) : E[Γ] ⊨ b : B :=
  h.right.conv hE ht (.defeqDF he h.defeq.right)

theorem ValidEq.conv (h : ValidEq E Γ a b A) (ht : ValidEq E Γ A B (.sort u)) :
    E[Γ] ⊨ b : B :=
  h.rightAt hE ht.right ht.defeq

theorem ValidEq.rel (h : ValidEq E Γ a b (Quot.relType A)) (ht : ValidEq E Γ A B (.sort u)) :
    E[Γ] ⊨ b : Quot.relType B :=
  h.rightAt hE (ht.right.relType hE) (Quot.relType_congr ht.defeq)

theorem ValidSubst.of_eq (hΔ : E[Δ] ⊨ ok)
    (h : ∀ i, ValidEq E Γ (σ i) (τ i) ((Δ.get i).subst σ)) :
    ValidSubst E Δ Γ σ ∧ ValidSubst E Δ Γ τ := by
  have he : E[Γ] ⊢ σ ≡ τ ⊣ Δ := fun i => (h i).defeq
  refine ⟨.of_valid (fun i => (h i).left), ⟨fun w => hΔ.relatedOfTypes w.target ?_⟩⟩
  intro i u ht
  have hb := ((he.symm (hΔ.identity hE).target).left i).substitution w.typed
  rw [Expr.subst_subst] at hb
  exact ((h i).right.subst w).conv hE w.target ht hb

variable {ι : IndSig} {D : Inductive ζ ι} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem ValidEq.params (hΔ : E[D.params{ls}] ⊨ ok)
    (hp : ∀ p, ValidEq E Γ (ps₁ p) (ps₂ p) (D.paramType ls ps₁ p)) :
    ∀ p, E[Γ] ⊨ ps₂ p : D.paramType ls ps₂ p := by
  have ⟨_, w⟩ := ValidSubst.of_eq hE hΔ ((D.forall_paramSubst ls (ValidEq E Γ)).mpr hp)
  exact (D.forall_paramSubst ls (ps₂ := ps₂) (fun a _ => Valid E Γ a)).mp
    (fun p => (Valid.var p).substitution w)

theorem ValidEq.args (hΔ : E[(D.argTele s){ls}] ⊨ ok)
    (hp : ∀ p, ValidEq E Γ (ps₁ p) (ps₂ p) (D.paramType ls ps₁ p))
    (hi : ∀ i, ValidEq E Γ (is₁ i) (is₂ i) (D.indexType ls s ps₁ is₁ i)) :
    (∀ p, E[Γ] ⊨ ps₂ p : D.paramType ls ps₂ p) ∧
    ∀ i, E[Γ] ⊨ is₂ i : D.indexType ls s ps₂ is₂ i := by
  have ⟨_, w⟩ := ValidSubst.of_eq hE hΔ ((D.forall_argSubst ls (ValidEq E Γ)).mpr ⟨hp, hi⟩)
  exact (D.forall_argSubst ls (ps₂ := ps₂) (is₂ := is₂) (fun a _ => Valid E Γ a)).mp
    (fun j => (Valid.var j).substitution w)

end Metalean.Normalisation
