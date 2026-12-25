/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax
public import Metalean.Typing.Env.Defs

import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {k : Kind} {a b A B : Expr ζ ℓ n} {x : Form E ℓ n k} {d : Nf E ℓ n}

/--
The denotation of `x` is definitionally equal to `a` at `A` in every context that
admits the identity substitution into `Γ`.
-/
structure Represents (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) (x : Form E ℓ n k) : Prop where
  sound : ∀ {Δ : Ctx ζ ℓ 0 n}, E[Δ] ⊢ Subst.id ⊣ Γ → E[Δ] ⊢ a ≡ x.denote Δ : A

namespace Represents

theorem defeq (hΓ : E[Γ] ⊢ ok) (ha : Represents Γ a A x) (hb : Represents Γ b A x) :
    E[Γ] ⊢ a ≡ b : A :=
  (ha.sound (.id hΓ)).trans (hb.sound (.id hΓ)).symm

theorem defeqAt (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ha : Represents Γ a A x) (hb : Represents Γ b B x) :
    E[Γ] ⊢ a ≡ b : A :=
  have he := ha.sound (.id hΓ)
  he.trans ((hb.sound (.id hΓ)).symm.retype hE hΓ he.right)

theorem conv (ht : E[Γ] ⊢ A ≡ B typ) (ha : Represents Γ a A x) :
    Represents Γ a B x := by
  refine ⟨fun hσ => ?_⟩
  have h := ht.substitution hσ
  simp only [Expr.subst_id] at h
  exact h.conv (ha.sound hσ)

theorem expand (h : E[Γ] ⊢ a ≡ b : A) (hb : Represents Γ b A x) :
    Represents Γ a A x := by
  refine ⟨fun hσ => ?_⟩
  have he := h.substitution hσ
  simp only [Expr.subst_id] at he
  exact he.trans (hb.sound hσ)

theorem proof (hp : Represents Γ A .prop d) (ha : E[Γ] ⊢ a : A) :
    Represents Γ a A d.proof := by
  refine ⟨fun {Δ} hσ => ?_⟩
  have he : E[Δ] ⊢ a : A := by simpa using ha.substitution hσ
  have h := hp.sound hσ
  have hw : E[Δ] ⊢ witness E Δ (d.denote Δ) : d.denote Δ :=
    Classical.epsilon_spec (p := fun t => E[Δ] ⊢ t : d.denote Δ) ⟨a, .defeqDF h he⟩
  exact .proofIrrel h.left he (.defeqDF h.symm hw)

end Represents

end Metalean.Normalisation
