/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Structure
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {a A : Expr ζ ℓ n} {z : Form E ℓ n .neutral}

variable (he : Earlier ℓ pre) (h₀ : EnvWF E₀) (η : Head ζ₀ (.inductive ι))
  (h : (E.get (η.map pre.sigs)).block.IsStructure s c)
  (hz : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero)
  (hΓ : E[Γ] ⊢ ok)
  (hp : ∀ p, E[Γ] ⊩ ps p : (E.get (η.map pre.sigs)).block.paramType ls ps p)

include he h₀ hΓ hp

theorem Earlier.projections
    (proj : ∀ f, let t := h.projType (η.map pre.sigs) ls ps f a
      E[Γ] ⊩ t : .sort (((E.get (η.map pre.sigs)).block.ctors s c).ordinary f).level{ls} →
      E[Γ] ⊩ h.projTerm (η.map pre.sigs) ls ps f a : t)
    (f : Fin (ι.ctors s c).nfields) :
    E[Γ] ⊩ h.projTerm (η.map pre.sigs) ls ps f a : h.projType (η.map pre.sigs) ls ps f a := by
  rw [h.projType_eq]
  induction f using WellFoundedLT.induction with
  | ind f ih =>
    have ht := he.fieldTypeAt h₀ η hΓ hp f ih
    dsimp only at ht
    rw [← h.projType_eq] at ht ⊢
    exact proj f ht

include hz in
theorem Earlier.reflectRecord (hE : EnvWF E)
    (hp' : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    {is : Fin (ι.nindices s) → Form E ℓ n .normal}
    (ht : E[Γ] ⊢ A ⇓ .ind (η.map pre.sigs) s ls ps' is : .sort (E.get (η.map pre.sigs)).block.level{ls})
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    ∀ f, E[Γ] ⊩ h.projTerm (η.map pre.sigs) ls ps f a : h.projType (η.map pre.sigs) ls ps f a := by
  obtain rfl := h.indices_eq is
  have hi := normal_ind (is := h.indices) (is' := h.indices) hp' h.no_indices.elim
  have heq := TypeEq.ofDefEq (ht.defeq hE hΓ hi)
  exact he.projections h₀ η h hΓ hp fun f ht' =>
    (ht'.decode hE hΓ).reflect hE hΓ (ha.projection h hE hΓ hz f hp' heq)

end Metalean.Normalisation
