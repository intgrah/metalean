/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.ConstructorRecursor
public import Metalean.Normalisation.Inductive.RecursiveCase
import Metalean.Typing.Inductive
import Metalean.Typing.Env
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {ls : Fin ι.nlevels → Level ℓ} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)}
  {ps qs : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem NeutralTerms.not_ctor {η : Head ζ (.inductive ι)} {b : Expr ζ ℓ n}
    (h : NeutralTerms E Γ b)
    (hb : E[Γ] ⊢ b ↠ .ctor η s c ls ps fs rs) : False := by
  have .intro hb' hx := h
  cases hb'.unique hb
  cases hx.whne

theorem Heads.ctorForm {η : Head ζ (.inductive ι)} {A a : Expr ζ ℓ n}
    {y : Form E ℓ n .normal} {ps' : Fin ι.nparams → Form E ℓ n .normal}
    {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hs : ∀ j, ¬(E.get η).block.IsStructure s j)
    (ht : E[Γ] ⊢ A ⇓ .ind η s ls ps' is' : .sort (E.get η).block.level{ls})
    (ha : E[Γ] ⊢ a ⇓ y : A) (hh : E[Γ] ⊢ a ↠ .ctor η s c ls qs fs rs) :
    let D := (E.get η).block
    let C := D.ctors s c
    ∃ qs' fs' rs', y = .ctor η s c ls qs' fs' rs' ∧
      (∀ p, E[Γ] ⊢ qs p ⇓ qs' p : D.paramType ls qs p) ∧
      (∀ f, E[Γ] ⊢ fs f ⇓ fs' f : C.ordinaryFieldExpr ls qs fs f) ∧
      ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : C.recursiveFieldExpr η ls qs fs r := by
  have ⟨_, hc, _, hy⟩ := hh.canonical hz ht ha
  cases hc
  cases hy with
  | ctor _ _ _ hp hf hr => exact ⟨_, _, _, rfl, hp, hf, hr⟩
  | eta h => exact (hs _ h).elim
  | ne _ _ _ hn => cases hn

theorem Computable.ctorRecursive {η : Head ζ (.inductive ι)} (hE : EnvWF E)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ qs p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, let A := ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f
      E[Γ] ⊩ fs f : A)
    (ha : E[Γ] ⊩ .ctor η s c ls qs fs rs : .ind η s ls ps is)
    (r : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r := by
  have hI := (hE.entryWF η).block
  have ⟨_, _, hr⟩ := ha.typed.ctor_typed hE
  have ⟨_, ht⟩ := (hI.ctors s c).recursiveFieldExpr_congr hI.params rfl r hp
    (fun f => (hf f).typed)
  exact .defeqDF ht.symm (hr r)

end Metalean.Normalisation
