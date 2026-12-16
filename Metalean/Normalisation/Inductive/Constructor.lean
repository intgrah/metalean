/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Model.AccessibleIntro
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

variable (hE : EnvWF E)
include hE

theorem Computable.ctor {Γ : Ctx ζ ℓ 0 n} (hi : IndFormation E ℓ η)
    (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊩ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (hj : ∀ i, let D := (E.get η).block
      let is := (D.ctors s c).targetIndex ls ps fs
      E[Γ] ⊩ is i : D.indexType ls s ps is i) :
    E[Γ] ⊩ .ctor η s c ls ps fs rs :
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) := by
  have hI := (hE.entryWF η).block
  choose ps' hp' using fun p => (hp p).reify hE hΓ
  choose is' hj' using fun i => (hj i).reify hE hΓ
  have ht := normal_ind (η := η) (s := s) (ls := ls) hp' hj'
  have he := Defeq.ctor_congr (η := η) (s := s) (c := c) (ls := ls) hI
    (fun p => (hp p).typed) (fun f => (hf f).typed) (fun r => (hr r).typed)
  by_cases hz : (E.get η).block.level{ls} = .zero
  · rw [hz] at ht
    exact .intro (Reducible.proof ht) ⟨he, trivial⟩
  exact .intro (hi.form hΓ hz hp hp' ht) ⟨he, hi.ctor hE hz hp' (.ofOrdinary _ hΓ hp hf) hr⟩

theorem Valid.ctor (hc : IndFormation E ℓ η)
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊨ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊨ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (hj : ∀ i, let D := (E.get η).block
      let is := (D.ctors s c).targetIndex ls ps fs
      E[Γ] ⊨ is i : D.indexType ls s ps is i) :
    E[Γ] ⊨ .ctor η s c ls ps fs rs :
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) := by
  constructor
  intro m Δ σ w
  have ep := fun p => (hp p).subst w
  have ef := fun f => (hf f).subst w
  have er := fun r => (hr r).subst w
  have ej := fun i => (hj i).subst w
  simp only [Inductive.paramType_subst, Ctor.ordinaryFieldExpr_subst,
    Ctor.recursiveFieldExpr_subst, Inductive.indexType_subst, Expr.subst, Ctor.targetIndex_subst]
    at ep ef er ej ⊢
  exact .ctor hE hc w.target ep ef er ej

end Metalean.Normalisation
