/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Substitution

/-! # Semantic models for constructors -/

@[expose] public section

universe u

namespace Metalean

open ZFSet

namespace StrongInductiveModel

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel.{u} E₁ I ls)
  {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {η : Head ζ₂ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
  {n : Nat} {γ : Slots n} {ps : Slots ι.nparams} {values : Slots (ι.ctors s c).nfields}
  {σ : Subst ζ₂ 0 (ι.nparams + (ι.ctors s c).nfields) n}
  (hδ : model.atoms[![]] ⊨ Fin.append ps values :
    (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls}))
  (hσ : (ε₂[γ]⟦σ ·⟧) = Fin.append ps values)

include hatoms hδ hσ in
theorem denote_foldRec (f : Fin (ι.ctors s c).nrecFields)
    (K : {n : Nat} → Expr ζ₂ 0 n → Expr ζ₂ 0 (n + 1) → Expr ζ₂ 0 n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε₂[γ]⟦K t e⟧ = F ε₂[γ]⟦t⟧ (fun x => ε₂[γ.snoc x]⟦e⟧))
    {e : Expr ζ₂ 0 (n + (ι.ctors s c).recursiveArity f)}
    {leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet}
    (he : ∀ xs, (∀ i,
        ε₂[Fin.append γ xs]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedIndices ls σ i⟧ =
        model.atoms[Fin.append (Fin.append ps values) xs]⟦(((I.ctors s c).recursive f).indices i){ls}⟧) →
      ε₂[Fin.append γ xs]⟦e⟧ = leaf (model.index s c f (Fin.append ps values) xs) xs) :
    ε₂[γ]⟦Tele.foldr K e ((((I.ctors s c).recursive f).map pre.sigs).instantiatedTelescope ls σ)⟧ =
      model.foldRec s c f (Fin.append ps values) F leaf := by
  refine Ctx.denotes_fold_subst ((I.ctors s c).recursive f).tele ls hatoms K F hK
    σ γ _ hδ hσ (e := e) fun xs => he xs fun i => ?_
  rw [RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ]
  simp only [RecField.map]
  rw [← Expr.map_instL]
  exact Expr.denote_map pre.sigs hatoms _ _

include hatoms hδ hσ in
theorem type_denotes (f : Fin (ι.ctors s c).nrecFields)
    (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.block vps ⟨s, vis⟩) :
    ε₂[γ]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedType η ls
      (fun p => σ (p.castAdd (ι.ctors s c).nfields)) σ⟧ =
    model.foldRec s c f (Fin.append ps values) Aczel.pi (fun key _ => model.block ps key) := by
  unfold RecField.instantiatedType Ctx.pi
  apply model.denote_foldRec pre hatoms hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
  intro xs his
  have hp (p : Fin ι.nparams) : ε₂[γ]⟦σ (p.castAdd (ι.ctors s c).nfields)⟧ = ps p :=
    (congrFun hσ _).trans (Fin.append_left ps values p)
  simp [Expr.denote, hp, hsorts, his, index, -Expr.denote_instL]

end StrongInductiveModel

end Metalean
