/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure

import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Inductive.IsStructure

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {I : Inductive ζ ι}
  (h : I.IsStructure E s c) (a : IndArgs ζ ℓ n ι) (σ : Subst ζ ℓ n m)

theorem projectionCases_subst
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields))
    (t : Fin ι.nsorts) (d : Fin (ι.nctors t)) :
    (h.projectionCases a x t d).subst σ =
      h.projectionCases (a.subst σ) (x.subst ((ι.ctors s c).liftCaseSubst σ)) t d := by
  obtain rfl := h.sort_unique t
  obtain rfl := h.ctor_unique d
  let C := I.ctors t d
  have h₁ := C.ordinaryFieldTele_subst a.levels a.params σ
  have h₂ :
      (Lifting.tele (fun j => ((C.recursive j){a.levels}.subst (a.params.liftN _)).skip E
        (a.subst (Subst.wkN _)))).substN (σ.liftN _) (2 * (ι.ctors t d).nrecFields) =
        Lifting.tele (fun j => ((C.recursive j){a.levels}.subst ((a.subst σ).params.liftN _)).skip E
          ((a.subst σ).subst (Subst.wkN _))) := by
    simp only [Lifting.tele_subst, RecField.skip_subst, RecField.subst_subst,
      Subst.liftN_comp, IndArgs.subst_subst, Subst.wkN_comp_liftN]
    rfl
  exact (Ctx.Lifts.append (.substN h₁) (.substN h₂)).lam x

@[simp] theorem projection_subst (u : Level ℓ) (type : Expr ζ ℓ (n + 1))
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    (h.projection a u type x).subst σ =
      h.projection (a.subst σ) u (type.subst σ.lift) (x.subst ((ι.ctors s c).liftCaseSubst σ)) := by
  have hi : Subst.comp (h.indices : Subst ζ ℓ (ι.nindices s) n) σ = h.indices :=
    funext h.no_indices.elim
  simp [projection, Eliminator.subst, projectionCases_subst, hi]
  exact ⟨rfl, rfl⟩

theorem projectionCases_self
    (h : (E.get a.head).block.IsStructure E s c) (u : Level ℓ) (type : Expr ζ ℓ (n + 1))
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    h.projectionCases a x s c = ((h.projection a u type x).caseTele E s c).lam x := by
  simp only [projectionCases, Eliminator.caseTele, projection]
  congr 3
  funext j
  exact (RecField.interpret_skip E ((h.projection a u type x).subst (Subst.wkN _))
    (a.recField E s c j)).symm

theorem projType_eq (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    h.projType a f maj =
      (I.ctors s c).ordinaryFieldExpr a.levels a.params (fun j => h.projTerm a j maj) f :=
  rfl

@[simp] theorem projTerm_subst (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    (h.projTerm a f maj).subst σ = h.projTerm (a.subst σ) f (maj.subst σ) := by
  induction f using Fin.strong_induction_on generalizing n m with
  | ind f ih =>
    have hi : Subst.comp (h.indices : Subst ζ ℓ (ι.nindices s) n) σ = h.indices :=
      funext h.no_indices.elim
    have ht : (h.projType (a.subst Subst.wk) f (.var (Fin.last n))).subst σ.lift =
        h.projType ((a.subst σ).subst Subst.wk) f (.var (Fin.last m)) := by
      simp only [projType, Ctor.ordinaryFieldExpr, Ctor.fieldType_subst]
      have ha := congrArg a.subst (Subst.wk_comp_lift σ)
      simp only [← IndArgs.subst_subst] at ha
      congr 1
      · exact congrArg IndArgs.params ha
      · funext j
        change (h.projTerm _ _ _).subst σ.lift = _
        rw [ih _ (Fin.lt_def.mpr j.isLt) (a.subst Subst.wk) σ.lift,
          ha, Expr.subst, Subst.lift_last]
    have hx := congrFun (Expr.boundVars_subst σ (ι.ctors s c).nfields (2 * (ι.ctors s c).nrecFields)) f
    rw [projTerm_eq_recr, Eliminator.apply_subst, projection_subst, projTerm_eq_recr, ht, hi]
    exact congrArg (fun x => (h.projection (a.subst σ) ((I.ctors s c).ordinary f).level{a.levels}
      (h.projType ((a.subst σ).subst Subst.wk) f (.var (Fin.last m))) x).apply s h.indices
      (maj.subst σ)) hx

@[simp] theorem projType_subst (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    (h.projType a f maj).subst σ = h.projType (a.subst σ) f (maj.subst σ) := by
  rw [projType, Ctor.ordinaryFieldExpr_subst, projType]
  congr 1
  exact funext fun j => h.projTerm_subst a σ j maj

@[simp] theorem projRecursiveType_subst (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) :
    (h.projRecursiveType a j maj).subst σ = h.projRecursiveType (a.subst σ) j (maj.subst σ) := by
  rw [projRecursiveType, Ctor.recursiveFieldExpr_subst, projRecursiveType]
  congr 1
  exact funext fun f => h.projTerm_subst a σ f maj

@[simp] theorem projRecursive_subst (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) :
    (h.projRecursive a j maj).subst σ = h.projRecursive (a.subst σ) j (maj.subst σ) := by
  have hi : Subst.comp (h.indices : Subst ζ ℓ (ι.nindices s) n) σ = h.indices :=
    funext h.no_indices.elim
  have hx : (((ι.ctors s c).caseRecursive j : Expr ζ ℓ
      (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields))).subst ((ι.ctors s c).liftCaseSubst σ) =
      (ι.ctors s c).caseRecursive j := Subst.liftN_var _ _
  simp only [projRecursive, Eliminator.apply_subst, projection_subst, projRecursiveType_subst,
    IndArgs.subst_subst, Subst.wk_comp_lift, Expr.subst, Subst.lift_last, hi, hx]
  rfl

@[simp] theorem rebuildTerm_subst (maj : Expr ζ ℓ n) :
    (h.rebuildTerm a maj).subst σ = h.rebuildTerm (a.subst σ) (maj.subst σ) := by
  rw [rebuildTerm, IndArgs.ctor_subst, rebuildTerm]
  exact congr((a.subst σ).ctor s c $(funext fun f => h.projTerm_subst a σ f maj)
    $(funext fun j => h.projRecursive_subst a σ j maj))

theorem motiveType_self (F : Eliminator ζ ℓ n ι) :
    F.motiveType s E = .forallE (F.args.ind s h.indices) (.sort F.level) := by
  have hn := Fin.eq_zero_of_isEmpty h.no_indices
  have ha : F.args.subst (Subst.wkN (ι.nindices s)) ≍ F.args := by
    generalize ι.nindices s = k at hn ⊢
    subst k
    rw [show (Subst.wkN 0 : Subst ζ ℓ n n) = Subst.id from rfl, IndArgs.subst_id]
  have hi :
      (Expr.boundVars n (ι.nindices s) 0 : Subst ζ ℓ (ι.nindices s) (n + ι.nindices s)) ≍
        (h.indices : Subst ζ ℓ (ι.nindices s) n) :=
    Function.hfunext rfl fun j => h.no_indices.elim j
  have hm : (F.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars n _ 0) ≍
      F.args.ind s h.indices :=
    congr(IndArgs.ind (n := $(by omega)) $ha $rfl $hi)
  have hz : (.sort F.level : Expr ζ ℓ (n + ι.nindices s + 1)) ≍
      (.sort F.level : Expr ζ ℓ (n + 1)) := congr(Expr.sort (n := $(by omega)) $rfl)
  have hΔ := ((E.get F.args.head).block.indexTele F.args.levels s F.args.params).heq_nil (by omega)
  have hb :
      Expr.forallE ((F.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars n _ 0)) (.sort F.level) ≍
        Expr.forallE (F.args.ind s h.indices) (.sort F.level) :=
    congr(Expr.forallE (n := $(by omega)) $hm $hz)
  exact eq_of_heq (show F.motiveType s E ≍ Ctx.pi (.forallE (F.args.ind s h.indices) (.sort F.level)) .nil from
    congr(Ctx.pi (n := $(by omega)) $hb $hΔ))

end Metalean.Inductive.IsStructure
