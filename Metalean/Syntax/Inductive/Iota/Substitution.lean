/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n m k : Nat} {ι : IndSig}

namespace Lifting

theorem tele_const (ts : Fin k → Expr ζ ℓ n) (us : Fin k → Level ℓ) :
    tele (fun i => const (ts i) (us i)) = Ctx.ofTypes (Fin.interleave ts ts) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw (t : Expr ζ ℓ n) : t.subst (Subst.wkN (2 * k)) = t.wkN (2 * k) :=
      (Expr.wkN_eq_subst t (2 * k)).symm
    change ((tele fun i => const (Fin.init ts i) (Fin.init us i)).snoc
      ((ts (Fin.last k)).subst (Subst.wkN (2 * k)))).snoc
      ((ts (Fin.last k)).wk.subst (Subst.wkN (2 * k)).lift) = _
    rw [ih (Fin.init ts) (Fin.init us), Fin.interleave_succ]
    simp [Ctx.ofTypes, Expr.wkN, hw]

theorem tele_proj_field (as : Fin k → Lifting ζ ℓ m) (j : Fin k) :
    (tele as).proj ⟨2 * j.val, by omega⟩ =
      ((as j).subst (Subst.wkN (2 * j.val))).type := by
  induction j using Fin.lastInduction with
  | last k =>
    change Ctx.proj (Fin.last (2 * k)).castSucc (tele as) = _
    simp [tele]
  | @cast k j ih =>
    let i : Fin (2 * k) := ⟨2 * j.val, by omega⟩
    change Ctx.proj i.castSucc.castSucc (tele as) = _
    simp only [tele, Ctx.proj_castSucc]
    exact ih fun j => as j.castSucc

theorem tele_proj_hyp (as : Fin k → Lifting ζ ℓ m) (j : Fin k) :
    (tele as).proj ⟨2 * j.val + 1, by omega⟩ =
      ((as j).subst (Subst.wkN (2 * j.val))).predicate := by
  induction j using Fin.lastInduction with
  | last k =>
    change Ctx.proj (Fin.last (2 * k + 1)) (tele as) = _
    simp [tele]
  | @cast k j ih =>
    let i : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
    change Ctx.proj i.castSucc.castSucc (tele as) = _
    simp only [tele, Ctx.proj_castSucc]
    exact ih fun j => as j.castSucc

theorem get_subst_ambient (Γ : Ctx ζ ℓ 0 m) (as : Fin k → Lifting ζ ℓ m)
    (σ : Subst ζ ℓ m n) (xs ihs : Subst ζ ℓ k n) (v : Var m) :
    (Ctx.get (v.castAdd (2 * k)) (Γ ++ tele as)).subst (Fin.append σ (Fin.interleave xs ihs)) =
      (Γ.get v).subst σ := by
  simp

theorem get_subst_field (Γ : Ctx ζ ℓ 0 m) (as : Fin k → Lifting ζ ℓ m)
    (σ : Subst ζ ℓ m n) (xs ihs : Subst ζ ℓ k n) (j : Fin k) :
    (Ctx.get (Fin.natAdd m (⟨2 * j.val, by omega⟩ : Fin (2 * k))) (Γ ++ tele as)).subst
      (Fin.append σ (Fin.interleave xs ihs)) =
      ((as j).subst σ).type := by
  rw [Ctx.get_subst_append_right, tele_proj_field]
  simp only [subst, Expr.subst_subst]
  congr 1
  funext v
  simp [Subst.comp, Subst.wkN]

theorem get_subst_hyp (Γ : Ctx ζ ℓ 0 m) (as : Fin k → Lifting ζ ℓ m)
    (σ : Subst ζ ℓ m n) (xs ihs : Subst ζ ℓ k n) (j : Fin k) :
    (Ctx.get (Fin.natAdd m (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k))) (Γ ++ tele as)).subst
      (Fin.append σ (Fin.interleave xs ihs)) =
      ((as j).subst σ).predicate.inst (xs j) := by
  rw [Ctx.get_subst_append_right, tele_proj_hyp]
  simp only [subst, Expr.subst_subst, Expr.inst_subst_lift]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp only [Subst.extend_last, Subst.comp, Subst.lift_last, Expr.subst]
    change Fin.append σ _ (Fin.natAdd m (Fin.last (2 * j.val))) = xs j
    rw [Fin.append_right]
    exact Fin.interleave_left xs ihs j
  | cast v =>
    simp [Subst.comp, Subst.wkN, Fin.castSucc_castAdd]

end Lifting

namespace Eliminator

variable {E : Env ζ} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {Γ : Ctx ζ ℓ 0 n}

local notation "χ" => ι.ctors s c

theorem field_subst_type (fs : Subst ζ ℓ (χ).nfields n) (j : Fin (χ).nrecFields) :
    ((F.field E s c j).subst (Fin.append Subst.id fs)).type =
      ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j := by
  unfold field Lifting.subst
  rw [RecField.interpret_type, RecField.type_subst]
  unfold IndArgs.recField Ctor.recursiveFieldExpr RecField.instantiatedType
  simp [Eliminator.subst]

theorem forall_caseSubst
    {fs : Subst ζ ℓ (χ).nfields n} {xs ihs : Subst ζ ℓ (χ).nrecFields n}
    {motive : Var (n + (χ).nfields + 2 * (χ).nrecFields) → Expr ζ ℓ n → Expr ζ ℓ n → Prop}
    (hΓ : ∀ v, motive ((v.castAdd (χ).nfields).castAdd (2 * (χ).nrecFields))
      (.var v) (Γ.get v))
    (hfs : ∀ f, motive ((f.natAdd n).castAdd (2 * (χ).nrecFields)) (fs f)
      (((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f))
    (hxs : ∀ j, motive (Fin.natAdd (n + (χ).nfields) (⟨2 * j.val, by omega⟩ : Fin (2 * (χ).nrecFields)))
      (xs j) (((F.field E s c j).subst (Fin.append Subst.id fs)).type))
    (hihs : ∀ j, motive
      (Fin.natAdd (n + (χ).nfields) (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (χ).nrecFields)))
      (ihs j) (((F.field E s c j).subst (Fin.append Subst.id fs)).predicate.inst (xs j)))
    (v : Var (n + (χ).nfields + 2 * (χ).nrecFields)) :
    motive v ((χ).caseSubst fs xs ihs v) (((Γ ++ F.caseTele E s c).get v).subst ((χ).caseSubst fs xs ihs)) := by
  rw [caseTele, ← Tele.append_assoc]
  cases v using Fin.addCases with
  | left v =>
    simp only [CtorSig.caseSubst, Fin.append_left, Lifting.get_subst_ambient]
    cases v using Fin.addCases with
    | left v =>
      rw [Fin.append_left, Ctx.get_append, Expr.wkN_subst_append, Expr.subst_id]
      exact hΓ v
    | right f =>
      rw [Ctx.get_subst_append_right]
      simpa using hfs f
  | right i =>
    cases i using Fin.interleaveCases with
    | left j =>
      rw [CtorSig.caseSubst, Fin.append_right, Fin.interleave_left, Lifting.get_subst_field]
      exact hxs j
    | right j =>
      rw [CtorSig.caseSubst, Fin.append_right, Fin.interleave_right, Lifting.get_subst_hyp]
      exact hihs j

end Eliminator

end Metalean
