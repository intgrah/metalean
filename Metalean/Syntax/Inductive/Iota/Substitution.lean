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

theorem forall_interleave {as : Fin k → Lifting ζ ℓ m}
    {σ : Subst ζ ℓ m n} {xs ihs : Subst ζ ℓ k n}
    {motive : Fin (2 * k) → Expr ζ ℓ n → Expr ζ ℓ n → Prop}
    (hxs : ∀ j, motive ⟨2 * j.val, by omega⟩ (xs j) ((as j).subst σ).type)
    (hihs : ∀ j, motive ⟨2 * j.val + 1, by omega⟩ (ihs j)
      (((as j).subst σ).predicate.inst (xs j))) (i : Fin (2 * k)) :
    motive i (Fin.interleave xs ihs i) (((tele as).proj i).subst
      (Fin.append σ fun p => Fin.interleave xs ihs (p.castLE i.isLt.le))) := by
  cases i using Fin.interleaveCases with
  | left j => simpa [tele_proj_field] using hxs j
  | right j =>
    rw [Fin.interleave_right, tele_proj_hyp]
    convert hihs j using 1
    simp only [subst_predicate, Expr.subst_subst, Expr.inst_subst_lift]
    congr 1
    funext v
    cases v using Fin.lastCases with
    | last =>
      simp only [Subst.extend_last, Subst.comp, Subst.lift_last, Expr.subst]
      change Fin.append σ _ (Fin.natAdd m (Fin.last (2 * j.val))) = xs j
      rw [Fin.append_right]
      exact Fin.interleave_left xs ihs j
    | cast v =>
      simp [Subst.wkN, Fin.castSucc_castAdd]

end Lifting

namespace Eliminator

variable {E : Env ζ} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

local notation "χ" => ι.ctors s c

theorem field_subst_type (fs : Subst ζ ℓ (χ).nfields n) (j : Fin (χ).nposFields) :
    ((F.field E s c j).subst (Fin.append Subst.id fs)).type =
      ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j := by
  simp [field, IndArgs.posField, Ctor.positiveFieldExpr, PosField.instantiatedType]

end Eliminator

end Metalean
