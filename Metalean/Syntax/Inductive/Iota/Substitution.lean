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

theorem tele_proj (as : Fin k → Lifting ζ ℓ m) (j : Fin k) :
    (tele as).proj ⟨2 * j.val, by omega⟩ =
      ((as j).subst (Subst.wkN (2 * j.val))).type ∧
    (tele as).proj ⟨2 * j.val + 1, by omega⟩ =
      ((as j).subst (Subst.wkN (2 * j.val))).predicate := by
  induction j using Fin.lastInduction with
  | last k =>
    change Ctx.proj (Fin.last (2 * k)).castSucc (tele as) = _ ∧
      Ctx.proj (Fin.last (2 * k + 1)) (tele as) = _
    simp [tele]
  | @cast k j ih =>
    let i₁ : Fin (2 * k) := ⟨2 * j.val, by omega⟩
    let i₂ : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
    change Ctx.proj i₁.castSucc.castSucc (tele as) = _ ∧
      Ctx.proj i₂.castSucc.castSucc (tele as) = _
    simp only [tele, Ctx.proj_castSucc]
    exact ih fun j => as j.castSucc

theorem interleave {α : Type*} {as : Fin k → Lifting ζ ℓ m} {xs ys : Fin k → α}
    {motive : ∀ {p}, Fin (2 * k) → α → (Fin p → α) → Expr ζ ℓ (m + p) → Prop}
    (hx : ∀ j : Fin k, ∀ zs : Fin (2 * j.val) → α,
      motive ⟨2 * j.val, by omega⟩ (xs j) zs ((as j).subst (Subst.wkN _)).type)
    (hy : ∀ j : Fin k, ∀ zs : Fin (2 * j.val) → α,
      motive ⟨2 * j.val + 1, by omega⟩ (ys j) (Fin.snoc zs (xs j))
        ((as j).subst (Subst.wkN _)).predicate) (i : Fin (2 * k)) :
    motive i (Fin.interleave xs ys i)
      (fun p => Fin.interleave xs ys (p.castLE i.isLt.le)) ((tele as).proj i) := by
  cases i using Fin.interleaveCases with
  | left j =>
    rw [Fin.interleave_left, (tele_proj as j).1]
    exact hx j _
  | right j =>
    rw [Fin.interleave_right, (tele_proj as j).2]
    let zs := fun p : Fin (2 * j.val + 1) => Fin.interleave xs ys (p.castLE (by omega))
    have hlast : zs (Fin.last (2 * j.val)) = xs j := Fin.interleave_left xs ys j
    have hh := hy j (Fin.init zs)
    rw [← hlast, Fin.snoc_init_self] at hh
    exact hh

theorem forall_interleave {as : Fin k → Lifting ζ ℓ m}
    {σ : Subst ζ ℓ m n} {xs ihs : Subst ζ ℓ k n}
    {motive : Fin (2 * k) → Expr ζ ℓ n → Expr ζ ℓ n → Prop}
    (hxs : ∀ j, motive ⟨2 * j.val, by omega⟩ (xs j) ((as j).subst σ).type)
    (hihs : ∀ j, motive ⟨2 * j.val + 1, by omega⟩ (ihs j)
      (((as j).subst σ).predicate.inst (xs j))) (i : Fin (2 * k)) :
    motive i (Fin.interleave xs ihs i) (((tele as).proj i).subst
      (Fin.append σ fun p => Fin.interleave xs ihs (p.castLE i.isLt.le))) := by
  refine interleave (as := as) (xs := xs) (ys := ihs)
    (motive := fun i x zs t => motive i x (t.subst (Fin.append σ zs))) ?_ ?_ i
  · intro j zs
    simpa using hxs j
  intro j zs
  rw [Fin.append_snoc, ← Subst.extend]
  simpa using hihs j

theorem get_field {Γ : Ctx ζ ℓ 0 n} (as : Fin k → Lifting ζ ℓ n) (j : Fin k) :
    (Γ ++ tele as).get (Fin.natAdd n (⟨2 * j.val, by omega⟩ : Fin (2 * k))) =
      ((as j).subst (Subst.wkN (2 * k))).type := by
  rw [Ctx.get_append_right, (tele_proj as j).1]
  simp [subst]
  rfl

end Lifting

namespace Eliminator

variable {E : Env ζ} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

local notation "χ" => ι.ctors s c

theorem field_subst_type (fs : Subst ζ ℓ (χ).nfields n) (j : Fin (χ).nposFields) :
    ((F.field E s c j).subst (Fin.append Subst.id fs)).type =
      ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j := by
  simp [field, IndArgs.posField, Ctor.positiveFieldExpr, PosField.instantiatedType]

theorem caseFields {Γ : Ctx ζ ℓ 0 n}
    {motive : Expr ζ ℓ (n + (χ).nfields + 2 * (χ).nposFields) →
      Expr ζ ℓ (n + (χ).nfields + 2 * (χ).nposFields) → Prop}
    (hv : ∀ i, motive (.var i) ((Γ ++ F.caseTele E s c).get i)) :
    let C := (E.get F.args.head).block.ctors s c
    let b := (F.args.subst (Subst.wkN (χ).nfields)).subst (Subst.wkN (2 * (χ).nposFields))
    (∀ f, motive ((χ).caseOrdinary f) (C.ordinaryFieldExpr b.levels b.params (χ).caseOrdinary f)) ∧
    (∀ j, motive ((χ).casePositive j) (C.positiveFieldExpr b (χ).caseOrdinary j)) := by
  rw [caseTele, ← Tele.append_assoc] at hv
  constructor
  · intro f
    have h := hv ((f.natAdd n).castAdd (2 * (χ).nposFields))
    rw [Ctx.get_append, Ctor.ordinaryFieldTele_get, Expr.wkN_eq_subst, Ctor.fieldType_subst] at h
    exact h
  intro j
  have h := hv ((⟨2 * j.val, by omega⟩ : Fin (2 * (χ).nposFields)).natAdd (n + (χ).nfields))
  rw [Lifting.get_field _ j, Lifting.subst_type, field_type, Ctor.positiveFieldExpr_subst] at h
  exact h

end Eliminator

end Metalean
