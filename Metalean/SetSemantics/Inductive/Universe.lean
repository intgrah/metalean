/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Recursion
import Mathlib.SetTheory.Ordinal.Univ

public section

universe u

namespace Metalean

open ZFSet

variable {a b n m level : Nat} {nctors : Fin m → Nat}

structure CtorCode.DomsIn (level : Nat) (code : CtorCode n) : Prop where
  ordinary : code.ordinary.DomsIn level
  recursive : ∀ f, (code.recursive f).tele.DomsIn level

theorem CtorCode.DomsIn.mono {level₁ level₂ : Nat} (hle : level₁ ≤ level₂)
    {code : CtorCode n} (h : code.DomsIn level₁) : code.DomsIn level₂ :=
  ⟨h.ordinary.mono hle, fun f => (h.recursive f).mono hle⟩

abbrev CodesDomsIn (level : Nat) (codes : (s : Fin m) → Fin (nctors s) → CtorCode n) : Prop :=
  ∀ s c, (codes s c).DomsIn level

theorem exists_block {codes : (s : Fin m) → Fin (nctors s) → CtorCode.{u} n}
    (hdoms : CodesDomsIn level codes) (γ : Slots n) :
    ∃ block : ZFSet → ZFSet, (∀ key x, x ∈ block key ↔ Generated codes γ key x) ∧
      ∀ key, block key ∈ U_ level := by
  classical
  let Label := (s : Fin m) × (c : Fin (nctors s)) ×
    {δ // Reachable (· = γ) (codes s c).ordinary δ}
  let Branch (a : Label) := (f : Fin (codes a.1 a.2.1).nrecFields) ×
    {δ // Reachable (· = a.2.2.val) ((codes a.1 a.2.1).recursive f).tele δ}
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hbase {k : Nat} (δ : Slots.{u} k) :
      Cardinal.mk {s // s = δ} < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hκ.lift.isRegular.aleph0_le
  have htree : Cardinal.mk (WType Branch) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    apply hκ.lift.wType_lt
    · simp only [Label, Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le) fun s => ?_
      exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
        fun c => Reachable.card_lt hκ (hdoms s c).ordinary (hbase γ)
    · intro a
      rw [Cardinal.mk_sigma]
      exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
        fun f => Reachable.card_lt hκ ((hdoms a.1 a.2.1).recursive f) (hbase a.2.2.val)
  have : Small.{u} (WType Branch) :=
    Cardinal.small_of_lift_mk_le_lift (by rw [Cardinal.lift_id'.{u, u + 1}]; exact htree.le)
  let node (a : Label) (children : Branch a → ZFSet) :=
    let code := codes a.1 a.2.1
    let δ := a.2.2.val
    entryValue (tagOf a.1 a.2.1) ((fun f : Fin code.nfields => δ (Fin.natAdd n f)),
      fun f : Fin code.nrecFields => (code.recursive f).tele.lam (fun ξ =>
        if h : Reachable (· = δ) (code.recursive f).tele ξ then children ⟨f, ξ, h⟩ else ∅) δ)
  let value : WType Branch → ZFSet := WType.elim _ fun p => node p.1 p.2
  have hsmall : range value ∈ U_ level := by
    refine range_mem_type ?_ fun t => ?_
    · apply Cardinal.lift_lt.{u, u + 1}.mp
      rwa [Cardinal.lift_mk_shrink'']
    induction t with
    | mk a children ih =>
      rw [show value (.mk a children) = node a (fun p => value (children p)) from rfl]
      refine pair_mem_type (numeral_mem_type level _) (pair_mem_type
        (encode_mem_type fun f => ?_) (encode_mem_type fun f => ?_))
      · exact Reachable.mem_type_of_domsIn a.2.2.property (hdoms a.1 a.2.1).ordinary _ (by simp)
      · refine SemTele.lam_mem_type ((hdoms a.1 a.2.1).recursive f) fun δ hδ => ?_
        rw [dite_eq_left hδ]
        exact ih ⟨f, δ, hδ⟩
  refine ⟨fun key => (range value).sep (Generated codes γ key),
    fun key x => ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨?_, h⟩⟩,
    fun _ => mem_type_of_subset hsmall sep_subset⟩
  induction h with
  | @ctor s c args ha _ ih =>
    let a : Label := ⟨s, c, _, ha.ordinary⟩
    let children : Branch a → WType Branch := fun p => (mem_range.mp (ih p.1 _ p.2.property)).choose
    refine mem_range.mpr ⟨.mk a children, ?_⟩
    change node a (fun p => value (children p)) = _
    apply congrArg (entryValue (tagOf s c))
    refine Prod.ext (funext (Fin.append_right γ args.1)) (funext fun f => ?_)
    refine Eq.trans ?_ (ha.canonical f)
    apply SemTele.fold_congr _ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    intro δ hδ
    rw [dite_eq_left hδ]
    exact (mem_range.mp (ih f δ hδ)).choose_spec

end Metalean
