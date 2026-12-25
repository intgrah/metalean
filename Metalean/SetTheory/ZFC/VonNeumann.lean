/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.VonNeumann

public section

universe u v

namespace ZFSet

variable {o : Ordinal.{u}} {κ : Cardinal.{u}} {x y : ZFSet.{u}}

theorem empty_mem_vonNeumann (ho : 0 < o) : (∅ : ZFSet) ∈ V_ o := by
  simpa [mem_vonNeumann] using ho

theorem singleton_mem_vonNeumann (ho : Order.IsSuccLimit o) (hx : x ∈ V_ o) :
    {x} ∈ V_ o := by
  simpa [mem_vonNeumann] using ho.succ_lt (mem_vonNeumann.mp hx)

theorem powerset_mem_vonNeumann (ho : Order.IsSuccLimit o) (hx : x ∈ V_ o) :
    powerset x ∈ V_ o := by
  simpa [mem_vonNeumann] using ho.succ_lt (mem_vonNeumann.mp hx)

theorem pairing_mem_vonNeumann (ho : Order.IsSuccLimit o)
    (hx : x ∈ V_ o) (hy : y ∈ V_ o) : {x, y} ∈ V_ o := by
  rw [mem_vonNeumann, rank_pair]
  exact max_lt (ho.succ_lt (mem_vonNeumann.mp hx)) (ho.succ_lt (mem_vonNeumann.mp hy))

theorem pair_mem_vonNeumann (ho : Order.IsSuccLimit o)
    (hx : x ∈ V_ o) (hy : y ∈ V_ o) : pair x y ∈ V_ o :=
  pairing_mem_vonNeumann ho (singleton_mem_vonNeumann ho hx) (pairing_mem_vonNeumann ho hx hy)

theorem union_mem_vonNeumann (hx : x ∈ V_ o) (hy : y ∈ V_ o) : x ∪ y ∈ V_ o := by
  rw [mem_vonNeumann, rank_union]
  exact max_lt (mem_vonNeumann.mp hx) (mem_vonNeumann.mp hy)

theorem sUnion_mem_vonNeumann (hx : x ∈ V_ o) : ⋃₀ x ∈ V_ o :=
  mem_vonNeumann.mpr ((rank_sUnion_le x).trans_lt (mem_vonNeumann.mp hx))

theorem range_mem_vonNeumann {ι : Type v} [Small.{u} ι] {f : ι → ZFSet.{u}}
    (ho : Order.IsSuccLimit o)
    (hι : Cardinal.lift.{u} (Cardinal.mk ι) < (Ordinal.lift.{v} o).cof)
    (hf : ∀ i, f i ∈ V_ o) : range f ∈ V_ o := by
  rw [mem_vonNeumann, rank_range]
  exact Ordinal.lift_iSup_lt_of_lt_cof hι fun i => ho.succ_lt (mem_vonNeumann.mp (hf i))

theorem card_lt_of_mem_vonNeumann (hκ : κ.IsInaccessible) (hx : x ∈ V_ κ.ord) :
    card x < κ := by
  apply (card_mono (subset_vonNeumann_self x)).trans_lt
  rw [card_vonNeumann, ← hκ.preBeth_ord]
  exact Cardinal.preBeth_strictMono (mem_vonNeumann.mp hx)

theorem range_mem_of_mem_vonNeumann (hκ : κ.IsInaccessible) (hx : x ∈ V_ κ.ord)
    {f : x → ZFSet.{u}} (hf : ∀ i, f i ∈ V_ κ.ord) : range f ∈ V_ κ.ord := by
  refine range_mem_vonNeumann (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) ?_ hf
  rw [Cardinal.lift_ord, hκ.isRegular.lift.cof_ord, cardinalMk_coe_sort,
    Cardinal.lift_id'.{u, u + 1}]
  exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann hκ hx)

theorem prod_mem_vonNeumann (ho : Order.IsSuccLimit o)
    (hx : x ∈ V_ o) (hy : y ∈ V_ o) : prod x y ∈ V_ o := by
  rw [prod]
  exact mem_vonNeumann_of_subset sep_subset
    (powerset_mem_vonNeumann ho (powerset_mem_vonNeumann ho (union_mem_vonNeumann hx hy)))

end ZFSet
