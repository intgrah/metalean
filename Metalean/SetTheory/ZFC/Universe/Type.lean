/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.VonNeumann
public import Metalean.SetTheory.Cardinal.Inaccessible

public section

universe u

namespace ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

/-- Denotation of `Type u` -/
@[expose] noncomputable def type (n : Nat) : ZFSet.{u} :=
  V_ (Cardinal.inaccessible n).ord

@[inherit_doc] scoped notation "U_ " => type

variable {n m : Nat} {x y : ZFSet.{u}}

theorem mem_type_of_mem (hx : x ∈ U_ n) (hy : y ∈ x) : y ∈ U_ n :=
  isTransitive_vonNeumann _ x hx hy

theorem type_mem_succ : U_ n ∈ U_ (n + 1) :=
  vonNeumann_mem_of_lt <|
    Cardinal.ord_lt_ord.mpr
      (Cardinal.inaccessible_strictMono (Nat.lt_succ_self n))

theorem type_mono (h : m ≤ n) : U_ m ⊆ U_ n :=
  vonNeumann_subset_of_le (Cardinal.ord_le_ord.mpr (Cardinal.inaccessible_strictMono.monotone h))

theorem empty_mem_type : ∅ ∈ U_ n := by
  rw [type, mem_vonNeumann, rank_empty]
  exact Cardinal.ord_inaccessible_isSuccLimit.bot_lt

theorem singleton_mem_type (hx : x ∈ U_ n) : {x} ∈ U_ n :=
  singleton_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit hx

theorem powerset_mem_type (hx : x ∈ U_ n) : powerset x ∈ U_ n :=
  powerset_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit hx

theorem pair_mem_type (hx : x ∈ U_ n) (hy : y ∈ U_ n) : pair x y ∈ U_ n :=
  pair_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit hx hy

theorem sUnion_mem_type (hx : x ∈ U_ n) : ⋃₀ x ∈ U_ n := sUnion_mem_vonNeumann hx

theorem mem_type_of_subset (hy : y ∈ U_ n) (hxy : x ⊆ y) : x ∈ U_ n :=
  mem_vonNeumann_of_subset hxy hy

theorem image_mem_type {f : ZFSet → ZFSet}
    (hx : x ∈ U_ n) (hf : ∀ y ∈ x, f y ∈ U_ n) : image f x ∈ U_ n :=
  image_mem_vonNeumann (Cardinal.inaccessible_isInaccessible n) hx hf

theorem range_mem_type {ι : Type*} [Small.{u} ι] {f : ι → ZFSet.{u}}
    (hι : Cardinal.mk (Shrink.{u} ι) < Cardinal.inaccessible n)
    (hf : ∀ i, f i ∈ U_ n) : range f ∈ U_ n := by
  rw [type, mem_vonNeumann, rank_range, ← (equivShrink ι).symm.iSup_comp]
  apply Ordinal.iSup_lt_of_lt_cof
  · rwa [(Cardinal.inaccessible_isInaccessible n).isRegular.cof_ord]
  · intro i
    exact Cardinal.ord_inaccessible_isSuccLimit.succ_lt (mem_vonNeumann.mp (hf _))

end ZFSet
