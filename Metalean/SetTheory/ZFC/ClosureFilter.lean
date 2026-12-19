/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Finite
public import Metalean.SetTheory.ZFC.Closure

@[expose] public section

universe u

namespace ZFSet

open Filter

def closedFilter (k : Nat) : Filter ZFSet where
  sets := {A | ∃ S ∈ U_ k, ∀ W, Closed S W → W ∈ A}
  univ_sets := ⟨∅, empty_mem_type, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun ⟨S, hS, h⟩ hsub => ⟨S, hS, fun W hw => hsub (h W hw)⟩
  inter_sets := fun ⟨S, hS, h⟩ ⟨T, hT, h'⟩ =>
    ⟨S ∪ T, union_mem_vonNeumann hS hT, fun W hw =>
      ⟨h W (hw.mono fun _ hx => mem_union.mpr (.inl hx)),
        h' W (hw.mono fun _ hx => mem_union.mpr (.inr hx))⟩⟩

variable {k : Nat}

theorem eventually_closed {S : ZFSet} (hS : S ∈ U_ k) :
    ∀ᶠ W in closedFilter k, Closed S W :=
  ⟨S, hS, fun _ hw => hw⟩

theorem exists_mem_type_of_eventually {P : ZFSet → Prop}
    (h : ∀ᶠ W in closedFilter k, P W) :
    ∃ W ∈ U_ k, P W := by
  have ⟨S, hS, hp⟩ := h
  have ⟨W, hw, hc⟩ := Closed.exists_mem_type hS
  exact ⟨W, hw, hp W hc⟩

theorem eventually_all_of_card_lt {ι : Type (u + 1)} {P : ι → ZFSet.{u} → Prop}
    (hι : Cardinal.mk ι < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} k))
    (h : ∀ i, ∀ᶠ W in closedFilter k, P i W) :
    ∀ᶠ W in closedFilter k, ∀ i, P i W := by
  let hκ := Cardinal.inaccessible_isInaccessible.{u} k
  let : Small.{u} ι :=
    Cardinal.small_of_lift_mk_le_lift
      (by rw [Cardinal.lift_id'.{u, u + 1}]; exact hι.le)
  have he (i : ι) : ∃ S ∈ U_ k, ∀ W, Closed S W → P i W := h i
  choose S hS hp using he
  have hr : range S ∈ U_ k := by
    apply range_mem_type _ hS
    apply Cardinal.lift_lt.{u, u + 1}.mp
    rw [Cardinal.lift_mk_shrink'']
    exact hι
  exact ⟨⋃₀ range S, sUnion_mem_type hr, fun W hw i =>
    hp i W (hw.mono fun _ hx => mem_sUnion.mpr ⟨S i, mem_range_self i, hx⟩)⟩

end ZFSet
