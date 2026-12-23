/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Truth
public import Metalean.SetTheory.ZFC.Universe.Type

public section

universe u

namespace ZFSet

variable {n k : Nat}

theorem truth_mem_type (n : Nat) : truth ∈ U_ n :=
  powerset_mem_type (singleton_mem_type empty_mem_type)

/-- Denotation of `Sort u` -/
@[expose] noncomputable def sort : Nat → ZFSet.{u}
  | 0 => truth
  | n + 1 => U_ n

@[inherit_doc] scoped notation "S_ " => sort

theorem sort_mem_succ : ∀ n : Nat, S_ n ∈ S_ (n + 1)
  | 0 => truth_mem_type 0
  | _ + 1 => type_mem_succ

theorem mem_type_of_mem_sort {n k : Nat} (h : n ≤ k + 1) {x : ZFSet.{u}}
    (hx : x ∈ S_ n) : x ∈ U_ k := by
  cases n with
  | zero => exact mem_type_of_mem (truth_mem_type k) hx
  | succ _ => exact type_mono (Nat.le_of_succ_le_succ h) hx

theorem mem_sort_of_subset {x y : ZFSet.{u}} (hy : y ∈ S_ n) (hxy : x ⊆ y) : x ∈ S_ n := by
  cases n with
  | zero => exact mem_powerset.mpr fun _ hx => mem_powerset.mp hy (hxy hx)
  | succ => exact mem_type_of_subset hy hxy

theorem exists_mem_sort_of_subset {X : Set ZFSet.{u}} {A : ZFSet.{u}}
    (hA : A ∈ S_ n) (h : X ⊆ {x | x ∈ A}) :
    ∃ B ∈ S_ n, X = {x | x ∈ B} :=
  ⟨A.sep (· ∈ X), mem_sort_of_subset hA (fun _ hx => (mem_sep.mp hx).1),
    Set.ext fun _ => ⟨fun hx => mem_sep.mpr ⟨h hx, hx⟩, fun hx => (mem_sep.mp hx).2⟩⟩

end ZFSet
