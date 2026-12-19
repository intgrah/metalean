/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Universe.Type

import Metalean.Data.Fin

public section

universe u

namespace ZFSet

variable {n : Nat}

@[expose] noncomputable def encode : {n : Nat} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0 => fun _ => ∅
  | n + 1 => fun values => pair (encode (Fin.init values)) (values (Fin.last n))

theorem encode_injective {values₁ values₂ : Fin n → ZFSet}
    (h : encode values₁ = encode values₂) : values₁ = values₂ := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have ⟨hinit, hlast⟩ := pair_inj.mp h
    rw [← Fin.snoc_init_self values₁, ← Fin.snoc_init_self values₂, ih hinit, hlast]

theorem encode_mem_type {level : Nat} {values : Fin n → ZFSet}
    (h : ∀ i, values i ∈ U_ level) : encode values ∈ U_ level := by
  induction n with
  | zero => exact empty_mem_type
  | succ n ih =>
    exact pair_mem_type (ih (values := Fin.init values) fun i => h i.castSucc) (h (Fin.last n))

def numeral : Nat → ZFSet
  | 0 => ∅
  | n + 1 => {numeral n}

@[simp] theorem numeral_zero : numeral 0 = ∅ := by
  rw [numeral]

theorem numeral_succ_ne_empty (n : Nat) : numeral (n + 1) ≠ ∅ := fun h =>
  notMem_empty (numeral n) (h ▸ mem_singleton.mpr rfl)

theorem numeral_injective {n m : Nat} (h : numeral m = numeral n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact absurd h.symm (numeral_succ_ne_empty n)
  | succ m ih =>
    cases n with
    | zero => exact absurd h (numeral_succ_ne_empty m)
    | succ n => exact congrArg (· + 1) (ih (singleton_injective h))

theorem numeral_mem_type (level tag : Nat) : numeral tag ∈ U_ level := by
  induction tag with
  | zero => exact empty_mem_type
  | succ tag ih => exact singleton_mem_type ih

end ZFSet
