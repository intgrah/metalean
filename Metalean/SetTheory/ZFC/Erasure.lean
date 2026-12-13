/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Aczel
public import Metalean.SetTheory.ZFC.Universe.Sort

public section

namespace Metalean

open ZFSet

@[expose] def propVal (level : Nat) (value : ZFSet) : ZFSet := if level = 0 then proof else value

@[simp] theorem propVal_zero (value : ZFSet) : propVal 0 value = proof := ite_eq_left rfl

@[simp] theorem propVal_succ (level : Nat) (value : ZFSet) :
    propVal (level + 1) value = value :=
  ite_eq_right (Nat.succ_ne_zero level)

theorem propVal_of_ne_zero {level : Nat} (h : level ≠ 0) (value : ZFSet) :
    propVal level value = value :=
  ite_eq_right h

@[expose] noncomputable def propSet (level : Nat) (carrier : ZFSet) : ZFSet :=
  if level = 0 then squash carrier else carrier

@[simp] theorem propSet_succ (level : Nat) (carrier : ZFSet) :
    propSet (level + 1) carrier = carrier :=
  ite_eq_right (Nat.succ_ne_zero level)

theorem propVal_mem_propSet {level : Nat} {carrier value : ZFSet} (h : value ∈ carrier) :
    propVal level value ∈ propSet level carrier := by
  cases level with
  | zero => exact mem_squash.mpr ⟨value, h, rfl⟩
  | succ _ => exact h

theorem propVal_eq_self_of_mem {level : Nat} {carrier value : ZFSet}
    (hcarrier : carrier ∈ S_ level) (hvalue : value ∈ carrier) :
    propVal level value = value := by
  cases level with
  | zero =>
    rw [propVal_zero]
    exact (mem_verum.mp (eq_verum_of_mem hcarrier hvalue ▸ hvalue)).symm
  | succ level => simp

end Metalean
