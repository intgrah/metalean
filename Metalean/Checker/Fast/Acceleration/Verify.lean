/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Arithmetic
public import Metalean.Checker.Fast.Acceleration.Decide.Select
import all Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Gcd

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Failure Table)

open Lean (Name)

variable (F : FEnv) (hints : PArray Export.Hints) (table : Table)

def warnUnverified (name : Name) (f : Failure) : EIO Failure Unit :=
  EIO.adapt (fun _ => .internal) <| IO.eprintln
    s!"warning: {name}: is not verifiable ({repr f})"

def need {α : Type} : Option α → Except Failure α
  | some a => pure a
  | none => throw .internal

structure Registry extends Accel F where
  add : Option (Op F Nat.add) := none
  pred : Option (Op F Nat.pred) := none
  sub : Option (Op F Nat.sub) := none
  mul : Option (Op F Nat.mul) := none
  beq : Option (Op F Nat.beq) := none
  ble : Option (Op F Nat.ble) := none
  div : Option (Op F Nat.div) := none
  mod : Option (Op F Nat.mod) := none

instance : CoeOut (Registry F) (Accel F) := ⟨Registry.toAccel⟩

def Registry.push {F : FEnv} (r : Registry F) (fe : FEntry) : Registry (F.push fe) where
  toAccel := r.toAccel.push fe
  add := r.add.map (·.push fe)
  pred := r.pred.map (·.push fe)
  sub := r.sub.map (·.push fe)
  mul := r.mul.map (·.push fe)
  beq := r.beq.map (·.push fe)
  ble := r.ble.map (·.push fe)
  div := r.div.map (·.push fe)
  mod := r.mod.map (·.push fe)

def verifyOp (r : Registry F) (pos : Nat) (name : Name) : EIO Failure (Registry F) := do
  if name == ``Nat.add then
    let op ← verifyAdd F hints table pos
    return { r with add := some op, toAccel := r.register op fun a b => bounded (a + b) }
  if name == ``Nat.pred then
    let op ← verifyPred F hints table pos
    return { r with pred := some op, toAccel := r.register op }
  if name == ``Nat.sub then
    let op ← verifySub F hints table pos (← need r.pred)
    return { r with sub := some op, toAccel := r.register op }
  if name == ``Nat.mul then
    let op ← verifyMul F hints table pos (← need r.add)
    return { r with mul := some op, toAccel := r.register op fun a b => bounded (a * b) }
  if name == ``Nat.pow then
    let op ← verifyPow F hints table pos (← need r.mul)
    return { r with toAccel := r.register op powBounded }
  if name == ``Nat.beq then
    let op ← verifyBeq F hints table pos
    return { r with beq := some op, toAccel := r.register op }
  if name == ``Nat.ble then
    let op ← verifyBle F hints table pos
    return { r with ble := some op, toAccel := r.register op }
  if name == ``Nat.div || name == ``Nat.mod then
    let C ← Fuel.Consts.resolve table
    let ⟨hd⟩ ← Decide.verifyDecLe F hints C table (← need r.ble)
    let sub ← need r.sub
    if name == ``Nat.div then
      let op ← Div.verify F ⟨C, ← table.const ``Nat.div.go⟩ hints hd pos sub
      return { r with div := some op, toAccel := r.register op }
    let op ← Mod.verify F ⟨C, ← table.const ``Nat.modCore, ← table.const ``Nat.modCore.go⟩ hints hd pos sub
    return { r with mod := some op, toAccel := r.register op }
  if name == ``Nat.gcd || name == ``Nat.land || name == ``Nat.lor || name == ``Nat.xor then
    let C ← NatFix.Consts.resolve table
    let beq ← need r.beq
    let ⟨hd⟩ ← Decide.verifyDecEqNat F hints C table beq
    let ⟨hb⟩ ← Decide.verifyDecEqBool F hints C table
    let mod ← need r.mod
    if name == ``Nat.gcd then
      let G : Gcd.Consts := ⟨C, ← table.const ``Nat.gcd._unary, ← table.const ``Nat.mod_lt,
        ← table.const ``Nat.zero_lt_of_ne_zero⟩
      let op ← Gcd.verify F G hints hd hb pos beq mod
      return { r with toAccel := r.register op }
    let B : Bitwise.Consts := ⟨C, ← table.const ``Decidable.decide, ← table.const ``Nat.bitwise._unary,
      ← table.const ``Nat.bitwise_rec_lemma⟩
    let ⟨he⟩ ← Decide.verifyDecideEqNat F hints B table beq
    let div ← need r.div
    let add ← need r.add
    if name == ``Nat.land then
      let op ← Bitwise.verifyLand F ⟨B, ← table.const ``Bool.and⟩ hints hd hb he pos beq mod div add
      return { r with toAccel := r.register op }
    if name == ``Nat.lor then
      let op ← Bitwise.verifyLor F ⟨B, ← table.const ``Bool.or⟩ hints hd hb he pos beq mod div add
      return { r with toAccel := r.register op }
    let X : Bitwise.XorConsts := ⟨B, ← table.const ``bne, ← table.const ``instBEqOfDecidableEq⟩
    let op ← Bitwise.verifyXor F X hints hd hb he pos beq mod div add
    return { r with toAccel := r.register op }
  if name == ``Nat.shiftLeft then
    let op ← verifyShiftLeft F hints table pos (← need r.mul)
    return { r with toAccel := r.register op shiftLeftBounded }
  if name == ``Nat.shiftRight then
    let op ← verifyShiftRight F hints table pos (← need r.div)
    return { r with toAccel := r.register op }
  return r

def verifyAccel (name : Name) (pos : Nat) (accel : Registry F) : EIO Failure (Registry F) :=
  tryCatch (verifyOp F hints table accel pos name) fun f => do
    warnUnverified name f
    pure accel

end Metalean.Checker.Fast
