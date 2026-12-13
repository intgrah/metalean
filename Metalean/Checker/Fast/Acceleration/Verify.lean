/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Arithmetic
public import Metalean.Checker.Fast.Acceleration.Decide.Select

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

register_verifiers verifyAdd checking (fun a b => bounded (a + b)), verifyPred, verifySub,
  verifyMul checking (fun a b => bounded (a * b)), verifyPow checking powBounded,
  verifyBeq, verifyBle, Div.verify, Mod.verify, Gcd.verify, Bitwise.verifyLand,
  Bitwise.verifyLor, Bitwise.verifyXor, verifyShiftLeft checking shiftLeftBounded, verifyShiftRight

def verifyAccel (name : Name) (pos : Nat) (accel : Registry F) : EIO Failure (Registry F) :=
  tryCatch (verifyOp F hints table accel pos name) fun f => do
    warnUnverified name f
    pure accel

end Metalean.Checker.Fast
