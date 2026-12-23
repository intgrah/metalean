/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Inductive.DecideEqNat
public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Inductive.EqBool
public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Inductive.Le
public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Structure

@[expose] public section

namespace Metalean.Checker.UnsafeFast.Decide

open Frontend (Table)

variable (F : FEnv) (hints : PArray Export.Hints)

def verifyDecLe (D : LeConsts) (t : Table) (ble : Op F Nat.ble) :
    OptionT BaseIO (PLift (DecLe F D)) :=
  Inductive.verifyDecLe F hints D t ble <|>
    Structure.verifyDecLe F hints D t ble

def verifyDecEqNat (D : EqNatConsts) (t : Table) (beq : Op F Nat.beq) :
    OptionT BaseIO (PLift (DecEqNat F D)) :=
  Inductive.verifyDecEqNat F hints D t beq <|>
    Structure.verifyDecEqNat F hints D t beq

def verifyDecEqBool (D : EqBoolConsts) (t : Table) : OptionT BaseIO (PLift (DecEqBool F D)) :=
  Inductive.verifyDecEqBool F hints D t <|>
    Structure.verifyDecEqBool F hints D t

def verifyDecideEqNat (D : DecideConsts) (t : Table) (beq : Op F Nat.beq) :
    OptionT BaseIO (PLift (DecideEqNat F D)) :=
  Inductive.verifyDecideEqNat F hints D t beq <|>
    Structure.verifyDecideEqNat F hints D t beq

end Metalean.Checker.UnsafeFast.Decide
