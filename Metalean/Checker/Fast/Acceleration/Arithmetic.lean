/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Generate
public import Metalean.Checker.Fast.Acceleration.NatFix

import all Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Gcd

@[expose] public section

namespace Metalean.Checker.Fast

open FExpr

open Frontend (Table)

structure Mod.Consts extends toFuel : Fuel.Consts where
  protected «Nat.modCore» : ℕ
  protected «Nat.modCore.go» : ℕ

structure Gcd.Consts extends toNatFix : NatFix.Consts where
  protected «Nat.gcd._unary» : ℕ
  protected «Nat.mod_lt» : ℕ
  protected «Nat.zero_lt_of_ne_zero» : ℕ

structure Bitwise.Consts extends toNatFix : NatFix.Consts, Decide.DecideConsts where
  protected «Nat.bitwise._unary» : ℕ
  protected «Nat.bitwise_rec_lemma» : ℕ

structure Bitwise.LandConsts extends toBitwise : Bitwise.Consts where
  protected «Bool.and» : ℕ

structure Bitwise.LorConsts extends toBitwise : Bitwise.Consts where
  protected «Bool.or» : ℕ

structure Bitwise.XorConsts extends toBitwise : Bitwise.Consts where
  protected bne : ℕ
  protected instBEqOfDecidableEq : ℕ

literal_verifiers Nat.add, Nat.pred, Nat.sub, Nat.mul, Nat.pow, Nat.shiftLeft, Nat.shiftRight,
  Nat.beq, Nat.ble

namespace Div

structure Consts extends toFuel : Fuel.Consts where
  protected «Nat.div.go» : ℕ

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec (pos : Nat) : Fuel.Rec where
  pos := C.«Nat.div.go»
  entry := op₂ pos
  step := succ C.Nat
  base _ := zero C.Nat

def verify (hd : Decide.DecLe F C) (pos : Nat) (sub : Op F Nat.sub) :
    OptionT BaseIO (Op F Nat.div) := do
  let ⟨hop⟩ ← constDef F pos
  let ⟨h⟩ ← Fuel.verify F C hints hd (fuelRec C pos) sub (f := HDiv.hDiv) (fuel_proof% Nat.div)
  pure ⟨(C.Nat, C.Nat, C.Nat), pos, .arg h.natSpec.sig (.arg h.natSpec.sig (.result h.natSpec.sig)), hop, h.eq⟩

end Div

namespace Mod

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec : Fuel.Rec where
  pos := C.«Nat.modCore.go»
  entry := op₂ C.«Nat.modCore»
  step r := r
  base x := x

def verify : (F : FEnv) → (C : Consts) → PArray Export.Hints →
    Decide.DecLe F C → Nat → Op F Nat.sub → OptionT BaseIO (Op F Nat.mod) :=
  verify_guard% Nat.mod fuelRec

end Mod

namespace Gcd

instance : CoeOut Consts NatFix.Consts := ⟨Consts.toNatFix⟩

def verify : (F : FEnv) → (C : Consts) → PArray Export.Hints →
    Decide.DecEqNat F C → Decide.DecEqBool F C → Nat →
    Op F Nat.beq → Op F Nat.mod → OptionT BaseIO (Op F Nat.gcd) :=
  verify_fix% Nat.gcd

end Gcd

namespace Bitwise

instance : CoeOut Consts NatFix.Consts := ⟨Consts.toNatFix⟩

instance : CoeOut Consts Decide.DecideConsts := ⟨Consts.toDecideConsts⟩

instance : CoeOut LandConsts Consts := ⟨LandConsts.toBitwise⟩

instance : CoeOut LorConsts Consts := ⟨LorConsts.toBitwise⟩

instance : CoeOut XorConsts Consts := ⟨XorConsts.toBitwise⟩

def verify : (F : FEnv) → (C : Consts) → PArray Export.Hints →
    FExpr → (fl : Bool → Bool → Bool) →
    Decide.DecEqNat F C → Decide.DecEqBool F C → Decide.DecideEqNat F C → Nat →
    Op F Nat.beq → Op F Nat.mod → Op F Nat.div → Op F Nat.add →
    OptionT BaseIO (Op F (Nat.bitwise fl)) :=
  verify_fix% Nat.bitwise

bitwise_verifier verifyLand LandConsts Nat.land
bitwise_verifier verifyLor LorConsts Nat.lor
bitwise_verifier verifyXor XorConsts Nat.xor

end Bitwise

end Metalean.Checker.Fast
