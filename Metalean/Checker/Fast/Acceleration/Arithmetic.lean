/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Generate
public import Metalean.Checker.Fast.Acceleration.NatFix
import Init.Data.Nat.Gcd
import all Init.Data.Nat.Bitwise.Basic

@[expose] public section

namespace Metalean.Checker.Fast

open FExpr

open Frontend (Failure Table)

accel_constants Mod.Consts extends toFuel : Fuel.Consts [Nat.modCore, Nat.modCore.go] resolving []
accel_constants Gcd.Consts extends toNatFix : NatFix.Consts
  [Nat.gcd._unary, Nat.mod_lt, Nat.zero_lt_of_ne_zero] resolving []
accel_constants Bitwise.Consts extends toNatFix : NatFix.Consts, toDecideConsts : Decide.DecideConsts
  [Nat.bitwise._unary, Nat.bitwise_rec_lemma] resolving [Decidable.decide]
accel_constants Bitwise.LandConsts extends toBitwise : Bitwise.Consts [Bool.and] resolving []
accel_constants Bitwise.LorConsts extends toBitwise : Bitwise.Consts [Bool.or] resolving []
accel_constants Bitwise.XorConsts extends toBitwise : Bitwise.Consts
  [bne, instBEqOfDecidableEq] resolving []

namespace FExpr

variable (M : Mod.Consts) (G : Gcd.Consts) (B : Bitwise.Consts)

accel_builder Nat.modCore in M (x y)
accel_builder Nat.mod_lt in G (x y h)
accel_builder Nat.zero_lt_of_ne_zero in G (a h)
accel_builder Nat.bitwise_rec_lemma in B (n h)

end FExpr

section

variable (F : FEnv) (hints : PArray Export.Hints)

literal_verifiers Nat.add, Nat.pred, Nat.sub, Nat.mul, Nat.pow, Nat.shiftLeft, Nat.shiftRight,
  Nat.beq, Nat.ble

end

namespace Div

accel_constants Consts extends toFuel : Fuel.Consts [Nat.div.go] resolving []

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec (pos : Nat) : Fuel.Rec where
  pos := C.«Nat.div.go»
  entry := op₂ pos
  step := succ C.Nat
  base _ := zero C.Nat

def verify (hd : Decide.DecLe F C) (pos : Nat) (sub : Op F Nat.sub) :
    EIO Failure (Op F Nat.div) := do
  let ⟨hop⟩ ← constDef F pos
  let ⟨h⟩ ← Fuel.verify F C hints hd (fuelRec C pos) sub (f := HDiv.hDiv) (by simulate_fuel Nat.div)
  pure ⟨(C.Nat, C.Nat, C.Nat), pos, .arg h.natSpec.sig (.arg h.natSpec.sig (.result h.natSpec.sig)), hop, h.eq⟩

end Div

namespace Mod

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec : Fuel.Rec where
  pos := C.«Nat.modCore.go»
  entry := FExpr.Nat.modCore C
  step r := r
  base x := x

def verify (hd : Decide.DecLe F C) (pos : Nat) (sub : Op F Nat.sub) :
    EIO Failure (Op F Nat.mod) := do
  let ⟨hop⟩ ← constDef F pos
  let ⟨hr⟩ ← Fuel.verify F C hints hd (fuelRec C) sub (f := HMod.hMod) (by simulate_fuel Nat.mod)
  verify_guard% Nat.mod

end Mod

namespace Gcd

instance : CoeOut Consts NatFix.Consts := ⟨Consts.toNatFix⟩

variable (F : FEnv) (C : Consts)

/-- The functional `G` of `Nat.gcd._unary = WellFounded.Nat.fix h G` -/
def functional : Except Failure FExpr :=
  match F[C.«Nat.gcd._unary»]? with
  | some (.def 0 _ (.appList (.const _ _) [_, _, _, G])) => pure G
  | _ => throw .internal

variable (hints : PArray Export.Hints)

def verify (hd : Decide.DecEqNat F C) (hdb : Decide.DecEqBool F C) (pos : Nat)
    (beq : Op F Nat.beq) (mod : Op F Nat.mod) :
    EIO Failure (Op F Nat.gcd) := do
  let ⟨hn⟩ ← natAt F C.Nat
  let ⟨hbeq⟩ ← beq.at F (C.Nat, C.Nat, C.Bool)
  let ⟨hmod⟩ ← mod.at F (C.Nat, C.Nat, C.Nat)
  let ⟨hop⟩ ← constDef F pos
  let ⟨hf⟩ ← Fuel.check F C hints
  let ⟨hfix⟩ ← NatFix.check F C hints beq.pos
  let G ← functional F C
  verify_fix% Nat.gcd G

end Gcd

namespace Bitwise

instance : CoeOut Consts NatFix.Consts := ⟨Consts.toNatFix⟩

instance : CoeOut Consts Decide.DecideConsts := ⟨Consts.toDecideConsts⟩

instance : CoeOut LandConsts Consts := ⟨LandConsts.toBitwise⟩

instance : CoeOut LorConsts Consts := ⟨LorConsts.toBitwise⟩

instance : CoeOut XorConsts Consts := ⟨XorConsts.toBitwise⟩

variable (F : FEnv) (C : Consts)

/-- The functional `fun f => G f` of `Nat.bitwise._unary = fun f => WellFounded.Nat.fix h (G f)` -/
def functional : Except Failure FExpr :=
  match F[C.«Nat.bitwise._unary»]? with
  | some (.def 0 _ (.lam t (.appList (.const _ _) [_, _, _, G]))) => pure (.lam t G)
  | _ => throw .internal

variable (hints : PArray Export.Hints)

def verify (f : FExpr) (fl : Bool → Bool → Bool) (hd : Decide.DecEqNat F C)
    (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
    (beq : Op F Nat.beq) (mod : Op F Nat.mod) (div : Op F Nat.div)
    (add : Op F Nat.add) :
    EIO Failure (Op F (Nat.bitwise fl)) := do
  let ⟨hn⟩ ← natAt F C.Nat
  let ⟨hbeq⟩ ← beq.at F (C.Nat, C.Nat, C.Bool)
  let ⟨hmod⟩ ← mod.at F (C.Nat, C.Nat, C.Nat)
  let ⟨hdiv⟩ ← div.at F (C.Nat, C.Nat, C.Nat)
  let ⟨hadd⟩ ← add.at F (C.Nat, C.Nat, C.Nat)
  let ⟨hop⟩ ← constDef F pos
  let ⟨hf⟩ ← Fuel.check F C hints
  let ⟨hfix⟩ ← NatFix.check F C hints beq.pos
  let fn ← functional F C
  verify_fix% Nat.bitwise (FExpr.app fn f)

bitwise_verifier verifyLand LandConsts Nat.land
bitwise_verifier verifyLor LorConsts Nat.lor
bitwise_verifier verifyXor XorConsts Nat.xor

end Bitwise

end Metalean.Checker.Fast
