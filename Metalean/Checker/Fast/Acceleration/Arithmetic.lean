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

@[fexpr_unfold]
protected def Nat.pred (pos : Nat) (x : FExpr) : FExpr :=
  .app (.const pos #[]) x

variable (M : Mod.Consts) (G : Gcd.Consts) (B : Bitwise.Consts)
  (A : Bitwise.LandConsts) (O : Bitwise.LorConsts) (X : Bitwise.XorConsts)

accel_builder Nat.modCore in M (x y)
accel_builder Nat.mod_lt in G (x y h)
accel_builder Nat.zero_lt_of_ne_zero in G (a h)
accel_builder Nat.bitwise_rec_lemma in B (n h)
accel_builder Bool.and in A ()
accel_builder Bool.or in O ()
accel_builder bne in X (α inst)
accel_builder instBEqOfDecidableEq in X (α d)

end FExpr

section

variable (F : FEnv) (hints : PArray Export.Hints)

/-- `Nat.add` at `pos` -/
def verifyAdd (t : Table) (pos : Nat) : EIO Failure (NatOp F Nat.add) := do
  let ⟨p, hn⟩ ← natSpec F t
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.add p

/-- `Nat.sub` at `pos` -/
def verifySub (t : Table) (pos : Nat) : EIO Failure (NatOp F Nat.sub) := do
  let ⟨p, hn⟩ ← natSpec F t
  let ⟨hop⟩ ← constDef F pos
  let pred ← t.const ``Nat.pred
  verify_literal% Nat.sub p

/-- `Nat.mul` at `pos` -/
def verifyMul (pos : Nat) (add : NatOp F Nat.add) :
    EIO Failure (NatOp F Nat.mul) := do
  let ⟨hn⟩ ← natAt F add.nat
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.mul add.nat

/-- `Nat.pow` at `pos` -/
def verifyPow (pos : Nat) (mul : NatOp F Nat.mul) :
    EIO Failure (NatOp F Nat.pow) := do
  let ⟨hn⟩ ← natAt F mul.nat
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.pow mul.nat

/-- `Nat.shiftLeft` at `pos` -/
def verifyShiftLeft (pos : Nat) (mul : NatOp F Nat.mul) :
    EIO Failure (NatOp F Nat.shiftLeft) := do
  let ⟨hn⟩ ← natAt F mul.nat
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.shiftLeft mul.nat

/-- `Nat.shiftRight` at `pos` -/
def verifyShiftRight (pos : Nat) (div : NatOp F Nat.div) :
    EIO Failure (NatOp F Nat.shiftRight) := do
  let ⟨hn⟩ ← natAt F div.nat
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.shiftRight div.nat

/-- `Nat.beq` at `pos` -/
def verifyBeq (t : Table) (pos : Nat) :
    EIO Failure (BoolOp F Nat.beq) := do
  let ⟨p, hn⟩ ← natSpec F t
  let bool ← t.ind ``Bool
  let ⟨hbool⟩ ← inductiveSig F Bool.sig bool
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.beq p

/-- `Nat.ble` at `pos` -/
def verifyBle (t : Table) (pos : Nat) :
    EIO Failure (BoolOp F Nat.ble) := do
  let ⟨p, hn⟩ ← natSpec F t
  let bool ← t.ind ``Bool
  let ⟨hbool⟩ ← inductiveSig F Bool.sig bool
  let ⟨hop⟩ ← constDef F pos
  verify_literal% Nat.ble p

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

def verify (hd : Decide.DecLe F C) (pos : Nat) (sub : NatOp F Nat.sub) :
    EIO Failure (NatOp F Nat.div) := do
  let ⟨hop⟩ ← constDef F pos
  let ⟨h⟩ ← Fuel.verify F C hints hd (fuelRec C pos) sub (f := HDiv.hDiv) (by simulate_fuel Nat.div)
  pure ⟨C.Nat, pos, NatOpSpec.ofFEq h.natSpec hop h.eq⟩

end Div

namespace Mod

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec : Fuel.Rec where
  pos := C.«Nat.modCore.go»
  entry := FExpr.Nat.modCore C
  step r := r
  base x := x

def verify (hd : Decide.DecLe F C) (pos : Nat) (sub : NatOp F Nat.sub) :
    EIO Failure (NatOp F Nat.mod) := do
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
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) :
    EIO Failure (NatOp F Nat.gcd) := do
  let ⟨hn⟩ ← natAt F C.Nat
  let ⟨hbeq⟩ ← beq.at F C.Nat C.Bool
  let ⟨hmod⟩ ← mod.at F C.Nat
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
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) (div : NatOp F Nat.div)
    (add : NatOp F Nat.add) :
    EIO Failure (NatOp F (Nat.bitwise fl)) := do
  let ⟨hn⟩ ← natAt F C.Nat
  let ⟨hbeq⟩ ← beq.at F C.Nat C.Bool
  let ⟨hmod⟩ ← mod.at F C.Nat
  let ⟨hdiv⟩ ← div.at F C.Nat
  let ⟨hadd⟩ ← add.at F C.Nat
  let ⟨hop⟩ ← constDef F pos
  let ⟨hf⟩ ← Fuel.check F C hints
  let ⟨hfix⟩ ← NatFix.check F C hints beq.pos
  let fn ← functional F C
  verify_fix% Nat.bitwise (FExpr.app fn f)

@[no_expose]
def verifyLand (C : LandConsts) (hints : PArray Export.Hints) (hd : Decide.DecEqNat F C)
    (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) (div : NatOp F Nat.div)
    (add : NatOp F Nat.add) :
    EIO Failure (NatOp F Nat.land) :=
  verify F C hints (FExpr.Bool.and C) and hd hdb hde pos beq mod div add

@[no_expose]
def verifyLor (C : LorConsts) (hints : PArray Export.Hints) (hd : Decide.DecEqNat F C)
    (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) (div : NatOp F Nat.div)
    (add : NatOp F Nat.add) :
    EIO Failure (NatOp F Nat.lor) :=
  verify F C hints (FExpr.Bool.or C) or hd hdb hde pos beq mod div add

@[no_expose]
def verifyXor (C : XorConsts) (hints : PArray Export.Hints) (hd : Decide.DecEqNat F C)
    (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) (div : NatOp F Nat.div)
    (add : NatOp F Nat.add) :
    EIO Failure (NatOp F Nat.xor) :=
  verify F C hints
    (FExpr.bne C (bool C.Bool)
      (FExpr.instBEqOfDecidableEq C (bool C.Bool) (.const C.instDecidableEqBool #[])))
    bne hd hdb hde pos beq mod div add

end Bitwise

end Metalean.Checker.Fast
