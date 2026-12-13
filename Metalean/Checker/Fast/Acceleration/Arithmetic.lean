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

structure Mod.Consts extends toFuel : Fuel.Consts where
  protected Nat_modCore : Nat
  protected Nat_modCore_go : Nat

structure Gcd.Consts extends toNatFix : NatFix.Consts where
  protected Nat_gcd__unary : Nat
  protected Nat_mod_lt : Nat
  protected Nat_zero_lt_of_ne_zero : Nat

structure Bitwise.Consts extends toNatFix : NatFix.Consts, toDecideConsts : Decide.DecideConsts where
  protected Nat_bitwise__unary : Nat
  protected Nat_bitwise_rec_lemma : Nat

structure Bitwise.LandConsts extends toBitwise : Bitwise.Consts where
  protected Bool_and : Nat

structure Bitwise.LorConsts extends toBitwise : Bitwise.Consts where
  protected Bool_or : Nat

structure Bitwise.XorConsts extends toBitwise : Bitwise.Consts where
  protected bne : Nat
  protected instBEqOfDecidableEq : Nat

namespace FExpr

@[fexpr_unfold]
protected def Nat.pred (pos : Nat) (x : FExpr) : FExpr :=
  .app (.const pos #[]) x

@[fexpr_unfold]
protected def Nat.modCore (C : Mod.Consts) (x y : FExpr) : FExpr :=
  .appList (.const C.Nat_modCore #[]) [x, y]

@[fexpr_unfold]
protected def Nat.mod_lt (C : Gcd.Consts) (x y h : FExpr) : FExpr :=
  .appList (.const C.Nat_mod_lt #[]) [x, y, h]

@[fexpr_unfold]
protected def Nat.zero_lt_of_ne_zero (C : Gcd.Consts) (a h : FExpr) : FExpr :=
  .appList (.const C.Nat_zero_lt_of_ne_zero #[]) [a, h]

@[fexpr_unfold]
protected def Nat.bitwise_rec_lemma (C : Bitwise.Consts) (n h : FExpr) : FExpr :=
  .appList (.const C.Nat_bitwise_rec_lemma #[]) [n, h]

@[fexpr_unfold]
protected def Bool.and (C : Bitwise.LandConsts) : FExpr :=
  .const C.Bool_and #[]

@[fexpr_unfold]
protected def Bool.or (C : Bitwise.LorConsts) : FExpr :=
  .const C.Bool_or #[]

/-- `bne` at `Type` -/
@[fexpr_unfold]
protected def bne (C : Bitwise.XorConsts) (α inst : FExpr) : FExpr :=
  .appList (.const C.bne #[.zero]) [α, inst]

/-- `instBEqOfDecidableEq` at `Type` -/
@[fexpr_unfold]
protected def instBEqOfDecidableEq (C : Bitwise.XorConsts) (α d : FExpr) : FExpr :=
  .appList (.const C.instBEqOfDecidableEq #[.zero]) [α, d]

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

structure Consts extends toFuel : Fuel.Consts where
  protected Nat_div_go : Nat

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

def Consts.resolve (t : Table) : Except Failure Consts := do
  pure { toFuel := ← Fuel.Consts.resolve t, Nat_div_go := ← t.const ``Nat.div.go }

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec (pos : Nat) : Fuel.Rec where
  pos := C.Nat_div_go
  entry := op₂ pos
  step := succ C.Nat_
  base _ := zero C.Nat_

def verify (hd : Decide.DecLe F C) (pos : Nat) (sub : NatOp F Nat.sub) :
    EIO Failure (NatOp F Nat.div) := do
  let ⟨hop⟩ ← constDef F pos
  let ⟨h⟩ ← Fuel.verify F C hints hd (fuelRec C pos) sub (f := HDiv.hDiv) (by simulate_fuel Nat.div)
  pure ⟨C.Nat_, pos, NatOpSpec.ofFEq h.natSpec hop h.eq⟩

end Div

namespace Mod

instance : CoeOut Consts Fuel.Consts := ⟨Consts.toFuel⟩

def Consts.resolve (t : Table) : Except Failure Consts := do
  pure {
    toFuel := ← Fuel.Consts.resolve t
    Nat_modCore := ← t.const ``Nat.modCore
    Nat_modCore_go := ← t.const ``Nat.modCore.go }

variable (F : FEnv) (C : Consts) (hints : PArray Export.Hints)

def fuelRec : Fuel.Rec where
  pos := C.Nat_modCore_go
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

def Consts.resolve (t : Table) : Except Failure Consts := do
  pure {
    toNatFix := ← NatFix.Consts.resolve t
    Nat_gcd__unary := ← t.const ``Nat.gcd._unary
    Nat_mod_lt := ← t.const ``Nat.mod_lt
    Nat_zero_lt_of_ne_zero := ← t.const ``Nat.zero_lt_of_ne_zero }

variable (F : FEnv) (C : Consts)

/-- The functional `G` of `Nat.gcd._unary = WellFounded.Nat.fix h G` -/
def functional : Except Failure FExpr :=
  match F[C.Nat_gcd__unary]? with
  | some (.def 0 _ (.appList (.const _ _) [_, _, _, G])) => pure G
  | _ => throw .internal

variable (hints : PArray Export.Hints)

def verify (hd : Decide.DecEqNat F C) (hdb : Decide.DecEqBool F C) (pos : Nat)
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) :
    EIO Failure (NatOp F Nat.gcd) := do
  let ⟨hn⟩ ← natAt F C.Nat_
  let ⟨hbeq⟩ ← beq.at F C.Nat_ C.Bool_
  let ⟨hmod⟩ ← mod.at F C.Nat_
  let ⟨hop⟩ ← constDef F pos
  let ⟨hf⟩ ← Fuel.check F C hints
  let ⟨hfix⟩ ← NatFix.check F C hints beq.pos
  let G ← functional F C
  verify_fix% Nat.gcd G

end Gcd

namespace Bitwise

instance : CoeOut Consts NatFix.Consts := ⟨Consts.toNatFix⟩

instance : CoeOut Consts Decide.DecideConsts := ⟨Consts.toDecideConsts⟩

def Consts.resolve (t : Table) : Except Failure Consts := do
  pure {
    toNatFix := ← NatFix.Consts.resolve t
    Decidable_decide := ← t.const ``Decidable.decide
    Nat_bitwise__unary := ← t.const ``Nat.bitwise._unary
    Nat_bitwise_rec_lemma := ← t.const ``Nat.bitwise_rec_lemma }

instance : CoeOut LandConsts Consts := ⟨LandConsts.toBitwise⟩

def LandConsts.resolve (t : Table) : Except Failure LandConsts := do
  pure { toBitwise := ← Consts.resolve t, Bool_and := ← t.const ``Bool.and }

instance : CoeOut LorConsts Consts := ⟨LorConsts.toBitwise⟩

def LorConsts.resolve (t : Table) : Except Failure LorConsts := do
  pure { toBitwise := ← Consts.resolve t, Bool_or := ← t.const ``Bool.or }

instance : CoeOut XorConsts Consts := ⟨XorConsts.toBitwise⟩

def XorConsts.resolve (t : Table) : Except Failure XorConsts := do
  pure {
    toBitwise := ← Consts.resolve t
    bne := ← t.const ``bne
    instBEqOfDecidableEq := ← t.const ``instBEqOfDecidableEq }

variable (F : FEnv) (C : Consts)

/-- The functional `fun f => G f` of `Nat.bitwise._unary = fun f => WellFounded.Nat.fix h (G f)` -/
def functional : Except Failure FExpr :=
  match F[C.Nat_bitwise__unary]? with
  | some (.def 0 _ (.lam t (.appList (.const _ _) [_, _, _, G]))) => pure (.lam t G)
  | _ => throw .internal

variable (hints : PArray Export.Hints)

def verify (f : FExpr) (fl : Bool → Bool → Bool) (hd : Decide.DecEqNat F C)
    (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
    (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) (div : NatOp F Nat.div)
    (add : NatOp F Nat.add) :
    EIO Failure (NatOp F (Nat.bitwise fl)) := do
  let ⟨hn⟩ ← natAt F C.Nat_
  let ⟨hbeq⟩ ← beq.at F C.Nat_ C.Bool_
  let ⟨hmod⟩ ← mod.at F C.Nat_
  let ⟨hdiv⟩ ← div.at F C.Nat_
  let ⟨hadd⟩ ← add.at F C.Nat_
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
    (FExpr.bne C (bool C.Bool_)
      (FExpr.instBEqOfDecidableEq C (bool C.Bool_) (.const C.instDecidableEqBool #[])))
    bne hd hdb hde pos beq mod div add

end Bitwise

end Metalean.Checker.Fast
