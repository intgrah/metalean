/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Reflect

@[expose] public section

namespace Metalean.Checker.Fast

open FExpr

open Frontend (Failure Table)

namespace Decide

accel_constants Consts [Nat, dite, Decidable, Eq, False] resolving []

accel_constants LeConsts extends toConsts : Consts [Nat.le, Nat.decLe] resolving []

instance : CoeOut LeConsts Consts := ⟨LeConsts.toConsts⟩

accel_constants EqNatConsts extends toConsts : Consts [instDecidableEqNat]

instance : CoeOut EqNatConsts Consts := ⟨EqNatConsts.toConsts⟩

accel_constants BoolConsts extends toConsts : Consts [Bool]

instance : CoeOut BoolConsts Consts := ⟨BoolConsts.toConsts⟩

accel_constants EqBoolConsts extends toBoolConsts : BoolConsts [instDecidableEqBool]

instance : CoeOut EqBoolConsts BoolConsts := ⟨EqBoolConsts.toBoolConsts⟩

accel_constants DecideConsts extends toEqNatConsts : EqNatConsts, toBoolConsts : BoolConsts
  [Decidable.decide]

instance : CoeOut DecideConsts EqNatConsts := ⟨DecideConsts.toEqNatConsts⟩

end Decide

namespace FExpr

section

variable (D : Decide.Consts)

accel_builder False in D ()

/-- `Not` -/
@[fexpr_unfold]
protected def Not (p : FExpr) : FExpr :=
  .forallE p (FExpr.False D)

accel_builder Eq in D (α a b)
accel_builder Eq.refl in D (α a)
accel_builder Decidable in D (p)
accel_builder dite in D (α p d onTrue onFalse)

end

variable (L : Decide.LeConsts) (N : Decide.EqNatConsts) (B : Decide.EqBoolConsts)
  (D : Decide.DecideConsts)

accel_builder Nat.le in L (a b)
accel_builder Nat.decLe in L (a b)
accel_builder instDecidableEqNat in N (a b)
accel_builder instDecidableEqBool in B (a b)
accel_builder Decidable.decide in D (p d)

end FExpr

namespace Decide

variable (F : FEnv)

def Consts.natSpec (D : Consts) : Except Failure (PLift (NatSpec F D.Nat)) := do
  natAt F D.Nat

def checkBools {P : Bool → Prop} (c : ∀ v, EIO Failure (PLift (P v))) :
    EIO Failure (PLift (∀ v, P v)) := do
  let ⟨hf⟩ ← c false
  let ⟨ht⟩ ← c true
  pure ⟨fun
    | false => hf
    | true => ht⟩

def boolLitType (b : Nat) (v : Bool) : Schema :=
  schema% ⊢ boolLit b v : bool b

def Reduces (D : Consts) (P d : FExpr) (holds : Bool) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  EnvWF E →
  ∀ ⦃t e : FExpr⦄,
  FEq E t t (.forallE P (nat D.Nat)) →
  FEq E e e (.forallE (FExpr.Not D P) (nat D.Nat)) →
  ∃ h : FExpr, FEq E h h (cond holds P (FExpr.Not D P)) ∧
    FEq E (FExpr.dite D (nat D.Nat) P d t e) (.app (cond holds t e) h) (nat D.Nat)

def DecLe (D : LeConsts) : Prop :=
  ∀ b a : Nat,
  Reduces F D (FExpr.Nat.le D (.natLit D.Nat b) (.natLit D.Nat a))
    (FExpr.Nat.decLe D (.natLit D.Nat b) (.natLit D.Nat a)) (decide (b ≤ a))

def DecEqNat (D : EqNatConsts) : Prop :=
  ∀ a b : Nat,
  Reduces F D (FExpr.Eq D (nat D.Nat) (.natLit D.Nat a) (.natLit D.Nat b))
    (FExpr.instDecidableEqNat D (.natLit D.Nat a) (.natLit D.Nat b)) (a == b)

def DecEqBool (D : EqBoolConsts) : Prop :=
  ∀ β γ : Bool,
  Reduces F D (FExpr.Eq D (bool D.Bool) (boolLit D.Bool β) (boolLit D.Bool γ))
    (FExpr.instDecidableEqBool D (boolLit D.Bool β) (boolLit D.Bool γ)) (β == γ)

def DecideEqNat (D : DecideConsts) : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄,
  FEnv.Denotes F E →
  EnvWF E →
  ∀ a b : Nat,
  FEq E
    (FExpr.Decidable.decide D (FExpr.Eq D (nat D.Nat) (.natLit D.Nat a) (.natLit D.Nat b))
      (FExpr.instDecidableEqNat D (.natLit D.Nat a) (.natLit D.Nat b)))
    (boolLit D.Bool (a == b)) (bool D.Bool)

end Decide

end Metalean.Checker.Fast
