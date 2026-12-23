/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Reflect

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

open Frontend (Table)

structure Decide.Consts where
  protected Nat : ℕ
  protected dite : ℕ
  protected Decidable : ℕ
  protected Eq : ℕ
  protected False : ℕ

structure Decide.LeConsts extends Decide.Consts where
  protected «Nat.le» : ℕ
  protected «Nat.decLe» : ℕ

def Decide.LeConsts.resolve (t : Table) : Option Decide.LeConsts := do
  pure ⟨⟨← t.ind ``Nat, ← t.const ``dite, ← t.ind ``Decidable, ← t.ind ``Eq, ← t.ind ``False⟩,
    ← t.ind ``Nat.le, ← t.const ``Nat.decLe⟩

instance : CoeOut Decide.LeConsts Decide.Consts := ⟨Decide.LeConsts.toConsts⟩

structure Decide.EqNatConsts extends Decide.Consts where
  protected instDecidableEqNat : ℕ

instance : CoeOut Decide.EqNatConsts Decide.Consts := ⟨Decide.EqNatConsts.toConsts⟩

structure Decide.BoolConsts extends Decide.Consts where
  protected Bool : ℕ

instance : CoeOut Decide.BoolConsts Decide.Consts := ⟨Decide.BoolConsts.toConsts⟩

structure Decide.EqBoolConsts extends Decide.BoolConsts where
  protected instDecidableEqBool : ℕ

instance : CoeOut Decide.EqBoolConsts Decide.BoolConsts := ⟨Decide.EqBoolConsts.toBoolConsts⟩

structure Decide.DecideConsts extends Decide.EqNatConsts, Decide.BoolConsts where
  protected «Decidable.decide» : ℕ

instance : CoeOut Decide.DecideConsts Decide.EqNatConsts := ⟨Decide.DecideConsts.toEqNatConsts⟩

namespace FExpr

section

variable (D : Decide.Consts)

/-- `Not` -/
@[fexpr_unfold]
protected def Not (p : FExpr) : FExpr :=
  .forallE p (.ind D.False 0 #[] #[] #[] #[])

@[fexpr_unfold] protected def Eq (α a b : FExpr) : FExpr :=
  .ind D.Eq 0 #[.succ .zero] #[α, a] #[] #[b]

@[fexpr_unfold] protected def Eq.refl (α a : FExpr) : FExpr :=
  .ctor D.Eq 0 0 #[.succ .zero] #[α, a] #[] #[] #[]

@[fexpr_unfold] protected def Decidable (p : FExpr) : FExpr :=
  .ind D.Decidable 0 #[] #[p] #[] #[]

@[fexpr_unfold] protected def dite (α p d onTrue onFalse : FExpr) : FExpr :=
  .appList (.const D.dite #[.succ .zero]) [α, p, d, onTrue, onFalse]

end

variable (L : Decide.LeConsts) (N : Decide.EqNatConsts) (B : Decide.EqBoolConsts)
  (D : Decide.DecideConsts)

@[fexpr_unfold] protected def Nat.le (a b : FExpr) : FExpr :=
  .ind L.«Nat.le» 0 #[] #[a] #[] #[b]

@[fexpr_unfold] protected def Nat.decLe := op₂ L.«Nat.decLe»

@[fexpr_unfold] protected def instDecidableEqNat := op₂ N.instDecidableEqNat

@[fexpr_unfold] protected def instDecidableEqBool := op₂ B.instDecidableEqBool

@[fexpr_unfold] protected def Decidable.decide := op₂ D.«Decidable.decide»

end FExpr

namespace Decide

variable (F : FEnv)

def Consts.natSpec (D : Consts) : Option (PLift (NatSpec F D.Nat)) := do
  natAt F D.Nat

def checkBools {P : Bool → Prop} (c : ∀ v, OptionT BaseIO (PLift (P v))) :
    OptionT BaseIO (PLift (∀ v, P v)) := do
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

end Metalean.Checker.UnsafeFast
