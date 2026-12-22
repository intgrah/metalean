/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Basic

@[expose] public section

namespace Metalean

@[reducible] protected def Nat.le.refl.sig : CtorSig where
  nfields := 0
  nposFields := 0

@[reducible] protected def Nat.le.step.sig : CtorSig where
  nfields := 1
  nposFields := 1

/-- `Nat.le (n : Nat) : Nat → Prop` -/
@[reducible] protected def Nat.le.sig : IndSig where
  nlevels := 0
  nparams := 1
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 1
  nctors _ := 2
  ctors _
    | 0 => Nat.le.refl.sig
    | 1 => Nat.le.step.sig
  isImpredicative := true
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := false
  fields _
    | 0 => ![]
    | 1 => ![.leaf 0]

@[reducible] protected def False.sig : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 0
  ctors _ := Fin.elim0
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _ := nofun

@[reducible] protected def Decidable.isFalse.sig : CtorSig where
  nfields := 1
  nposFields := 0

@[reducible] protected def Decidable.isTrue.sig : CtorSig where
  nfields := 1
  nposFields := 0

/-- `Decidable (p : Prop)` with `isFalse` and `isTrue` -/
@[reducible] protected def Decidable.sig : IndSig where
  nlevels := 0
  nparams := 1
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => Decidable.isFalse.sig
    | 1 => Decidable.isTrue.sig
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _
    | 0 => ![]
    | 1 => ![]

@[reducible] protected def PSigma.mk.sig : CtorSig where
  nfields := 1
  nposFields := 1

/-- `PSigma.{u, v} (α : Sort u) (β : α → Sort v)` -/
@[reducible] protected def PSigma.sig : IndSig where
  nlevels := 2
  nparams := 1
  nnestables := 1
  arity _ := 1
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := PSigma.mk.sig
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _ _ := ![.input 0]

namespace Expr

variable {ζ : Sigs} {ℓ n : Nat}

abbrev false (η : Head ζ (.inductive False.sig)) : Expr ζ ℓ n :=
  .ind η 0 ![] ![] nofun ![]

abbrev not (η : Head ζ (.inductive False.sig)) (p : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .forallE p (Expr.false η)

abbrev eq (η : Head ζ (.inductive Eq.sig)) (l : Level ℓ) (α a b : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .ind η 0 ![l] ![α, a] nofun ![b]

abbrev decidable (η : Head ζ (.inductive Decidable.sig)) (p : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .ind η 0 ![] ![p] nofun ![]

/-- `isFalse h` or `isTrue h` -/
@[simp] def ofBool (η : Head ζ (.inductive Decidable.sig)) (p h : Expr ζ ℓ n) :
    Bool → Expr ζ ℓ n
  | .false => .ctor η 0 0 ![] ![p] nofun ![h] ![]
  | .true => .ctor η 0 1 ![] ![p] nofun ![h] ![]

variable {kd : ConstKind}

/-- `dite.{1} α P d t e` -/
abbrev dite (ηDite : Head ζ (.const kd 1)) (α P d t e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .appList (.const ηDite ![.succ .zero]) [α, P, d, t, e]

end Expr

end Metalean
