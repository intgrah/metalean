/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Inductive.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

open Frontend (Table)

namespace Decide.Inductive

@[fexpr_unfold]
def decEqMatch (C : Decide.BoolConsts) (pos : Nat) (P β yes no : FExpr) : FExpr :=
  let motive := .lam (bool C.Bool) (FExpr.Decidable C P)
  let onTrue := .lam (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true))
    (FExpr.Decidable.ofBool C true P (.app yes (.bvar 0)))
  let onFalse := .lam (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool false))
    (FExpr.Decidable.ofBool C false P (.app no (.bvar 0)))
  .appList (.const pos #[.succ .zero]) [motive, β, onTrue, onFalse]

variable (F : FEnv) (hints : PArray Export.Hints)

set_option linter.auxLemma false in
def evaluateEqNat (D : Decide.EqNatConsts) (t : Table) (beq : Op F Nat.beq) (b : Nat) :
    OptionT BaseIO (PLift (∀ x y, Evaluates F D
      (FExpr.Eq D (nat D.Nat) (.natLit D.Nat x) (.natLit D.Nat y))
      (FExpr.instDecidableEqNat D (.natLit D.Nat x) (.natLit D.Nat y)) (Nat.beq x y))) := do
  let C : Decide.BoolConsts := ⟨D.toConsts, b⟩
  let R : Decision := {
    C
    relation := FExpr.Eq D (nat D.Nat)
    negative β := FExpr.Eq D (bool b) β (boolLit b false)
    branch := decEqMatch C (← t.const ``Nat.decEq.match_1)
    decision := D.instDecidableEqNat
    yes := ← t.const ``Nat.eq_of_beq_eq_true
    no := ← t.const ``Nat.ne_of_beq_eq_false
    witness v := FExpr.Eq.refl D (bool b) (boolLit b v)
  }
  let ⟨hop⟩ ← beq.at F (D.Nat, D.Nat, b)
  Decision.verify F hints R beq.pos hop

def verifyDecEqNat (D : Decide.EqNatConsts) (t : Table) (beq : Op F Nat.beq) :
    OptionT BaseIO (PLift (DecEqNat F D)) := do
  let ⟨he⟩ ← evaluateEqNat F hints D t beq beq.layout.2.2
  let ⟨hd⟩ ← Dite.check F hints D
  pure ⟨fun a b => (he a b).reduces hd⟩

end Decide.Inductive

end Metalean.Checker.UnsafeFast
