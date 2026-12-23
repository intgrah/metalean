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
def decideBool (C : Decide.EqBoolConsts) (P β yes no : FExpr) : FExpr :=
  let Q := FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true)
  FExpr.dite C (FExpr.Decidable C P) Q
    (FExpr.instDecidableEqBool C β (boolLit C.Bool true))
    (.lam Q (FExpr.Decidable.ofBool C true P (.app yes (.bvar 0))))
    (.lam (FExpr.Not C Q) (FExpr.Decidable.ofBool C false P (.app no (.bvar 0))))

variable (F : FEnv) (hints : PArray Export.Hints)

def verifyDecLe (D : Decide.LeConsts) (t : Table) (ble : Op F Nat.ble) :
    OptionT BaseIO (PLift (DecLe F D)) := do
  let C : Decide.EqBoolConsts := ⟨⟨D.toConsts, ble.layout.2.2⟩, ← t.const ``instDecidableEqBool⟩
  let q ← decidableProof F hints
    (FExpr.instDecidableEqBool C (boolLit C.Bool false) (boolLit C.Bool true))
  let R : Decision := {
    C := C.toBoolConsts
    relation := FExpr.Nat.le D
    negative β := FExpr.Not D (FExpr.Eq D (bool C.Bool) β (boolLit C.Bool true))
    branch := decideBool C
    decision := D.«Nat.decLe»
    yes := ← t.const ``Nat.le_of_ble_eq_true
    no := ← t.const ``Nat.not_le_of_not_ble_eq_true
    witness v := cond v (FExpr.Eq.refl D (bool C.Bool) (boolLit C.Bool true)) q
  }
  let ⟨hop⟩ ← ble.at F (D.Nat, D.Nat, C.Bool)
  let ⟨he⟩ ← Decision.verify F hints R ble.pos hop
  let ⟨hd⟩ ← Dite.check F hints D
  pure ⟨fun x y => (he x y).reduces hd⟩

end Decide.Inductive

end Metalean.Checker.UnsafeFast
