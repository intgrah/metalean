/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Decide.Inductive.Basic

@[expose] public section

namespace Metalean.Checker.Fast

open FExpr

open Frontend (Failure Table)

namespace Decide.Inductive.Le

accel_constants Consts extends toLeConsts : Decide.LeConsts, toEqBoolConsts : Decide.EqBoolConsts
  [Nat.ble, Nat.le_of_ble_eq_true, Nat.not_le_of_not_ble_eq_true]

instance : CoeOut Consts Decide.LeConsts := ⟨Consts.toLeConsts⟩

end Decide.Inductive.Le

namespace FExpr

variable (C : Decide.Inductive.Le.Consts)

accel_builder Nat.le_of_ble_eq_true in C (a b)
accel_builder Nat.not_le_of_not_ble_eq_true in C (a b)

end FExpr

namespace Decide.Inductive.Le

variable (F : FEnv) (hints : PArray Export.Hints) (C : Consts)

@[fexpr_unfold]
def decideBool (P β yes no : FExpr) : FExpr :=
  let Q := FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true)
  FExpr.dite C (FExpr.Decidable C P) Q
    (FExpr.instDecidableEqBool C.toEqBoolConsts β (boolLit C.Bool true))
    (.lam Q (FExpr.Decidable.ofBool C true P (.app yes (.bvar 0))))
    (.lam (FExpr.Not C Q) (FExpr.Decidable.ofBool C false P (.app no (.bvar 0))))

@[fexpr_unfold]
def yesTy (P β : FExpr) : FExpr :=
  .forallE (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true)) P

@[fexpr_unfold]
def noTy (P β : FExpr) : FExpr :=
  .forallE (FExpr.Not C (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true))) (FExpr.Not C P)

decision_rules (FExpr.Nat.le C y x) (FExpr.Nat.decLe C y x) (op₂ C.«Nat.ble» y x)
  via decideBool FExpr.Nat.le_of_ble_eq_true FExpr.Nat.not_le_of_not_ble_eq_true

def witness (q : FExpr) (v : Bool) : Schema :=
  schema% ⊢ cond v (FExpr.Eq.refl C (bool C.Bool) (boolLit C.Bool true)) q :
    cond v (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true))
      (FExpr.Not C (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true)))

def decideLit (v : Bool) : Schema :=
  schema% (P : prop)
      (yes : yesTy C P (boolLit C.Bool v)) (no : noTy C P (boolLit C.Bool v))
      (r : cond v (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true))
        (FExpr.Not C (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true)))) ⊢
    decideBool C P (boolLit C.Bool v) yes no ≡
      FExpr.Decidable.ofBool C v P (.app (cond v yes no) r) :
    FExpr.Decidable C P

def proofType (v : Bool) : Schema :=
  schema% (P : prop)
      (yes : yesTy C P (boolLit C.Bool v)) (no : noTy C P (boolLit C.Bool v))
      (r : cond v (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true))
        (FExpr.Not C (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true)))) ⊢
    .app (cond v yes no) r : cond v P (FExpr.Not C P)

schema_bundle Spec check [C] (q : FExpr)
  [propType C, unfold C, yesType C, noType C, yesCongr C, noCongr C, decideCongr C,
    fun v => witness C q v, fun v => decideLit C v, fun v => proofType C v]

variable {F C} {q : FExpr} {ζ : Sigs} {E : Env ζ}

theorem Spec.lit (h : Spec F C q) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    {P yes no r : FExpr} (v : Bool) (hP : FEq E P P prop)
    (hyes : FEq E yes yes (yesTy C P (boolLit C.Bool v)))
    (hno : FEq E no no (noTy C P (boolLit C.Bool v)))
    (hr : FEq E r r
      (cond v (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true))
        (FExpr.Not C (FExpr.Eq C (bool C.Bool) (boolLit C.Bool v) (boolLit C.Bool true))))) :
    FEq E (decideBool C P (boolLit C.Bool v) yes no)
      (FExpr.Decidable.ofBool C v P (.app (cond v yes no) r)) (FExpr.Decidable C P) ∧
    FEq E (.app (cond v yes no) r) (.app (cond v yes no) r) (cond v P (FExpr.Not C P)) := by
  have hd := h.decideLit v
  have hp := h.proofType v
  cases v <;>
  · apply_schema c := hd using hP, hyes, hno, hr
    apply_schema hty := hp using hP, hyes, hno, hr
    exact ⟨c, hty⟩

theorem Spec.eval (h : Spec F C q) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    (hn : NatSpec F C.Nat) (hble : OpSpec F Nat.ble (C.Nat, C.Nat, C.Bool) C.«Nat.ble») (b a : Nat) :
    FEq E (FExpr.Nat.le C (.natLit C.Nat b) (.natLit C.Nat a)) (FExpr.Nat.le C (.natLit C.Nat b) (.natLit C.Nat a))
      prop ∧
    ∃ p : FExpr,
      FEq E (FExpr.Nat.decLe C (.natLit C.Nat b) (.natLit C.Nat a))
        (FExpr.Decidable.ofBool C (Nat.ble b a) (FExpr.Nat.le C (.natLit C.Nat b) (.natLit C.Nat a)) p)
        (FExpr.Decidable C (FExpr.Nat.le C (.natLit C.Nat b) (.natLit C.Nat a))) ∧
      FEq E p p (cond (Nat.ble b a) (FExpr.Nat.le C (.natLit C.Nat b) (.natLit C.Nat a))
        (FExpr.Not C (FExpr.Nat.le C (.natLit C.Nat b) (.natLit C.Nat a)))) := by
  have hB := FEq.natLit hF hn b
  have hA := FEq.natLit hF hn a
  have hβ := hble.eq hF hE b a
  apply_schema hP := h.propType using hB, hA
  apply_schema hyes := h.yesType using hB, hA
  apply_schema hno := h.noType using hB, hA
  apply_schema hyesT := h.yesCongr using hB, hA, hβ
  apply_schema hnoT := h.noCongr using hB, hA, hβ
  apply_schema c₁ := h.unfold using hB, hA
  apply_schema c₂ := h.decideCongr using hP, hβ, hyes, hno
  have hr := Schema.Spec.closed (h.witness (Nat.ble b a)) hF hE
  have ⟨c₃, hp⟩ := h.lit hF hE (Nat.ble b a) hP (hyes.conv hyesT) (hno.conv hnoT) hr
  exact ⟨hP, _, c₁.trans (c₂.trans c₃), hp⟩

theorem Spec.decLe (h : Spec F C q) (hd : Dite.Spec F C) (hn : NatSpec F C.Nat)
    (hble : OpSpec F Nat.ble (C.Nat, C.Nat, C.Bool) C.«Nat.ble») :
    DecLe F C.toLeConsts := by
  intro b a _ _ hF hE _ _ ht he
  have ⟨hP, p, hdec, hp⟩ := h.eval hF hE hn hble b a
  exact ⟨p, hp, hd.reduces hF hE (Nat.ble b a) hP ht he hdec hp⟩

end Le

variable (F : FEnv) (hints : PArray Export.Hints)

def verifyDecLe (D : Decide.LeConsts) (t : Table) (ble : Op F Nat.ble) :
    EIO Failure (PLift (DecLe F D)) := do
  let ⟨hn⟩ ← D.natSpec F
  let C : Le.Consts := { D with
    Bool := ble.layout.2.2
    «Nat.ble» := ble.pos
    instDecidableEqBool := ← t.const ``instDecidableEqBool
    «Nat.le_of_ble_eq_true» := ← t.const ``Nat.le_of_ble_eq_true
    «Nat.not_le_of_not_ble_eq_true» := ← t.const ``Nat.not_le_of_not_ble_eq_true }
  let q ← decidableProof F hints
    (FExpr.instDecidableEqBool C.toEqBoolConsts (boolLit C.Bool false) (boolLit C.Bool true))
  let ⟨h⟩ ← Le.check F hints C q
  let ⟨hd⟩ ← Dite.check F hints C
  let ⟨hble⟩ ← ble.at F (C.Nat, C.Nat, C.Bool)
  pure ⟨h.decLe hd hn hble⟩

end Decide.Inductive

end Metalean.Checker.Fast
