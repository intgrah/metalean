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

namespace Decide.Inductive.EqNat

set_option linter.auxLemma false in
accel_constants Consts extends toEqNatConsts : Decide.EqNatConsts, toBoolConsts : Decide.BoolConsts
  [Nat.beq, Nat.decEq.match_1, Nat.eq_of_beq_eq_true, Nat.ne_of_beq_eq_false]

instance : CoeOut Consts Decide.EqNatConsts := ⟨Consts.toEqNatConsts⟩

end Decide.Inductive.EqNat

namespace FExpr

variable (C : Decide.Inductive.EqNat.Consts)

accel_builder Nat.eq_of_beq_eq_true in C (a b)
accel_builder Nat.ne_of_beq_eq_false in C (a b)

end FExpr

namespace Decide.Inductive.EqNat

variable (F : FEnv) (hints : PArray Export.Hints) (C : Consts)

@[fexpr_unfold]
def decEqMatch (P β yes no : FExpr) : FExpr :=
  let motive := .lam (bool C.Bool) (FExpr.Decidable C P)
  let onTrue := .lam (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true))
    (FExpr.Decidable.ofBool C true P (.app yes (.bvar 0)))
  let onFalse := .lam (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool false))
    (FExpr.Decidable.ofBool C false P (.app no (.bvar 0)))
  .appList (.const C.«Nat.decEq.match_1» #[.succ .zero]) [motive, β, onTrue, onFalse]

@[fexpr_unfold]
def yesTy (P β : FExpr) : FExpr :=
  .forallE (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool true)) P

@[fexpr_unfold]
def noTy (P β : FExpr) : FExpr :=
  .forallE (FExpr.Eq C (bool C.Bool) β (boolLit C.Bool false)) (FExpr.Not C P)

decision_rules (FExpr.Eq C (nat C.Nat) y x) (FExpr.instDecidableEqNat C y x)
  (op₂ C.«Nat.beq» y x) via decEqMatch FExpr.Nat.eq_of_beq_eq_true FExpr.Nat.ne_of_beq_eq_false

def decideLit (v : Bool) : Schema :=
  schema% (P : prop)
      (yes : yesTy C P (boolLit C.Bool v)) (no : noTy C P (boolLit C.Bool v)) ⊢
    decEqMatch C P (boolLit C.Bool v) yes no ≡
      FExpr.Decidable.ofBool C v P
        (.app (cond v yes no) (FExpr.Eq.refl C (bool C.Bool) (boolLit C.Bool v))) :
    FExpr.Decidable C P

def proofType (v : Bool) : Schema :=
  schema% (P : prop)
      (yes : yesTy C P (boolLit C.Bool v)) (no : noTy C P (boolLit C.Bool v)) ⊢
    .app (cond v yes no) (FExpr.Eq.refl C (bool C.Bool) (boolLit C.Bool v)) :
    cond v P (FExpr.Not C P)

schema_bundle Spec check [C]
  [propType C, unfold C, yesType C, noType C, yesCongr C, noCongr C, decideCongr C,
    fun v => decideLit C v, fun v => proofType C v]

variable {F C} {ζ : Sigs} {E : Env ζ}

theorem Spec.lit (h : Spec F C) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    {P yes no : FExpr} (v : Bool) (hP : FEq E P P prop)
    (hyes : FEq E yes yes (yesTy C P (boolLit C.Bool v)))
    (hno : FEq E no no (noTy C P (boolLit C.Bool v))) :
    FEq E (decEqMatch C P (boolLit C.Bool v) yes no)
      (FExpr.Decidable.ofBool C v P
        (.app (cond v yes no) (FExpr.Eq.refl C (bool C.Bool) (boolLit C.Bool v))))
      (FExpr.Decidable C P) ∧
    FEq E (.app (cond v yes no) (FExpr.Eq.refl C (bool C.Bool) (boolLit C.Bool v)))
      (.app (cond v yes no) (FExpr.Eq.refl C (bool C.Bool) (boolLit C.Bool v)))
      (cond v P (FExpr.Not C P)) := by
  have hd := h.decideLit v
  have hp := h.proofType v
  cases v <;>
  · apply_schema c := hd using hP, hyes, hno
    apply_schema hty := hp using hP, hyes, hno
    exact ⟨c, hty⟩

theorem Spec.eval (h : Spec F C) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    (hn : NatSpec F C.Nat) (hbeq : OpSpec F Nat.beq (C.Nat, C.Nat, C.Bool) C.«Nat.beq») (a b : Nat) :
    FEq E (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat b))
      (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat b)) prop ∧
    ∃ p : FExpr,
      FEq E (FExpr.instDecidableEqNat C (.natLit C.Nat a) (.natLit C.Nat b))
        (FExpr.Decidable.ofBool C (Nat.beq a b) (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat b))
          p)
        (FExpr.Decidable C (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat b))) ∧
      FEq E p p (cond (Nat.beq a b) (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat b))
        (FExpr.Not C (FExpr.Eq C (nat C.Nat) (.natLit C.Nat a) (.natLit C.Nat b)))) := by
  have hA := FEq.natLit hF hn a
  have hB := FEq.natLit hF hn b
  have hβ := hbeq.eq hF hE a b
  apply_schema hP := h.propType using hA, hB
  apply_schema hyes := h.yesType using hA, hB
  apply_schema hno := h.noType using hA, hB
  apply_schema hyesT := h.yesCongr using hA, hB, hβ
  apply_schema hnoT := h.noCongr using hA, hB, hβ
  apply_schema c₁ := h.unfold using hA, hB
  apply_schema c₂ := h.decideCongr using hP, hβ, hyes, hno
  have ⟨c₃, hp⟩ := h.lit hF hE (Nat.beq a b) hP (hyes.conv hyesT) (hno.conv hnoT)
  exact ⟨hP, _, c₁.trans (c₂.trans c₃), hp⟩

theorem Spec.decEqNat (h : Spec F C) (hd : Dite.Spec F C) (hn : NatSpec F C.Nat)
    (hbeq : OpSpec F Nat.beq (C.Nat, C.Nat, C.Bool) C.«Nat.beq») :
    DecEqNat F C.toEqNatConsts := by
  intro a b _ _ hF hE _ _ ht he
  have ⟨hP, p, hdec, hp⟩ := h.eval hF hE hn hbeq a b
  exact ⟨p, hp, hd.reduces hF hE (Nat.beq a b) hP ht he hdec hp⟩

end EqNat

variable (F : FEnv) (hints : PArray Export.Hints)

set_option linter.auxLemma false in
def verifyDecEqNat (D : Decide.EqNatConsts) (t : Table) (beq : Op F Nat.beq) :
    EIO Failure (PLift (DecEqNat F D)) := do
  let ⟨hn⟩ ← D.natSpec F
  let C : EqNat.Consts := { D with
    Bool := beq.layout.2.2
    «Nat.beq» := beq.pos
    «Nat.decEq.match_1» := ← t.const ``Nat.decEq.match_1
    «Nat.eq_of_beq_eq_true» := ← t.const ``Nat.eq_of_beq_eq_true
    «Nat.ne_of_beq_eq_false» := ← t.const ``Nat.ne_of_beq_eq_false }
  let ⟨h⟩ ← EqNat.check F hints C
  let ⟨hd⟩ ← Dite.check F hints C
  let ⟨hbeq⟩ ← beq.at F (C.Nat, C.Nat, C.Bool)
  pure ⟨h.decEqNat hd hn hbeq⟩

end Decide.Inductive

end Metalean.Checker.Fast
