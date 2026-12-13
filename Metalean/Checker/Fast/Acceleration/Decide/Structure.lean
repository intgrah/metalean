/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Decide.Basic

@[expose] public section

namespace Metalean.Checker.Fast

open FExpr

open Frontend (Failure Table)

namespace Decide.Structure

accel_constants Consts extends toBoolConsts : Decide.BoolConsts
  [Bool.Reflects, Decidable.reflects_decide]

instance : CoeOut Consts Decide.BoolConsts := ⟨Consts.toBoolConsts⟩

end Decide.Structure

namespace FExpr

variable (C : Decide.Structure.Consts)

accel_builder Bool.Reflects in C (b p)
accel_builder Decidable.intro in C (p b r)
accel_builder Decidable.reflects_decide in C (p d)

end FExpr

namespace Decide.Structure

variable (F : FEnv) (hints : PArray Export.Hints)

namespace Dite

variable (C : Consts)

def congr := accel_rule% C
  (fun (P : Prop) (d : Decidable P) (t : P → Nat) (e : ¬P → Nat) => @dite Nat P d t e)

def intro := accel_rule% C
  (fun (P : Prop) (β : Bool) (r : Bool.Reflects β P) (t : P → Nat) (e : ¬P → Nat) =>
    @dite Nat P ⟨β, r⟩ t e)

def reflectsCongr := accel_rule% C (fun (P : Prop) (β : Bool) => Bool.Reflects β P)

def lit (v : Bool) : Schema :=
  schema% (P : prop) (r : FExpr.Bool.Reflects C (boolLit C.Bool v) P)
      (t : .forallE P (nat C.Nat)) (e : .forallE (FExpr.Not C P) (nat C.Nat)) ⊢
    FExpr.dite C (nat C.Nat) P (FExpr.Decidable.intro C P (boolLit C.Bool v) r) t e ≡
      .app (cond v t e) r :
    nat C.Nat

def reflectsLit (v : Bool) : Schema :=
  schema% (P : prop) ⊢
    FExpr.Bool.Reflects C (boolLit C.Bool v) P ≡ cond v P (FExpr.Not C P) : prop

schema_bundle Spec check [C]
  [congr C, intro C, reflectsCongr C, fun v => lit C v, fun v => reflectsLit C v]

variable {F C} {ζ : Sigs} {E : Env ζ}

theorem Spec.reduces (h : Spec F C) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    {P d β t e : FExpr} {v : Bool} (hP : FEq E P P prop)
    (ht : FEq E t t (.forallE P (nat C.Nat)))
    (he : FEq E e e (.forallE (FExpr.Not C P) (nat C.Nat)))
    (hd : FEq E d (FExpr.Decidable.intro C P β (FExpr.Decidable.reflects_decide C P d))
      (FExpr.Decidable C P))
    (hr : FEq E (FExpr.Decidable.reflects_decide C P d)
      (FExpr.Decidable.reflects_decide C P d) (FExpr.Bool.Reflects C β P))
    (hβ : FEq E β (boolLit C.Bool v) (bool C.Bool)) :
    ∃ p : FExpr, FEq E p p (cond v P (FExpr.Not C P)) ∧
      FEq E (FExpr.dite C (nat C.Nat) P d t e) (.app (cond v t e) p) (nat C.Nat) := by
  apply_schema c₁ := h.congr using hP, hd, ht, he
  apply_schema c₂ := h.intro using hP, hβ, hr, ht, he
  apply_schema hty := h.reflectsCongr using hP, hβ
  have hr' := hr.conv hty
  have hlit := h.lit v
  have hreflects := h.reflectsLit v
  cases v <;>
  · apply_schema hty' := hreflects using hP
    apply_schema c₃ := hlit using hP, hr', ht, he
    exact ⟨_, hr'.conv hty', c₁.trans (c₂.trans c₃)⟩

end Dite

namespace Le

accel_constants Consts extends toLeConsts : Decide.LeConsts, toBase : Structure.Consts [Nat.ble]

instance : CoeOut Consts Decide.LeConsts := ⟨Consts.toLeConsts⟩

instance : CoeOut Consts Structure.Consts := ⟨Consts.toBase⟩

variable (C : Consts)

decision_rules (FExpr.Nat.le C y x) (FExpr.Nat.decLe C y x) (op₂ C.«Nat.ble» y x)

schema_bundle Spec check [C] [propType C, unfold C, reflects C]

variable {F C}

theorem Spec.decLe (h : Spec F C) (hd : Dite.Spec F C) (hn : NatSpec F C.Nat)
    (hble : OpSpec F Nat.ble (C.Nat, C.Nat, C.Bool) C.«Nat.ble») :
    DecLe F C.toLeConsts := by
  intro b a _ _ hF hE _ _ ht he
  have hB := FEq.natLit hF hn b
  have hA := FEq.natLit hF hn a
  have hβ := hble.eq hF hE b a
  apply_schema hP := h.propType using hB, hA
  apply_schema hdec := h.unfold using hB, hA
  apply_schema hr := h.reflects using hB, hA
  exact hd.reduces hF hE hP ht he hdec hr hβ

end Le

def verifyDecLe (D : Decide.LeConsts) (t : Table) (ble : Op F Nat.ble) :
    EIO Failure (PLift (DecLe F D)) := do
  let ⟨hn⟩ ← D.natSpec F
  let C : Le.Consts := { D with
    Bool := ble.layout.2.2
    «Nat.ble» := ble.pos
    «Bool.Reflects» := ← t.const ``Bool.Reflects
    «Decidable.reflects_decide» := ← t.const ``Decidable.reflects_decide }
  let ⟨h⟩ ← Le.check F hints C
  let ⟨hd⟩ ← Dite.check F hints C
  let ⟨hble⟩ ← ble.at F (C.Nat, C.Nat, C.Bool)
  pure ⟨h.decLe hd hn hble⟩

namespace EqNat

accel_constants Consts extends toEqNatConsts : Decide.EqNatConsts, toBase : Structure.Consts [Nat.beq]

instance : CoeOut Consts Decide.EqNatConsts := ⟨Consts.toEqNatConsts⟩

instance : CoeOut Consts Structure.Consts := ⟨Consts.toBase⟩

variable (C : Consts)

decision_rules (FExpr.Eq C (nat C.Nat) y x) (FExpr.instDecidableEqNat C y x)
  (op₂ C.«Nat.beq» y x)

schema_bundle Spec check [C] [propType C, unfold C, reflects C]

variable {F C}

theorem Spec.decEqNat (h : Spec F C) (hd : Dite.Spec F C) (hn : NatSpec F C.Nat)
    (hbeq : OpSpec F Nat.beq (C.Nat, C.Nat, C.Bool) C.«Nat.beq») :
    DecEqNat F C.toEqNatConsts := by
  intro a b _ _ hF hE _ _ ht he
  have hA := FEq.natLit hF hn a
  have hB := FEq.natLit hF hn b
  have hβ := hbeq.eq hF hE a b
  apply_schema hP := h.propType using hA, hB
  apply_schema hdec := h.unfold using hA, hB
  apply_schema hr := h.reflects using hA, hB
  exact hd.reduces hF hE hP ht he hdec hr hβ

end EqNat

def verifyDecEqNat (D : Decide.EqNatConsts) (t : Table) (beq : Op F Nat.beq) :
    EIO Failure (PLift (DecEqNat F D)) := do
  let ⟨hn⟩ ← D.natSpec F
  let C : EqNat.Consts := { D with
    Bool := beq.layout.2.2
    «Nat.beq» := beq.pos
    «Bool.Reflects» := ← t.const ``Bool.Reflects
    «Decidable.reflects_decide» := ← t.const ``Decidable.reflects_decide }
  let ⟨h⟩ ← EqNat.check F hints C
  let ⟨hd⟩ ← Dite.check F hints C
  let ⟨hbeq⟩ ← beq.at F (C.Nat, C.Nat, C.Bool)
  pure ⟨h.decEqNat hd hn hbeq⟩

namespace EqBool

structure Consts extends toEqBoolConsts : Decide.EqBoolConsts, toBase : Structure.Consts

instance : CoeOut Consts Decide.EqBoolConsts := ⟨Consts.toEqBoolConsts⟩

instance : CoeOut Consts Structure.Consts := ⟨Consts.toBase⟩

variable (C : Consts)

decision_rules literals
  (FExpr.Eq C (bool C.Bool) (boolLit C.Bool β) (boolLit C.Bool γ))
  (FExpr.instDecidableEqBool C (boolLit C.Bool β) (boolLit C.Bool γ))
  (boolLit C.Bool (β == γ))

schema_bundle Spec check [C]
  [fun β γ => propType C β γ, fun β γ => unfold C β γ, fun β γ => reflects C β γ,
    fun v => boolLitType C.Bool v]

variable {F C}

theorem Spec.decEqBool (h : Spec F C) (hd : Dite.Spec F C) :
    DecEqBool F C.toEqBoolConsts := by
  intro β γ _ _ hF hE _ _ ht he
  exact hd.reduces hF hE (Schema.Spec.closed (h.propType β γ) hF hE) ht he
    (Schema.Spec.closed (h.unfold β γ) hF hE) (Schema.Spec.closed (h.reflects β γ) hF hE)
    (Schema.Spec.closed (h.boolLitType (β == γ)) hF hE)

end EqBool

def verifyDecEqBool (D : Decide.EqBoolConsts) (t : Table) :
    EIO Failure (PLift (DecEqBool F D)) := do
  let C : EqBool.Consts := { D with
    «Bool.Reflects» := ← t.const ``Bool.Reflects
    «Decidable.reflects_decide» := ← t.const ``Decidable.reflects_decide }
  let ⟨h⟩ ← EqBool.check F hints C
  let ⟨hd⟩ ← Dite.check F hints C
  pure ⟨h.decEqBool hd⟩

namespace DecideEqNat

accel_constants Consts extends toDecideConsts : Decide.DecideConsts [Nat.beq]

variable (C : Consts)

def unfold : Schema :=
  schema% (y : nat C.Nat) (x : nat C.Nat) ⊢
    FExpr.Decidable.decide C.toDecideConsts (FExpr.Eq C.toDecideConsts (nat C.Nat) y x)
        (FExpr.instDecidableEqNat C.toDecideConsts y x) ≡
      op₂ C.«Nat.beq» y x :
    bool C.Bool

schema_bundle Spec check [C] [unfold C]

variable {F C}

theorem Spec.decideEqNat (h : Spec F C) (hn : NatSpec F C.Nat)
    (hbeq : OpSpec F Nat.beq (C.Nat, C.Nat, C.Bool) C.«Nat.beq») :
    DecideEqNat F C.toDecideConsts := by
  intro _ _ hF hE a b
  have hA := FEq.natLit hF hn a
  have hB := FEq.natLit hF hn b
  apply_schema c := h.unfold using hA, hB
  exact c.trans (hbeq.eq hF hE a b)

end DecideEqNat

def verifyDecideEqNat (D : Decide.DecideConsts) (_ : Table) (beq : Op F Nat.beq) :
    EIO Failure (PLift (DecideEqNat F D)) := do
  let ⟨hn⟩ ← D.natSpec F
  let ⟨hbeq⟩ ← beq.at F (D.Nat, D.Nat, D.Bool)
  let C : DecideEqNat.Consts := { D with «Nat.beq» := beq.pos }
  let ⟨h⟩ ← DecideEqNat.check F hints C
  pure ⟨h.decideEqNat hn hbeq⟩

end Decide.Structure

end Metalean.Checker.Fast
