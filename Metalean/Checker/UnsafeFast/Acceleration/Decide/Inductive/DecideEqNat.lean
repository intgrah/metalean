/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Inductive.EqNat

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

open Frontend (Table)

namespace Decide.Inductive.DecideEqNat

variable (F : FEnv) (hints : PArray Export.Hints) (D : Decide.DecideConsts)

def congr : Schema :=
  schema% (P : prop) (d : FExpr.Decidable D P) ⊢ FExpr.Decidable.decide D P d : bool D.Bool

def lit (v : Bool) : Schema :=
  schema% (P : prop) (h : cond v P (FExpr.Not D P)) ⊢
    FExpr.Decidable.decide D P (FExpr.Decidable.ofBool D v P h) ≡ boolLit D.Bool v :
    bool D.Bool

structure Spec : Prop where
  congr : Schema.Spec F (congr D)
  lit : ∀ v, Schema.Spec F (lit D v)

def check : OptionT BaseIO (PLift (Spec F D)) := do
  let ⟨hc⟩ ← Schema.check F hints (congr D)
  let ⟨hl⟩ ← checkBools fun v => Schema.check F hints (lit D v)
  pure ⟨hc, hl⟩

variable {F D} {ζ : Sigs} {E : Env ζ}

theorem Spec.reduces (h : Spec F D) (hF : FEnv.Denotes F E) (hE : EnvWF E)
    {P d p : FExpr} (v : Bool) (hP : FEq E P P prop) :
    FEq E d (FExpr.Decidable.ofBool D v P p) (FExpr.Decidable D P) →
    FEq E p p (cond v P (FExpr.Not D P)) →
    FEq E (FExpr.Decidable.decide D P d) (boolLit D.Bool v) (bool D.Bool) := by
  intro hd hp
  apply_schema c₁ := h.congr using hP, hd
  have hlit := h.lit v
  cases v <;>
  · apply_schema c₂ := hlit using hP, hp
    exact c₁.trans c₂

end DecideEqNat

variable (F : FEnv) (hints : PArray Export.Hints)

def verifyDecideEqNat (D : Decide.DecideConsts) (t : Table) (beq : Op F Nat.beq) :
    OptionT BaseIO (PLift (DecideEqNat F D)) := do
  let ⟨he⟩ ← evaluateEqNat F hints D t beq D.Bool
  let ⟨h⟩ ← DecideEqNat.check F hints D
  pure ⟨by
    intro _ _ hF hE a b
    have ⟨hP, _, hdec, hp⟩ := he a b hF hE
    exact h.reduces hF hE (Nat.beq a b) hP hdec hp⟩

end Decide.Inductive

end Metalean.Checker.UnsafeFast
