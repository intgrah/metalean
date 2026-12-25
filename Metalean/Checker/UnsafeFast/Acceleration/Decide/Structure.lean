/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

open Frontend (Table)

structure Decide.Structure.Consts extends Decide.BoolConsts where
  protected «Bool.Reflects» : ℕ
  protected «Decidable.reflects_decide» : ℕ

instance : CoeOut Decide.Structure.Consts Decide.BoolConsts :=
    ⟨Decide.Structure.Consts.toBoolConsts⟩

namespace FExpr

variable (C : Decide.Structure.Consts)

@[fexpr_unfold] protected def Bool.Reflects := op₂ C.«Bool.Reflects»

@[fexpr_unfold] protected def Decidable.intro (p b r : FExpr) : FExpr :=
  .ctor C.Decidable 0 0 #[] #[p] #[] #[b, r] #[]

@[fexpr_unfold] protected def Decidable.reflects_decide := op₂ C.«Decidable.reflects_decide»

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

structure Spec : Prop where
  congr : Schema.Spec F (congr C)
  intro : Schema.Spec F (intro C)
  reflectsCongr : Schema.Spec F (reflectsCongr C)
  lit : ∀ v, Schema.Spec F (lit C v)
  reflectsLit : ∀ v, Schema.Spec F (reflectsLit C v)

def check : OptionT BaseIO (PLift (Spec F C)) := do
  let ⟨hc⟩ ← Schema.check F hints (congr C)
  let ⟨hi⟩ ← Schema.check F hints (intro C)
  let ⟨hr⟩ ← Schema.check F hints (reflectsCongr C)
  let ⟨hl⟩ ← checkBools fun v => Schema.check F hints (lit C v)
  let ⟨hrl⟩ ← checkBools fun v => Schema.check F hints (reflectsLit C v)
  pure ⟨hc, hi, hr, hl, hrl⟩

variable {F C} {ζ : Sigs} {E : Env ζ}

theorem Spec.reduces (h : Spec F C) (hF : FEnv.Denotes F E) (hE : E ⊢ ok)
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

def reflectionNames (t : Table) : Option (Nat × Nat) := do
  pure (← t.const ``Bool.Reflects, ← t.const ``Decidable.reflects_decide)

def verifyDecision {op : Nat → Nat → Bool} (D : Decide.Consts) (t : Table)
    (test : Op F op) (relation : FExpr → FExpr → FExpr) (decision : Nat)
    (inst : ∀ args x y, (relation x y).instFVars args =
      relation (x.instFVars args) (y.instFVars args) := by intros; fexpr_simp) :
    OptionT BaseIO (PLift (∀ a b,
      Reduces F D (relation (.natLit D.Nat a) (.natLit D.Nat b))
        (op₂ decision (.natLit D.Nat a) (.natLit D.Nat b)) (op a b))) := do
  let ⟨hn⟩ ← D.natSpec F
  let (reflectsPos, decidePos) ← reflectionNames t
  let C : Consts := ⟨⟨D, test.layout.2.2⟩, reflectsPos, decidePos⟩
  let propType := schema% (x : nat D.Nat) (y : nat D.Nat) ⊢ relation x y : prop
  let unfoldDec := schema% (x : nat D.Nat) (y : nat D.Nat) ⊢
    op₂ decision x y ≡ FExpr.Decidable.intro C (relation x y) (op₂ test.pos x y)
      (FExpr.Decidable.reflects_decide C (relation x y) (op₂ decision x y)) :
    FExpr.Decidable C (relation x y)
  let reflects := schema% (x : nat D.Nat) (y : nat D.Nat) ⊢
    FExpr.Decidable.reflects_decide C (relation x y) (op₂ decision x y) :
    FExpr.Bool.Reflects C (op₂ test.pos x y) (relation x y)
  let ⟨hp⟩ ← Schema.check F hints propType
  let ⟨hd⟩ ← Schema.check F hints unfoldDec
  let ⟨hr⟩ ← Schema.check F hints reflects
  let ⟨h⟩ ← Dite.check F hints C
  let ⟨hop⟩ ← test.at F (D.Nat, D.Nat, C.Bool)
  pure ⟨by
    intro a b _ _ hF hE _ _ ht he
    have ha := FEq.natLit hF hn a
    have hb := FEq.natLit hF hn b
    apply_schema hP := hp using ha, hb unfolding inst
    apply_schema hdec := hd using ha, hb unfolding inst
    apply_schema href := hr using ha, hb unfolding inst
    exact h.reduces hF hE hP ht he hdec href (hop.eq hF hE a b)⟩

def verifyDecLe (D : Decide.LeConsts) (t : Table) (ble : Op F Nat.ble) :
    OptionT BaseIO (PLift (DecLe F D)) :=
  verifyDecision F hints D t ble (FExpr.Nat.le D) D.«Nat.decLe»

def verifyDecEqNat (D : Decide.EqNatConsts) (t : Table) (beq : Op F Nat.beq) :
    OptionT BaseIO (PLift (DecEqNat F D)) :=
  verifyDecision F hints D t beq (FExpr.Eq D (nat D.Nat)) D.instDecidableEqNat

def verifyDecEqBool (D : Decide.EqBoolConsts) (t : Table) :
    OptionT BaseIO (PLift (DecEqBool F D)) := do
  let (reflectsPos, decidePos) ← reflectionNames t
  let C : Consts := ⟨D, reflectsPos, decidePos⟩
  let ⟨h⟩ ← Dite.check F hints C
  let ⟨hl⟩ ← checkBools fun v => Schema.check F hints (boolLitType D.Bool v)
  checkBools fun β => checkBools fun γ => do
    let a := boolLit D.Bool β
    let b := boolLit D.Bool γ
    let p := FExpr.Eq D (bool D.Bool) a b
    let d := FExpr.instDecidableEqBool D a b
    let r := FExpr.Decidable.reflects_decide C p d
    let v := boolLit D.Bool (β == γ)
    let ⟨hp⟩ ← Schema.check F hints (schema% ⊢ p : prop)
    let ⟨hd⟩ ← Schema.check F hints (schema% ⊢ d ≡ FExpr.Decidable.intro C p v r :
      FExpr.Decidable C p)
    let ⟨hr⟩ ← Schema.check F hints (schema% ⊢ r : FExpr.Bool.Reflects C v p)
    pure ⟨fun {_ _} hF hE {_ _} ht he =>
      h.reduces hF hE (hp.closed hF hE) ht he (hd.closed hF hE) (hr.closed hF hE)
        (Schema.Spec.closed (hl (β == γ)) hF hE)⟩

def verifyDecideEqNat (D : Decide.DecideConsts) (_ : Table) (beq : Op F Nat.beq) :
    OptionT BaseIO (PLift (DecideEqNat F D)) := do
  let ⟨hn⟩ ← D.natSpec F
  let ⟨hbeq⟩ ← beq.at F (D.Nat, D.Nat, D.Bool)
  let unfoldDec := schema% (y : nat D.Nat) (x : nat D.Nat) ⊢
    FExpr.Decidable.decide D (FExpr.Eq D (nat D.Nat) y x) (FExpr.instDecidableEqNat D y x) ≡
      op₂ beq.pos y x : bool D.Bool
  let ⟨h⟩ ← Schema.check F hints unfoldDec
  pure ⟨by
    intro _ _ hF hE a b
    apply_schema c := h using FEq.natLit hF hn a, FEq.natLit hF hn b
    exact c.trans (hbeq.eq hF hE a b)⟩

end Decide.Structure

end Metalean.Checker.UnsafeFast
