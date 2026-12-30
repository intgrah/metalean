/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Decide.Basic
public import Metalean.Checker.Acceleration.Nat.Division
public import Metalean.Checker.Acceleration.Nat.Fix

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration.Nat

section

structure DivisionRules (F : FEnv) where
  comparison : Comparison F
  sub : Registered F (native Nat.sub)
  bound : Resolved F (.const .opaque 0)
  decrease : Resolved F (.const .opaque 0)
  le : ∀ w : Model F, (comparison.branch w).Le (comparison.le.head w)
    (comparison.dec.head w) w.env

namespace DivisionRules

def resolve (F : FEnv) : Option (DivisionRules F) := do
  let C ← Comparison.resolve F
  let sub ← registered F (ref (d := native Nat.sub) ``Nat.sub)
  let bound ← F.resolve (.const .opaque 0) ``Nat.lt_succ_self
  let decrease ← F.resolve (.const .opaque 0) ``Nat.div_rec_fuel_lemma
  let ⟨h⟩ ← C.verify
  return ⟨C, sub, bound, decrease, h⟩

variable {F : FEnv} (D : DivisionRules F)

def model (loop : Resolved F (.const .def 0)) (entry : Nat) (h : F.DefAt entry)
    (w : Model F) : Division w.ζ :=
  ⟨D.comparison.branch w, D.comparison.le.head w, D.comparison.dec.head w,
    w.head D.sub.pos D.sub.defAt, D.bound.head w, D.decrease.head w,
    loop.head w, w.head entry h⟩

def quotient (p : Nat) (h : F.DefAt p) :
    Option (PLift (∀ w : Model F, Division.Correct w.env w.nat (w.head p h) Nat.div)) := do
  let loop ← F.resolve (.const .def 0) ``Nat.div.go
  by
    apply Certifies.run
    · apply Certifies.realizes (fun w : Model F => (D.model loop p h w).verify
        (Division.quotient w.nat) (E := w.env) Requirements.check (D.le w)
        (D.sub.meaning w).choose_spec)
      check_rules

def remainder (p : Nat) (h : F.DefAt p) :
    Option (PLift (∀ w : Model F, Division.Correct w.env w.nat (w.head p h) Nat.mod)) := do
  let loop ← F.resolve (.const .def 0) ``Nat.modCore.go
  let core ← F.lookup ``Nat.modCore
  let ⟨hc⟩ ← constDef F core
  by
    apply Certifies.run
    · apply Certifies.realizes (fun w : Model F => (D.model loop core hc w).verifyMod
        (E := w.env) Requirements.check (w.head p h) (D.le w) (D.sub.meaning w).choose_spec)
      check_rules

end DivisionRules

end

structure NatFix (F : FEnv) where
  bool : F.bool.isSome
  eq : Resolved F (.inductive Eq.sig)
  sigma : Resolved F (.inductive PSigma.sig)
  le : Resolved F (.inductive Nat.le.sig)
  ite : Resolved F (.const .def 1)
  decBool : Resolved F (.const .def 0)
  eager : Resolved F (.const .def 0)
  bound : Resolved F (.const .opaque 0)
  trans : Resolved F (.const .opaque 0)
  lower : Resolved F (.const .opaque 0)
  loop : Schema.Closed F

namespace NatFix

variable {F : FEnv}

def resolve {n : Nat} (x : Fragment F n) (close : Fragment F n → Schema.Closed F) :
    Option (NatFix F) := do
  let (x, step) ← x.app
  let (x, measure) ← x.app
  let (x, motive) ← x.app
  let (_, t) ← x.app
  let go ← F.resolve (.const .def 2) ``WellFounded.Nat.fix.go
  let loop : Schema.Closed F :=
    .app (.app (.app (.app (.opTwo go) (close t)) (close motive)) (close measure)) (close step)
  if hb : F.bool.isSome then
    return ⟨hb, ← F.resolve _ ``Eq, ← F.resolve _ ``PSigma, ← F.resolve _ ``Nat.le,
      ← F.resolve _ `ite, ← F.resolve _ ``instDecidableEqBool,
      ← F.resolve _ ``WellFounded.Nat.eager, ← F.resolve _ ``Nat.lt_succ_self,
      ← F.resolve _ ``Nat.lt_of_lt_of_le, ← F.resolve _ ``Nat.le_of_lt_succ, loop⟩
  none

variable (C : NatFix F)

noncomputable def model (w : Model F) : Fix w.ζ :=
  ⟨w.nat, w.bool C.bool, C.eq.head w, C.sigma.head w, C.le.head w, C.ite.head w, C.decBool.head w,
    C.eager.head w, C.bound.head w, C.trans.head w, C.lower.head w, C.loop.term w⟩

def verify (p : Nat) (h : F.DefAt p) {f : Nat → Nat → Nat}
    (hl : ∀ w : Model F, (C.model w).Loop w.env f) :
    Option (PLift (∀ w : Model F, Division.Correct w.env w.nat (w.head p h) f)) := do
  let beq ← F.lookup ``Nat.beq
  let ⟨he⟩ ← constDef F beq
  let ⟨hb⟩ ← verifyBeq (language F) (booleans F C.bool) (modelDef F beq he) (modelCheck F)
  by
    apply Certifies.run
    · apply Certifies.realizes (fun w : Model F => (C.model w).verify (E := w.env)
        Requirements.check (w.head p h) (w.head beq he) (hb w) (hl w))
      check_rules

def verifyGcd (rem : Registered F (native Nat.mod)) :
    Option (PLift (∀ w : Model F, (C.model w).Loop w.env Nat.gcd)) := do
  let modLt ← F.resolve (.const .opaque 0) ``Nat.mod_lt
  let pos ← F.resolve (.const .opaque 0) ``Nat.zero_lt_succ
  by
    apply Certifies.run
    · apply Certifies.realizes (fun w : Model F => (C.model w).verifyGcd (E := w.env)
        Requirements.check (w.head rem.pos rem.defAt) (modLt.head w) (pos.head w)
        (rem.meaning w).choose_spec)
      check_rules

def gcd (p : Nat) (h : F.DefAt p) :
    Option (PLift (∀ w : Model F, Division.Correct w.env w.nat (w.head p h) Nat.gcd)) := do
  let x ← Fragment.ofDef F (← F.lookup `Nat.gcd._unary)
  let C ← resolve x .ref
  let rem ← registered F (ref (d := native Nat.mod) ``Nat.mod)
  let ⟨hl⟩ ← C.verifyGcd rem
  C.verify p h hl

structure Bits (F : FEnv) where
  fn : Schema.Closed F
  add : Registered F (native Nat.add)
  rem : Registered F (native Nat.mod)
  div : Registered F (native Nat.div)
  beq : Resolved F (.const .def 0)
  ne : Resolved F (.const .opaque 0)
  decrease : Resolved F (.const .opaque 0)

def Bits.resolve (x : Fragment F 0) : Option (Bits F) := do
  return ⟨.ref x, ← registered F (ref (d := native Nat.add) ``Nat.add),
    ← registered F (ref (d := native Nat.mod) ``Nat.mod),
    ← registered F (ref (d := native Nat.div) ``Nat.div), ← F.resolve _ ``Nat.beq,
    ← F.resolve _ ``Nat.succ_ne_zero, ← F.resolve _ ``Nat.bitwise_rec_lemma⟩

noncomputable def Bits.model (D : Bits F) (w : Model F) : Fix.Bits w.ζ :=
  ⟨D.fn.term w, w.head D.add.pos D.add.defAt, w.head D.rem.pos D.rem.defAt,
    w.head D.div.pos D.div.defAt, D.beq.head w, D.ne.head w, D.decrease.head w⟩

variable (D : Bits F) (f : Bool → Bool → Bool)

def verifyCombine :
    Option (PLift (∀ w : Model F, (C.model w).Joined (D.model w) f w.env)) := by
  apply Certifies.run
  · apply Certifies.realizes (fun w : Model F => (C.model w).verifyCombine (D.model w) f
      (E := w.env) Requirements.check (D.add.meaning w).choose_spec (D.rem.meaning w).choose_spec)
    check_rules

def verifyBits :
    Option (PLift (∀ w : Model F, (C.model w).Loop w.env (Nat.bitwise f))) := do
  let ⟨hj⟩ ← C.verifyCombine D f
  by
    apply Certifies.run
    · apply Certifies.realizes (fun w : Model F => (C.model w).verifyBits (D.model w) f
        (E := w.env) Requirements.check (D.div.meaning w).choose_spec (hj w))
      check_rules

def bitwise (p : Nat) (h : F.DefAt p) :
    Option (PLift (∀ w : Model F, Division.Correct w.env w.nat (w.head p h) (Nat.bitwise f))) := do
  let (_, fn) ← (← Fragment.ofDef F p).app
  let x ← Fragment.ofDef F (← F.lookup `Nat.bitwise._unary)
  let C ← resolve (← x.lam) (.inst · fn)
  let D ← Bits.resolve fn
  let ⟨hl⟩ ← C.verifyBits D f
  C.verify p h hl

end NatFix

end Metalean.Checker.Fast
