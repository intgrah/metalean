/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Base

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration
open Acceleration.Nat

structure Comparison (F : FEnv) where
  bool : F.bool.isSome
  empty : Resolved F (.inductive False.sig)
  decision : Resolved F (.inductive Decide.decisionSig)
  dite : Resolved F (.const .def 1)
  reflects : Resolved F (.const .def 0)
  evidence : Resolved F (.const .opaque 0)
  le : Resolved F (.inductive Nat.le.sig)
  dec : Resolved F (.const .def 0)

def Comparison.resolve (F : FEnv) : Option (Comparison F) := do
  if hb : F.bool.isSome then
    return ⟨hb, ← F.resolve _ ``False, ← F.resolve _ ``Decidable, ← F.resolve _ `dite,
      ← F.resolve _ ``Bool.Reflects, ← F.resolve _ ``Decidable.reflects_decide,
      ← F.resolve _ ``Nat.le, ← F.resolve _ ``Nat.decLe⟩
  none

namespace Comparison

variable {F : FEnv} (C : Comparison F)

def branch (w : Model F) : Decide.Branch w.ζ :=
  ⟨w.nat, w.bool C.bool, C.empty.head w, C.decision.head w, C.dite.head w,
    C.reflects.head w, C.evidence.head w⟩

def verify : Option (PLift (∀ w : Model F,
    (C.branch w).Le (C.le.head w) (C.dec.head w) w.env)) := do
  let ble ← F.lookup ``Nat.ble
  let ⟨h⟩ ← constDef F ble
  let ⟨ht⟩ ← verifyBle (language F) (booleans F C.bool) (modelDef F ble h) (modelCheck F)
  by
    apply Certifies.run
    · apply Certifies.realizes (fun w : Model F => (C.branch w).verifyLe (C.le.head w)
        (C.dec.head w) (w.head ble h) (E := w.env) Requirements.check (ht w))
      check_rules

end Comparison

end Metalean.Checker.Fast
