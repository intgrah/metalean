/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Extension
public import Metalean.Checker.UnsafeFast.Infer
public import Metalean.Checker.Frontend.Table

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open Frontend (Table)

variable (F : FEnv)

/-- `p` is the position of `Nat` -/
structure NatSpec (p : Nat) : Prop where
  sig : ∃ I, F[p]? = some (.inductive Nat.sig I)

def inductiveSig (ι : IndSig) (pos : Nat) :
    Option (PLift (∃ I, F[pos]? = some (.inductive ι I))) :=
  match F[pos]? with
  | some (.inductive ι' I) =>
    if hι : ι' = ι then pure ⟨by subst ι'; exact ⟨I, rfl⟩⟩ else failure
  | _ => failure

def natAt (p : Nat) : Option (PLift (NatSpec F p)) := do
  let ⟨hsig⟩ ← inductiveSig F Nat.sig p
  pure ⟨⟨hsig⟩⟩

def Op.at {α : Type} [s : Acceleration.Signature Literal α] {f : α} (op : Op F f)
    (ps : s.Layout Nat) :
    Option (PLift (OpSpec F f ps op.pos)) :=
  letI := s.layoutDecEq Nat
  if h : op.layout = ps then pure ⟨h ▸ op.spec⟩ else failure

def constDef (pos : Nat) : Option (PLift (∃ t v, F[pos]? = some (.def 0 t v))) :=
  match F[pos]? with
  | some (.def 0 t v) => pure ⟨t, v, rfl⟩
  | _ => failure

end Metalean.Checker.UnsafeFast
