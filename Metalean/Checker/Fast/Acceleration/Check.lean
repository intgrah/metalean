/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Extension
public import Metalean.Checker.Fast.Infer
public import Metalean.Checker.Fast.WF
public import Metalean.Frontend.Table

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Failure Table)

variable (F : FEnv)

/-- `p` is the position of `Nat` -/
structure NatSpec (p : Nat) : Prop where
  sig : ∃ I : FInductive, F[p]? = some (.inductive Nat.sig I)

def inductiveSig (ι : IndSig) (pos : Nat) :
    Except Failure (PLift (∃ I : FInductive, F[pos]? = some (.inductive ι I))) :=
  match F[pos]? with
  | some (.inductive ι' I) =>
    if hι : ι' = ι then pure ⟨I, by rw [hι]⟩ else throw .internal
  | _ => throw .internal

def natAt (p : Nat) : Except Failure (PLift (NatSpec F p)) := do
  let ⟨hsig⟩ ← inductiveSig F Nat.sig p
  pure ⟨⟨hsig⟩⟩

def Op.at {α : Type} [s : Represented α] {f : α} (op : Op F f) (ps : s.signature.Layout)
    : Except Failure (PLift (OpSpec F f ps op.pos)) :=
  letI := s.signature.layoutDecEq
  if h : op.layout = ps then pure ⟨h ▸ op.spec⟩ else throw .internal

def constDef (pos : Nat) : Except Failure (PLift (∃ t v, F[pos]? = some (.def 0 t v))) :=
  match F[pos]? with
  | some (.def 0 t v) => pure ⟨t, v, rfl⟩
  | _ => throw .internal

end Metalean.Checker.Fast
