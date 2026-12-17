/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Export.Basic
public import Metalean.Frontend.FieldOrder

@[expose] public section

namespace Metalean.Frontend

open Lean (Name)

inductive Binding where
  | const (pos : Nat)
  | ind (pos s : Nat)
  | ctor (pos s c : Nat) (order : FieldOrder)
  | recr (pos s : Nat) (orders : Array (Array FieldOrder))
  | quot (pos : Nat) (kind : Export.QuotKind)
deriving DecidableEq, Repr

abbrev Table := Std.HashMap Name Binding

def Table.const (t : Table) (name : Name) : Except Failure Nat :=
  match t.get? name with
  | some (.const pos) => pure pos
  | _ => throw (.reject (.unknownName name))

def Table.ind (t : Table) (name : Name) : Except Failure Nat :=
  match t.get? name with
  | some (.ind pos 0) => pure pos
  | _ => throw (.reject (.unknownName name))

structure Projectible (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  sort_unique : ∀ t, t = s
  ctor_unique : ∀ d, d = c
  no_indices : IsEmpty (Fin (ι.nindices s))

def Table.projection (table : Table) (name : Name) {ι : IndSig}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (idx : Nat) :
    Except Failure (PLift (Projectible ι s c) ×
      Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) := do
  let ⟨hs⟩ ← guardProofOr (∀ t : Fin ι.nsorts, t = s) (.reject .shape)
  let ⟨hc⟩ ← guardProofOr (∀ d : Fin (ι.nctors s), d = c) (.reject .shape)
  let ⟨hi⟩ ← guardProofOr (ι.nindices s = 0) (.reject .shape)
  let some (.recr _ _ orders) := table.get? (name.str "rec") | throw .internal
  let π ← caseOrders ι orders
  let ⟨hf⟩ ← guardProofOr (idx < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) (.reject .arity)
  pure (⟨hs, hc, ⟨fun i => Nat.not_lt_zero i.val (hi ▸ i.isLt)⟩⟩, π s c ⟨idx, hf⟩)

end Metalean.Frontend
