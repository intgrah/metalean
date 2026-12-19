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

structure Constructor where
  name : Name
  fields : List Export.Expr
  order : FieldOrder
  indices : List Export.Expr

structure SortDecl where
  name : Name
  indices : List Export.Expr
  level : Export.Level
  ctors : Array Constructor

structure Block where
  sig : IndSig
  levelParams : List Name
  params : List Export.Expr
  order : FieldOrder
  sorts : Array SortDecl

structure Specialization where
  pos : Nat
  block : Block
  levels : List Export.Level
  params : List Export.Expr
  motiveStart : Nat
  minorStart : Nat

inductive Binding where
  | const (pos : Nat)
  | ind (pos s : Nat) (block : Block)
  | ctor (pos s c : Nat) (block : Block)
  | recr (blocks : Array Specialization) (index s : Nat)
  | quot (pos : Nat) (kind : Export.QuotKind)

abbrev Table := Std.HashMap Name Binding

def quotKind : Name → Except Failure Export.QuotKind
  | `Quot => pure .type
  | `Quot.mk => pure .ctor
  | `Quot.lift => pure .lift
  | `Quot.ind => pure .ind
  | _ => throw (.reject .shape)

def Table.const (t : Table) (name : Name) : Except Failure Nat :=
  match t.get? name with
  | some (.const pos) => pure pos
  | _ => throw (.reject (.unknownName name))

def Table.ind (t : Table) (name : Name) : Except Failure Nat :=
  match t.get? name with
  | some (.ind pos 0 _) => pure pos
  | _ => throw (.reject (.unknownName name))

structure Projectible (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  ctor_unique : ∀ d, d = c
  no_indices : IsEmpty (Fin (ι.nindices s))

def Table.projection (table : Table) (name : Name) {ι : IndSig}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (idx : Nat) :
    Except Failure (PLift (Projectible ι s c) ×
      Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) := do
  let ⟨hc⟩ ← guardProofOr (∀ d : Fin (ι.nctors s), d = c) (.reject .shape)
  let ⟨hi⟩ ← guardProofOr (ι.nindices s = 0) (.reject .shape)
  let some (.ind _ _ block) := table.get? name | throw .internal
  let some ctor := block.sorts[s.val]?.bind (·.ctors[c.val]?) | throw .internal
  let π ← ctor.order.perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
  let ⟨hf⟩ ← guardProofOr (idx < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) (.reject .arity)
  pure (⟨hc, ⟨fun i => Nat.not_lt_zero i.val (hi ▸ i.isLt)⟩⟩, π ⟨idx, hf⟩)

end Metalean.Frontend
