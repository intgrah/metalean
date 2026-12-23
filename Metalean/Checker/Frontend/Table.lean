/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Lean.Data.PersistentHashMap
public import Metalean.Checker.Export.Basic
public import Metalean.Checker.Frontend.FieldOrder
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean.Checker.Frontend

structure Constructor where
  name : Lean.Name
  fields : List EExpr
  order : FieldOrder
  indices : List EExpr

structure SortDecl where
  name : Lean.Name
  indices : List EExpr
  level : ELevel
  ctors : Array Constructor

structure Block where
  sig : IndSig
  levelParams : List Lean.Name
  params : List EExpr
  order : FieldOrder
  sorts : Array SortDecl

structure Specialization where
  pos : Nat
  block : Block
  levels : List ELevel
  params : List EExpr
  motiveStart : Nat
  minorStart : Nat

inductive Binding where
  | const (pos : Nat)
  | ind (pos s : Nat) (block : Block)
  | ctor (pos s c : Nat) (block : Block)
  | recr (blocks : Array Specialization) (index s : Nat)
  | quot (pos : Nat) (kind : Export.QuotKind)

abbrev Table := Lean.PHashMap Lean.Name Binding

def quotKind : Lean.Name → Option Export.QuotKind
  | ``Quot => pure .type
  | ``Quot.mk => pure .ctor
  | ``Quot.lift => pure .lift
  | ``Quot.ind => pure .ind
  | _ => none

def Table.const (t : Table) (name : Lean.Name) : Option Nat :=
  match t.find? name with
  | some (.const pos) => some pos
  | _ => none

def Table.ind (t : Table) (name : Lean.Name) : Option Nat :=
  match t.find? name with
  | some (.ind pos 0 _) => some pos
  | _ => none

def Table.nat (t : Table) : Option Nat := do
  let pos ← t.ind ``Nat
  let some (.ctor z 0 0 _) := t.find? ``Nat.zero | none
  let some (.ctor s 0 1 _) := t.find? ``Nat.succ | none
  guard (z == pos && s == pos)
  pure pos

def Table.quotPrerequisite (t : Table) : Export.QuotKind → Option Nat
  | .type => none
  | .ctor => do
    let some (.quot pos .type) := t.find? ``Quot | none
    pure pos
  | .lift | .ind => do
    let some (.quot pos .ctor) := t.find? ``Quot.mk | none
    pure pos

def Block.projection (block : Block) {ι : IndSig}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (idx : Nat) :
    Option (PLift (Projectible ι s c) ×
      Fin ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) := do
  let h ← guardProof (Projectible ι s c)
  let ctor ← block.sorts[s.val]?.bind (·.ctors[c.val]?)
  let π ← ctor.order.perm ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)
  let ⟨hf⟩ ← guardProof (idx < (ι.ctors s c).nfields + (ι.ctors s c).nposFields)
  pure (h, π ⟨idx, hf⟩)

end Metalean.Checker.Frontend
