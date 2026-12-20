/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Basic
public import Metalean.Checker.Frontend.FieldOrder
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean.Checker.Frontend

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

def quotKind : Name → Option Export.QuotKind
  | ``Quot => pure .type
  | ``Quot.mk => pure .ctor
  | ``Quot.lift => pure .lift
  | ``Quot.ind => pure .ind
  | _ => none

def Table.const (t : Table) (name : Name) : Option Nat :=
  match t.get? name with
  | some (.const pos) => some pos
  | _ => none

def Table.ind (t : Table) (name : Name) : Option Nat :=
  match t.get? name with
  | some (.ind pos 0 _) => some pos
  | _ => none

def Block.projection (block : Block) {ι : IndSig}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (idx : Nat) :
    Option (PLift (Projectible ι s c) ×
      Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) := do
  let h ← guardProof (Projectible ι s c)
  let ctor ← block.sorts[s.val]?.bind (·.ctors[c.val]?)
  let π ← ctor.order.perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
  let ⟨hf⟩ ← guardProof (idx < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
  pure (h, π ⟨idx, hf⟩)

end Metalean.Checker.Frontend
