/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Export.Basic
public import Metalean.Frontend.Failure
public import Metalean.Syntax.Sig
public import Metalean.Control

@[expose] public section

namespace Metalean.Frontend

open Lean (Name)

structure FieldOrder where
  size : Nat
  toMeta : Vector (Fin size) size
  toLean : Vector (Fin size) size
  left : ∀ i : Fin size, toLean[toMeta[i]] = i
  right : ∀ i : Fin size, toMeta[toLean[i]] = i
deriving DecidableEq, Repr

def FieldOrder.ofPositions (xs : Array Nat) : Except Failure FieldOrder := do
  let toLean : Vector (Fin xs.size) xs.size ← Vector.ofFnM fun i : Fin xs.size =>
    if h : xs[i] < xs.size then pure ⟨xs[i], h⟩ else throw Failure.internal
  let mut toMeta := Vector.ofFn (id : Fin xs.size → Fin xs.size)
  for h : i in [:xs.size] do
    have hi := h.upper
    toMeta := toMeta.set (toLean[i]).val ⟨i, hi⟩
  if h : (∀ i : Fin xs.size, toLean[toMeta[i]] = i) ∧
      (∀ i : Fin xs.size, toMeta[toLean[i]] = i) then
    pure ⟨xs.size, toMeta, toLean, h.1, h.2⟩
  else throw .internal

def FieldOrder.perm (order : FieldOrder) (n : Nat) : Except Failure (Equiv.Perm (Fin n)) := do
  let ⟨h⟩ ← guardProofOr (order.size = n) Failure.internal
  pure (h ▸ (⟨fun i => order.toMeta[i], fun i => order.toLean[i], order.left, order.right⟩ :
    Equiv.Perm (Fin order.size)))

abbrev FieldPerm {nsorts : Nat} (csig : CtorSig nsorts) :=
  Equiv.Perm (Fin (csig.nfields + csig.nrecFields))

abbrev CaseOrders (ι : IndSig) :=
  (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → FieldPerm (ι.ctors s c)

def caseOrders (ι : IndSig) (orders : Array (Array FieldOrder)) : Except Failure (CaseOrders ι) :=
  Fin.mapM fun s => Fin.mapM fun c => do
    let some order := orders[s.val]?.bind (·[c.val]?) | throw .internal
    order.perm ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)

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

end Metalean.Frontend
