/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Control.Guard
public import Metalean.Syntax.Sig

@[expose] public section

namespace Metalean.Frontend

structure FieldOrder where
  size : Nat
  toMeta : Vector (Fin size) size
  toLean : Vector (Fin size) size
  left : ∀ i : Fin size, toLean[toMeta[i]] = i
  right : ∀ i : Fin size, toMeta[toLean[i]] = i
deriving DecidableEq, Repr

def FieldOrder.ofPositions (xs : Array Nat) : Option FieldOrder := do
  let toLean : Vector (Fin xs.size) xs.size ← Vector.ofFnM fun i : Fin xs.size =>
    if h : xs[i] < xs.size then pure ⟨xs[i], h⟩ else none
  let mut toMeta := Vector.ofFn (id : Fin xs.size → Fin xs.size)
  for h : i in [:xs.size] do
    have hi := h.upper
    toMeta := toMeta.set (toLean[i]).val ⟨i, hi⟩
  if h : (∀ i : Fin xs.size, toLean[toMeta[i]] = i) ∧
      (∀ i : Fin xs.size, toMeta[toLean[i]] = i) then
    pure ⟨xs.size, toMeta, toLean, h.1, h.2⟩
  else none

def FieldOrder.perm (order : FieldOrder) (n : Nat) : Option (Equiv.Perm (Fin n)) := do
  let ⟨h⟩ ← guardProof (order.size = n)
  pure (h ▸ (⟨fun i => order.toMeta[i], fun i => order.toLean[i], order.left, order.right⟩ :
    Equiv.Perm (Fin order.size)))

abbrev FieldPerm (χ : CtorSig) :=
  Equiv.Perm (Fin (χ.nfields + χ.nrecFields))

end Metalean.Frontend
