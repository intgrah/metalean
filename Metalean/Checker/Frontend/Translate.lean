/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Metalean.Checker.Export.Normalize
public import Metalean.Checker.Frontend.Table

@[expose] public section

namespace Metalean.Checker.Frontend

variable {n : Nat}

def Scope (n : Nat) := Nat → Option (Fin n)

namespace Scope

def empty : Scope 0 := fun _ => none

def id (n : Nat) : Scope n := fun i =>
  if h : i < n then some ⟨n - 1 - i, by omega⟩ else none

def push (ρ : Scope n) : Scope (n + 1) := fun i =>
  if i = 0 then some (Fin.last n) else (ρ (i - 1)).map Fin.castSucc

def pushN (ρ : Scope n) : (k : Nat) → Scope (n + k)
  | 0 => ρ
  | k + 1 => (ρ.pushN k).push

end Scope

def applySaturated {α : Type} (applyArgs : α → List α → α)
    (arity : Nat) (args : List α) (node : (Fin arity → α) → Option α)
    (eta : Unit → Option α) : Option α := do
  if h : arity ≤ args.length then
    let a := (args.take arity).toArray
    return applyArgs (← node fun i => a[i.val]'(by simp [a]; omega)) (args.drop arity)
  else
    return applyArgs (← eta ()) args

def ctorArgs {α : Type} (np : Nat) (χ : CtorSig)
    (π : FieldPerm χ) (a : Fin (np + (χ.nfields + χ.nrecFields)) → α) :
    (Fin np → α) × (Fin χ.nfields → α) × (Fin χ.nrecFields → α) :=
  let (ps, fields) := (Fin.appendEquiv np _).symm a
  (ps, (Fin.appendEquiv _ _).symm (fields ∘ π.symm))

def recLevels (ι : IndSig)
    (us : List Export.Level) : Option (Export.Level × List Export.Level) := do
  if ι.hasLargeElim then
    let u :: rest := us | none
    pure (u, rest)
  else pure (.zero, us)

end Metalean.Checker.Frontend
