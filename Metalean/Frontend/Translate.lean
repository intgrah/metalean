/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Export.Normalize
public import Metalean.Frontend.Table
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Metalean.Frontend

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

def applySaturated {α : Type} (applyArgs : α → List α → α) (arity : Nat) (args : List α)
    (node : (Fin arity → α) → Except Failure α)
    (eta : Unit → Except Failure α) : Except Failure α := do
  if h : arity ≤ args.length then
    let a := (args.take arity).toArray
    return applyArgs (← node fun i => a[i.val]'(by simp [a]; omega)) (args.drop arity)
  else
    return applyArgs (← eta ()) args

def ctorArgs {α : Type} {nsorts : Nat} (np : Nat) (csig : CtorSig nsorts)
    (π : FieldPerm csig) (a : Fin (np + (csig.nfields + csig.nrecFields)) → α) :
    (Fin np → α) × (Fin csig.nfields → α) × (Fin csig.nrecFields → α) :=
  let (ps, fields) := (Fin.appendEquiv np _).symm a
  (ps, (Fin.appendEquiv _ _).symm (fields ∘ π.symm))

structure RecrArgs (ι : IndSig) (s : Fin ι.nsorts) (α : Type) where
  params : Fin ι.nparams → α
  motives : Fin ι.nsorts → α
  minor (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) : α
  indices : Fin (ι.nindices s) → α
  major : α

def recrArgs {α : Type} (ι : IndSig) (s : Fin ι.nsorts) (a : Fin (ι.recrEnd s) → α) :
    RecrArgs ι s α :=
  let get (b : ι.RecrBinder s) := a b.resolve
  ⟨fun p => get (.param p), fun t => get (.motive t), fun t c => get (.case t c),
    fun i => get (.index i), get .major⟩

def recLevels (leanElim : Bool) (large : Unit → Bool) (nlevels : Nat)
    (us : List Export.Level) : Except Failure (Export.Level × List Export.Level) := do
  if (if leanElim then large () else us.length == nlevels + 1) then
    let u :: rest := us | throw (.reject .arity)
    pure (u, rest)
  else pure (.zero, us)

end Metalean.Frontend
