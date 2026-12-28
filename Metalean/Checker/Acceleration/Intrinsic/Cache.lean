/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Expr
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Metalean.Checker.Acceleration.Intrinsic

variable {ζ : Sigs} {ℓ n : Nat}

namespace Cache

def fingerprint {n : Nat} : Nat → Expr ζ ℓ n → UInt64
  | 0, _ => 0
  | _ + 1, .var v => mixHash 1 (hash v.val)
  | _ + 1, .sort _ => 2
  | _ + 1, .const η _ => mixHash 3 (hash η.position)
  | _ + 1, .ind η s .. => mixHash (hash η.position) (hash s.val)
  | _ + 1, .ctor η s c .. => mixHash (hash η.position) (hash (s.val, c.val))
  | k + 1, .proj i e => mixHash (hash i) (fingerprint k e)
  | k + 1, .recr η s _ _ _ _ _ _ _ _ e => mixHash (hash (η.position, s.val)) (fingerprint k e)
  | _ + 1, .quot .. => 5
  | _ + 1, .quotMk .. => 6
  | _ + 1, .quotLift .. => 7
  | _ + 1, .quotInd .. => 8
  | k + 1, .app f a => mixHash (fingerprint k f) (fingerprint k a)
  | k + 1, .lam A b => mixHash (fingerprint k A) (fingerprint k b)
  | k + 1, .forallE A B => mixHash (fingerprint k A) (fingerprint k B)
  | k + 1, .letE _ v b => mixHash (fingerprint k v) (fingerprint k b)

scoped instance : Hashable (Expr ζ ℓ n) := ⟨fingerprint 4⟩

abbrev Table {α : Type} (β : α → Type) := Std.HashMap UInt64 (Sigma β)

@[inline] def lookup {α : Type} [DecidableEq α] {β : α → Type}
    (table : Table β) (key : UInt64) (a : α) : Option (β a) := do
  let ⟨b, r⟩ ← table.get? key
  if h : b = a then some (h ▸ r) else none

end Cache

end Metalean.Checker.Acceleration.Intrinsic
