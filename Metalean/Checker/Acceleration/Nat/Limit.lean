/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

inductive Limit where
  | growth (bits : Nat)
  | allocation (bytes : Nat)

namespace Limit

def bytes (n : Nat) : Nat :=
  if n < 2 ^ 63 then 8 else (n.log2 + 64) / 64 * 8

def check (limit n : Nat) : Option Unit :=
  guard (bytes n ≤ limit)

def result (g : Nat → Nat → Nat) : Limit → Nat → Nat → Option Unit
  | .growth _ => fun _ _ => some ()
  | .allocation n => fun x y => check n (g x y)

def pow : Limit → Nat → Nat → Option Unit
  | .growth n => fun a b => guard (b * (a.log2 + 1) ≤ n)
  | .allocation n => fun a b => do
    guard (b < 2 ^ 32)
    if a > 1 && b ≠ 0 then check (n / b) a

def shiftLeft : Limit → Nat → Nat → Option Unit
  | .growth n => fun a b => guard (a.log2 + b ≤ n)
  | .allocation n => fun a b => do
    guard (a = 0 || b ≤ 8 * n)
    check n (a <<< b)

end Limit

end Metalean.Checker.Acceleration.Nat
