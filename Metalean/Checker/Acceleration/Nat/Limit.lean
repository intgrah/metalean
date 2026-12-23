/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

namespace Limit

def maxSize : Nat := 128 * 1024 * 1024

def bytes (n : Nat) : Nat :=
  if n < 2 ^ 63 then 8 else (n.log2 + 64) / 64 * 8

def check (n : Nat) : Option Unit :=
  guard (bytes n ≤ maxSize)

def result (g : Nat → Nat → Nat) (x y : Nat) : Option Unit :=
  check (g x y)

def pow (a b : Nat) : Option Unit := do
  guard (b < 2 ^ 32)
  if a > 1 && b ≠ 0 then guard (bytes a ≤ maxSize / b)

def shiftLeft (a b : Nat) : Option Unit := do
  guard (a = 0 || b ≤ 8 * maxSize)
  check (a <<< b)

end Limit

end Metalean.Checker.Acceleration.Nat
