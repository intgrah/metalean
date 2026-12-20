/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rewrite

@[expose] public section

namespace Metalean.Checker.Acceleration

universe u

variable {α : Type u} {R : α → α → Prop} {n : Nat} {x y z : α}

inductive Steps (R : α → α → Prop) : Nat → α → α → Prop where
  | refl {x : α} : Steps R 0 x x
  | cons {n : Nat} {x y z : α} : R x y → Steps R n y z → Steps R (n + 1) x z

theorem Steps.fixed (h : R x x) (k : Nat) : Steps R k x x := by
  induction k with
  | zero => exact .refl
  | succ _ ih => exact .cons h ih

theorem Steps.advance {P : Nat → α → Prop}
    (step : ∀ i a b, P i a → R a b → P (i + 1) b)
    (h : Steps R n x y) {i : Nat} (hx : P i x) : P (i + n) y := by
  induction h generalizing i with
  | refl => exact hx
  | cons hr _ ih => simpa [Nat.add_right_comm] using! ih (step _ _ _ hx hr)

theorem Steps.snoc (h : Steps R n x y) (h' : R y z) : Steps R (n + 1) x z := by
  induction h with
  | refl => exact .cons h' .refl
  | cons hr _ ih => exact .cons hr (ih h')

theorem Steps.ofRec (f : Nat → α) (step : ∀ n, R (f n) (f (n + 1))) (n : Nat) :
    Steps R n (f 0) (f n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.snoc (step n)

def Rewrite.iterate [DecidableEq α] (r : Rewrite R) (x : α) :
    (k : Nat) → Option {y // Steps R k x y}
  | 0 => some ⟨x, .refl⟩
  | k + 1 => do
    let ⟨y, hy⟩ ← r x
    if h : y = x then
      pure ⟨x, .fixed (h ▸ hy) _⟩
    else
      let ⟨z, hz⟩ ← iterate r y k
      pure ⟨z, .cons hy hz⟩

end Metalean.Checker.Acceleration
