/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Quot.Basic

@[expose] public section

namespace Metalean.Level

variable {ℓ : Nat}

@[simp] def rel (u : Level ℓ) : Bool := decide (u ≠ zero)

theorem max_one_ne_zero (u : Level ℓ) : Level.max .one u ≠ .zero := by
  intro h
  have he := congrArg (eval fun _ => 1) h
  simp at he

theorem imax_eq_zero_iff (u v : Level ℓ) : u.imax v = zero ↔ v = zero := by
  constructor
  · intro h
    exact ext fun ν => by simpa using congrArg (eval ν) h
  · intro rfl
    exact ext <| by simp

theorem eval_eq_zero_iff {ν : Param ℓ → Nat} (hν : ∀ p, ν p ≠ 0) (u : Level ℓ) :
    u.eval ν = 0 ↔ u = zero := by
  refine ⟨?_, fun h => by simp [h]⟩
  obtain ⟨u⟩ := u
  change u.eval ν = 0 → (⟦u⟧ : Level ℓ) = zero
  induction u with
  | zero => exact fun _ => rfl
  | succ => simp
  | param p => exact fun h => (hν p h).elim
  | max u v ihu ihv =>
    intro h
    have ⟨hu, hv⟩ := Nat.max_eq_zero_iff.mp h
    change Level.max ⟦u⟧ ⟦v⟧ = zero
    exact ext fun μ => by simp [ihu hu, ihv hv]
  | imax u v _ ihv =>
    intro h
    exact (imax_eq_zero_iff ⟦u⟧ ⟦v⟧).mpr (ihv (Nat.imax_eq_zero_iff.mp h))

@[simp] theorem rel_imax (u v : Level ℓ) : (u.imax v).rel = v.rel := by
  simp [imax_eq_zero_iff]

end Metalean.Level
