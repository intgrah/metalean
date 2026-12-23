/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Quot.Basic

public section

namespace Metalean
namespace Level

variable {ℓ : Nat} {l₁ l₂ : Level ℓ}

instance : SemilatticeSup (Level ℓ) where
  le l₁ l₂ := ∀ ν, l₁.eval ν ≤ l₂.eval ν
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h h' ν := Nat.le_trans (h ν) (h' ν)
  le_antisymm _ _ h h' := Level.ext fun ν => Nat.le_antisymm (h ν) (h' ν)
  sup := Level.max
  le_sup_left _ _ ν := by simp
  le_sup_right _ _ ν := by simp
  sup_le _ _ _ h h' ν := by simpa using Nat.max_le.mpr ⟨h ν, h' ν⟩

theorem inst_mono {k : Nat} (σ : Param ℓ → Level k) (h : l₁ ≤ l₂) : l₁{σ} ≤ l₂{σ} := by
  intro ν
  rw [eval_inst, eval_inst]
  exact h _

theorem imax_le_right_of_eq_zero (h : l₂ = zero) : l₁.imax l₂ ≤ l₂ :=
  fun ν => by simp [h]

theorem eval_le_of_imax_le {ν : Param ℓ → Nat} (h : l₁.imax l₂ ≤ l₂) (hl₂ : l₂.eval ν ≠ 0) :
    l₁.eval ν ≤ l₂.eval ν :=
  Nat.le_of_imax_le (by simpa using h ν) hl₂

theorem le_imax_iff : l₁ ≤ l₁.imax l₂ ↔ ∀ ν, l₂.eval ν = 0 → l₁.eval ν = 0 := by
  refine forall_congr' fun ν => ?_
  by_cases h : l₂.eval ν = 0 <;> simp [Nat.imax, h]

instance : DecidableLE (Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    decidable_of_iff (a ≤ b) Iff.rfl

end Level

theorem inst_eq_zero_of_le {k ℓ : Nat} {u v : Level k} (h : u ≤ v)
    (ls : Param k → Level ℓ) (hz : v{ls} = .zero) : u{ls} = .zero :=
  le_antisymm ((Level.inst_mono ls h).trans_eq hz) (fun _ => Nat.zero_le _)

end Metalean
