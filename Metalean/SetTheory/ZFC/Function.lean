/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.SetTheory.ZFC.Basic

@[expose] public section

universe u

namespace ZFSet

open scoped Classical in
noncomputable def fst (p : ZFSet) : ZFSet :=
  if h : ∃ a b, p = pair a b then h.choose else ∅

open scoped Classical in
noncomputable def snd (p : ZFSet) : ZFSet :=
  if h : ∃ a b, p = pair a b then h.choose_spec.choose else ∅

@[simp] theorem fst_pair (a b : ZFSet) : fst (pair a b) = a := by
  let h : ∃ a₁ b₁, pair a b = pair a₁ b₁ := ⟨a, b, rfl⟩
  rw [fst, dite_eq_left h]
  have ⟨b, hb⟩ := h.choose_spec
  exact (pair_inj.mp hb).1.symm

@[simp] theorem snd_pair (a b : ZFSet) : snd (pair a b) = b := by
  let h : ∃ a₁ b₁, pair a b = pair a₁ b₁ := ⟨a, b, rfl⟩
  rw [snd, dite_eq_left h]
  exact (pair_inj.mp h.choose_spec.choose_spec).2.symm

end ZFSet
