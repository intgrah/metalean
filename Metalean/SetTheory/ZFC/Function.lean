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

variable {a b α : ZFSet.{u}}

attribute [local instance 2000] Classical.allZFSetDefinable

theorem mem_image' {op : ZFSet → ZFSet} {c α : ZFSet} :
    c ∈ image op α ↔ ∃ a ∈ α, c = op a :=
  mem_image.trans (exists_congr fun _ => and_congr_right fun _ => eq_comm)

theorem mem_sUnion_image {op : ZFSet → ZFSet} {c α : ZFSet} :
    c ∈ ⋃₀ image op α ↔ ∃ a ∈ α, c ∈ op a := by
  simp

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

def fibreOp (α a : ZFSet) : ZFSet :=
  (⋃₀ ⋃₀ α).sep fun b => pair a b ∈ α

@[simp] theorem mem_fibre : b ∈ fibreOp α a ↔ pair a b ∈ α := by
  rw [fibreOp, mem_sep]
  exact ⟨And.right, fun h => ⟨mem_sUnion.2 ⟨{a, b},
    mem_sUnion.2 ⟨pair a b, h, by simp [pair]⟩, by simp⟩, h⟩⟩

theorem fibre_mono {α β : ZFSet} (h : α ⊆ β) (a : ZFSet) :
    fibreOp α a ⊆ fibreOp β a :=
  fun _ hb => mem_fibre.mpr (h (mem_fibre.mp hb))

end ZFSet
