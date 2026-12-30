/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Data.List.Forall2

@[expose] public section

universe u v

variable {α : Type u} {β : Type v} {R : α → β → Prop} {xs : Array α}

theorem Array.ofFn_congr {m n : Nat} (h : m = n) (f : Fin m → α) :
    Array.ofFn f = Array.ofFn fun i : Fin n => f (i.cast h.symm) := by
  cases h
  rfl

theorem Array.ofFn_inj {n : Nat} {f g : Fin n → α}
    (h : Array.ofFn f = Array.ofFn g) : f = g :=
  funext fun i => Option.some.inj (by
    simpa [Array.getElem?_ofFn, i.isLt] using congrArg (fun xs => xs[i.val]?) h)

def Array.decEqOfMem (xs : Array α)
    (d : ∀ x ∈ xs, ∀ y, Decidable (x = y)) (ys : Array α) : Decidable (xs = ys) :=
  if h : xs.size = ys.size then
    letI (i : Fin xs.size) := d xs[i] (Array.getElem_mem i.isLt) ys[i.cast h]
    decidable_of_iff (∀ i : Fin xs.size, xs[i] = ys[i.cast h])
      ⟨fun e => Array.ext h fun i hi _ => e ⟨i, hi⟩, fun e => by subst ys; simp⟩
  else .isFalse (fun e => h (congrArg Array.size e))

theorem Array.forall₂_toList {ys : Array β} :
    List.Forall₂ R xs.toList ys.toList ↔
      ∃ _ : ys.size = xs.size, ∀ i : Fin xs.size, R xs[i] ys[i.val] := by
  by_cases h : ys.size = xs.size
  · simp [List.forall₂_iff_get, Fin.forall_iff, h]
  simp [List.forall₂_iff_get, h, Ne.symm h]

theorem Array.forall₂_ofFn {n : Nat} {ys : Fin n → β} :
    List.Forall₂ R xs.toList (List.ofFn ys) ↔
      ∃ _ : xs.size = n, ∀ i : Fin n, R xs[i.val] (ys i) := by
  by_cases h : xs.size = n
  · subst n
    simp [List.forall₂_iff_get, Fin.forall_iff]
  simp [List.forall₂_iff_get, h]

theorem List.Forall₂.get_ofFn_append {m i : Nat} {f : Fin m → β} {ys : List β} {x : α}
    (h : Forall₂ R xs.toList (ofFn f ++ ys)) (hx : xs[i]? = some x) (hi : i < m) :
    R x (f ⟨i, hi⟩) := by
  have ⟨hn, hx⟩ := Array.getElem?_eq_some_iff.mp hx
  have hg := h.get (i := i) (by simpa using hn) (by simp; omega)
  simpa [hx, getElem_append_left (show i < (ofFn f).length by simpa using hi)] using hg

theorem List.Forall₂.extract {m : Nat} {ys zs : List β}
    (h : Forall₂ R xs.toList (ys ++ zs)) (hlen : ys.length = m) :
    Forall₂ R (xs.extract m xs.size).toList zs := by
  rw [Array.toList_extract, extract_eq_take_drop, take_of_length_le (by simp)]
  exact hlen ▸ forall₂_drop_append _ _ _ h
