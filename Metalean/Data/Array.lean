/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

universe u

theorem Array.ofFn_congr {α : Type u} {m n : Nat} (h : m = n) (f : Fin m → α) :
    Array.ofFn f = Array.ofFn fun i : Fin n => f (i.cast h.symm) := by
  cases h
  rfl

theorem Array.ofFn_inj {α : Type u} {n : Nat} {f g : Fin n → α}
    (h : Array.ofFn f = Array.ofFn g) : f = g :=
  funext fun i => Option.some.inj (by
    simpa [Array.getElem?_ofFn, i.isLt] using congrArg (fun xs => xs[i.val]?) h)

def Array.decEqOfMem {α : Type u} (xs : Array α)
    (d : ∀ x ∈ xs, ∀ y, Decidable (x = y)) (ys : Array α) : Decidable (xs = ys) :=
  if h : xs.size = ys.size then
    letI (i : Fin xs.size) := d xs[i] (Array.getElem_mem i.isLt) ys[i.cast h]
    decidable_of_iff (∀ i : Fin xs.size, xs[i] = ys[i.cast h])
      ⟨fun e => Array.ext h fun i hi _ => e ⟨i, hi⟩, fun e => by subst ys; simp⟩
  else .isFalse (fun e => h (congrArg Array.size e))
