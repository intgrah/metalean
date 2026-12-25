/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Data.Fin

@[expose] public section

namespace Fin

variable {α β : Type*} {k : Nat}

def tabulate {γ : Fin k → Type*} (f : ∀ i, γ i) : {g : ∀ i, γ i // g = f} :=
  let xs := Vector.ofFn fun i => (⟨i, f i⟩ : Sigma γ)
  have hx (i : Fin k) : xs[i] = ⟨i, f i⟩ := by simp [xs]
  ⟨fun i => cast (congrArg γ (Sigma.mk.inj (hx i)).1) xs[i].2, by
    funext i
    exact eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj (hx i)).2)⟩

@[simp] theorem tabulate_eq {γ : Fin k → Type*} (f : ∀ i, γ i) : (tabulate f).val = f :=
  (tabulate f).property

theorem exists_forall {γ : Fin k → Sort*} {p : ∀ i, γ i → Prop}
    (h : ∀ i, ∃ x, p i x) :
    ∃ f : ∀ i, γ i, ∀ i, p i (f i) := by
  induction k with
  | zero => exact ⟨nofun, nofun⟩
  | succ k ih =>
    have ⟨x, hx⟩ := h 0
    have ⟨xs, hxs⟩ := ih fun i => h i.succ
    exact ⟨cons x xs, cons hx hxs⟩

def interleave (xs ys : Fin k → α) (i : Fin (2 * k)) : α :=
  let j : Fin k := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then xs j else ys j

@[simp] theorem interleave_left (xs ys : Fin k → α) (i : Fin k) :
    interleave xs ys ⟨2 * i.val, by omega⟩ = xs i := by
  simp [interleave]

@[simp] theorem interleave_right (xs ys : Fin k → α) (i : Fin k) :
    interleave xs ys ⟨2 * i.val + 1, by omega⟩ = ys i := by
  simp [interleave, Nat.mul_add_div (by decide : 2 > 0)]

theorem interleave_comp (xs ys : Fin k → α) (f : α → β) :
    (fun i => f (interleave xs ys i)) = interleave (fun i => f (xs i)) (fun i => f (ys i)) := by
  funext i
  unfold interleave
  split <;> rfl

@[elab_as_elim] theorem interleaveCases {motive : Fin (2 * k) → Prop}
    (left : ∀ j : Fin k, motive ⟨2 * j.val, by omega⟩)
    (right : ∀ j : Fin k, motive ⟨2 * j.val + 1, by omega⟩)
    (i : Fin (2 * k)) : motive i := by
  let j : Fin k := ⟨i.val / 2, by omega⟩
  by_cases h : i.val % 2 = 0
  · have hi : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    exact hi.symm ▸ left j
  · have hi : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    exact hi.symm ▸ right j

theorem interleave_succ (xs ys : Fin (k + 1) → α) :
    interleave xs ys =
      snoc (snoc (interleave (init xs) (init ys)) (xs (last k))) (ys (last k)) := by
  let zs := interleave xs ys
  have hl : init zs (last (2 * k)) = xs (last k) := interleave_left xs ys (last k)
  have hr : zs (last (2 * k + 1)) = ys (last k) := interleave_right xs ys (last k)
  have hi : init (init zs) = interleave (init xs) (init ys) := by
    funext i
    simp [zs, interleave, init]
  change zs = _
  rw [← snoc_init_self zs, ← snoc_init_self (init zs)]
  exact congr(snoc (snoc $hi $hl) $hr)

end Fin
