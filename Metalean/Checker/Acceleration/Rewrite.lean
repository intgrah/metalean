/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Std.Data.DHashMap.Lemmas

@[expose] public section

universe u v w z

namespace Metalean.Checker.Acceleration

variable {α : Type u} {β : α → Type v}

abbrev RewriteM (m : Type v → Type w) (R : (x : α) → β x → Prop) :=
  (x : α) → m {y : β x // R x y}

abbrev Rewrite (R : (x : α) → β x → Prop) := RewriteM Option R

structure Registry [BEq α] [Hashable α] [LawfulBEq α] (R : (x : α) → β x → Prop) where
  entries : Std.DHashMap α β := ∅
  sound : ∀ x y, entries.get? x = some y → R x y := by simp

namespace Registry

variable [BEq α] [Hashable α] [LawfulBEq α] {R S : (x : α) → β x → Prop}

def lookup (r : Registry R) : Rewrite R := fun x =>
  (r.entries.get? x).attach.map fun ⟨y, h⟩ => ⟨y, r.sound x y h⟩

def insert (r : Registry R) (x : α) (y : β x) (h : R x y) : Registry R where
  entries := r.entries.insert x y
  sound := by
    intro a b he
    rw [Std.DHashMap.get?_insert] at he
    split at he
    · rename_i ha
      obtain rfl := eq_of_beq ha
      obtain rfl := Option.some.inj he
      exact h
    · exact r.sound _ _ he

def imp (r : Registry R) (h : ∀ x y, R x y → S x y) : Registry S where
  entries := r.entries
  sound x y he := h x y (r.sound x y he)

end Registry

variable {ε : Type u} {ι : ε → Type v} {κ : Type w}

structure Accelerator (extend : (s : ε) → ι s → ε) (Action : ε → Type z) where
  Valid (s : ε) : Prop
  push : ∀ ⦃s : ε⦄ (i : ι s), Valid s → Valid (extend s i)
  run (s : ε) (h : Valid s) : Action s

structure Rules (κ : Type w) [BEq κ] [Hashable κ] [LawfulBEq κ]
    (extend : (s : ε) → ι s → ε) (Action : ε → Type z) (s : ε) where
  rules : Registry (fun (_ : κ) (a : Accelerator extend Action) => a.Valid s) := {}

namespace Rules

variable [BEq κ] [Hashable κ] [LawfulBEq κ] {extend : (s : ε) → ι s → ε}
  {Action : ε → Type z} {s : ε} (r : Rules κ extend Action s)

def insert (k : κ) (a : Accelerator extend Action) (h : a.Valid s) : Rules κ extend Action s :=
  ⟨r.rules.insert k a h⟩

def push (i : ι s) : Rules κ extend Action (extend s i) :=
  ⟨r.rules.imp fun _ a h => a.push i h⟩

@[inline] def lookup (k : κ) : Option (Action s) :=
  (r.rules.lookup k).map fun ⟨a, h⟩ => a.run s h

end Rules

end Metalean.Checker.Acceleration
