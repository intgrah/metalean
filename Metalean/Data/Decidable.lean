/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

universe u v

structure HalfDecidable (p : Prop) where
  intro ::
  decide : Bool
  sound : decide = true → p

def decideAnd {p q : Prop} (d : Decidable p) (f : p → Decidable q) : Decidable (p ∧ q) :=
  if hp : p then
    letI := f hp
    decidable_of_iff q ⟨fun hq => ⟨hp, hq⟩, And.right⟩
  else .isFalse fun h => hp h.1

inductive DecidableExists {α : Type u} (P : α → Prop) where
  | isTrue (x : α) : P x → DecidableExists P
  | isFalse : (¬∃ x, P x) → DecidableExists P

namespace DecidableExists

variable {α : Type u} {β : Type v} {P : α → Prop} {Q : β → Prop}

def ofDecidable {p : Prop} (inv : ∀ {x}, P x → p) (f : p → {x // P x}) :
    Decidable p → DecidableExists P
  | .isTrue h => .isTrue (f h).val (f h).property
  | .isFalse h => .isFalse fun ⟨_, hx⟩ => h (inv hx)

def bind (inv : ∀ {y}, Q y → ∃ x, P x) (f : ∀ x, P x → DecidableExists Q) :
    DecidableExists P → DecidableExists Q
  | .isTrue x hx => f x hx
  | .isFalse h => .isFalse fun ⟨_, hy⟩ => h (inv hy)

def decidable : DecidableExists P → Decidable (∃ x, P x)
  | .isTrue x hx => .isTrue ⟨x, hx⟩
  | .isFalse h => .isFalse h

end DecidableExists
