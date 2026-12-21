/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Data.Decidable

@[expose] public section

variable {m : Type → Type} [Monad m]

@[inline] def decideAndM {p q : Prop} (d : m (Decidable p))
    (f : p → m (Decidable q)) : m (Decidable (p ∧ q)) := do
  match ← d with
  | .isFalse h => return .isFalse fun hp => h hp.1
  | .isTrue hp =>
    let d ← f hp
    return @decidable_of_decidable_of_iff q _ d ⟨fun hq => ⟨hp, hq⟩, And.right⟩

@[inline] def DecidableExists.bindM {α β : Type} {P : α → Prop} {Q : β → Prop}
    (d : m (DecidableExists P)) (inv : ∀ {y}, Q y → ∃ x, P x)
    (f : ∀ x, P x → m (DecidableExists Q)) : m (DecidableExists Q) := do
  match ← d with
  | .isTrue x hx => f x hx
  | .isFalse h => return .isFalse fun ⟨_, hy⟩ => h (inv hy)

@[inline] def Fin.decideForallLtM {k : Nat} {P : Fin k → Prop}
    (f : (i : Fin k) → (∀ j < i, P j) → m (Decidable (P i))) :
    m (Decidable (∀ i, P i)) := do
  let d : ExceptT (PLift (¬∀ i, P i)) m (PLift (∀ i, P i)) :=
    sequenceLtM fun i h => do
      match ← f i h with
      | .isTrue hi => return ⟨hi⟩
      | .isFalse hi => throw ⟨fun hs => hi (hs i)⟩
  match ← d.run with
  | .ok ⟨h⟩ => return .isTrue h
  | .error ⟨h⟩ => return .isFalse h

@[inline] def Fin.decideForallM {k : Nat} {P : Fin k → Prop}
    (f : (i : Fin k) → m (Decidable (P i))) : m (Decidable (∀ i, P i)) :=
  decideForallLtM fun i _ => f i
