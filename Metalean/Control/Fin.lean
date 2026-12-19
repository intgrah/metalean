/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

universe u v

namespace Fin

def mapM {m : Type u → Type v} [Applicative m] {k : Nat} {α : Fin k → Type u}
    (f : (i : Fin k) → m (α i)) : m ((i : Fin k) → α i) :=
  match k with
  | 0 => pure fun i => i.elim0
  | _ + 1 =>
    (fun a r i => match i with
      | ⟨0, _⟩ => a
      | ⟨j + 1, h⟩ => r ⟨j, Nat.lt_of_succ_lt_succ h⟩) <$> f 0 <*> mapM fun i => f i.succ

theorem mapM_eq_pure {m : Type u → Type v} [Applicative m] [LawfulApplicative m]
    {k : Nat} {α : Fin k → Type u} {f : (i : Fin k) → m (α i)} {xs : (i : Fin k) → α i}
    (h : ∀ i, f i = pure (xs i)) : mapM f = pure xs := by
  induction k with
  | zero =>
    rw [mapM]
    exact congrArg pure (funext fun i => i.elim0)
  | succ k ih =>
    rw [mapM, h 0, ih (α := fun i => α i.succ) (xs := fun i => xs i.succ)
      (fun i => h i.succ), map_pure, seq_pure, map_pure]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

@[simp] theorem mapM_some {k : Nat} {α : Fin k → Type u} (xs : (i : Fin k) → α i) :
    mapM (fun i => some (xs i)) = some xs :=
  mapM_eq_pure fun _ => rfl

def sequenceLtM {m : Type → Type v} [Monad m] {k : Nat} {P : Fin k → Prop}
    (f : (i : Fin k) → (∀ j < i, P j) → m (PLift (P i))) : m (PLift (∀ i, P i)) :=
  go 0 (Nat.zero_le k) fun _ h => absurd h (Nat.not_lt_zero _)
where
  go (j : Nat) (hj : j ≤ k) (acc : ∀ i : Fin k, i.val < j → P i) :
      m (PLift (∀ i, P i)) :=
    if hlt : j < k then do
      let ⟨h⟩ ← f ⟨j, hlt⟩ fun i hi => acc i hi
      go (j + 1) hlt fun i hij =>
        if hi : i.val = j then (Fin.ext hi : i = ⟨j, hlt⟩) ▸ h else acc i (by omega)
    else pure ⟨fun i => acc i (by omega)⟩

def sequenceM {m : Type → Type v} [Monad m] {k : Nat} {P : Fin k → Prop}
    (f : (i : Fin k) → m (PLift (P i))) : m (PLift (∀ i, P i)) :=
  sequenceLtM fun i _ => f i

@[simp] theorem sequenceM_pure {m : Type → Type v} [Monad m] [LawfulMonad m]
    {k : Nat} {P : Fin k → Prop} (f : (i : Fin k) → PLift (P i)) :
    (sequenceM (fun i => pure (f i)) : m _) = pure ⟨fun i => (f i).down⟩ := by
  have go (j : Nat) (hj : j ≤ k) (h : ∀ i : Fin k, i.val < j → P i) :
      (sequenceLtM.go (fun i _ => pure (f i)) j hj h : m _) = pure ⟨fun i => (f i).down⟩ := by
    induction j, hj, h using sequenceLtM.go.induct with
    | case1 j hj h hlt ih =>
      rw [sequenceLtM.go, dite_eq_left hlt, pure_bind]
      exact ih (f ⟨j, hlt⟩).down
    | case2 j hj h hlt =>
      rw [sequenceLtM.go, dite_eq_right hlt]
  exact go _ _ _

end Fin
