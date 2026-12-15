/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

universe u v

/--
If the proposition `p` is true, does nothing, returning a proof of `p`, else fails (using `failure`).
-/
@[always_inline, inline] def guardProof {f : Type → Type u} [Alternative f]
    (p : Prop) [Decidable p] : f (PLift p) :=
  if h : p then pure ⟨h⟩ else failure

@[always_inline, inline] def guardProofOr {ε : Type u} {m : Type → Type v} [Monad m]
    [MonadExcept ε m] (p : Prop) [Decidable p] (e : ε) : m (PLift p) :=
  if h : p then pure ⟨h⟩ else throw e

namespace Fin

def mapM {m : Type u → Type v} [Applicative m] {k : Nat} {α : Fin k → Type u}
    (f : (i : Fin k) → m (α i)) : m ((i : Fin k) → α i) :=
  match k with
  | 0 => pure fun i => i.elim0
  | _ + 1 =>
    (fun a r i => match i with
      | ⟨0, _⟩ => a
      | ⟨j + 1, h⟩ => r ⟨j, Nat.lt_of_succ_lt_succ h⟩) <$> f 0 <*> mapM fun i => f i.succ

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
