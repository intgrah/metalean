/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control
public import Metalean.Failure

@[expose] public section

namespace Metalean.Checker.Slow

abbrev Conversion := ExceptT Failure Option

namespace Conversion

def result {α : Type} (x : Conversion α) : Except Failure α :=
  x.run.getD (.error .internal)

open Lean.Order

variable {δ : Type} [Lean.Order.PartialOrder δ] {α : Type}

@[partial_fixpoint_monotone]
theorem monotone_orElse (f : δ → Conversion α) (g : δ → Unit → Conversion α)
    (hf : monotone f) (hg : monotone g) :
    monotone fun x => HOrElse.hOrElse (f x) (g x) := by
  intro x y h
  dsimp only
  have hxy := hf x y h
  generalize f x = a, f y = b at hxy ⊢
  cases hxy with
  | bot => exact FlatOrder.rel.bot
  | refl =>
    cases a with
    | none => exact Lean.Order.PartialOrder.rel_refl
    | some v =>
      cases v with
      | «ok» => exact Lean.Order.PartialOrder.rel_refl
      | error => exact hg x y h ()

variable {k : Nat} {P : Fin k → Prop}

@[partial_fixpoint_monotone]
theorem monotone_sequenceLtM (f : δ → (i : Fin k) → (∀ j < i, P j) → Conversion (PLift (P i)))
    (hf : monotone f) : monotone fun x => Fin.sequenceLtM (f x) := by
  intro x y h
  have go (j : Nat) (hj : j ≤ k) (acc : ∀ i : Fin k, i.val < j → P i) :
      Fin.sequenceLtM.go (f x) j hj acc ⊑ Fin.sequenceLtM.go (f y) j hj acc := by
    induction j, hj, acc using Fin.sequenceLtM.go.induct with
    | case1 j hj acc hlt ih =>
      rw [Fin.sequenceLtM.go, Fin.sequenceLtM.go.eq_def (f y), dite_eq_left hlt, dite_eq_left hlt]
      apply Lean.Order.PartialOrder.rel_trans
      · apply MonoBind.bind_mono_left (hf x y h _ _)
      · exact MonoBind.bind_mono_right fun a => ih a.down
    | case2 j hj acc hlt =>
      rw [Fin.sequenceLtM.go, Fin.sequenceLtM.go.eq_def (f y), dite_eq_right hlt, dite_eq_right hlt]
      exact Lean.Order.PartialOrder.rel_refl
  exact go _ _ _

@[partial_fixpoint_monotone]
theorem monotone_sequenceM (f : δ → (i : Fin k) → Conversion (PLift (P i)))
    (hf : monotone f) : monotone fun x => Fin.sequenceM (f x) :=
  monotone_sequenceLtM (fun x i _ => f x i) fun x y h i _ => hf x y h i

end Conversion

end Metalean.Checker.Slow
