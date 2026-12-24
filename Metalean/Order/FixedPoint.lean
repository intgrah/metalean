/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace Metalean.FixedPoint

variable {K V Y : Type*}

/--
`Eval step i x y` means that `x` in fibre `i` evaluates to `y`.
The step may use recursive values on a family of points where they have already
been derived, provided its result depends only on those values.
-/
inductive Eval (step : (K → V → Y) → K → V → Y) : K → V → Y → Prop where
  | intro (X : K → Set V) (f : K → V → Y) {i : K} {x : V} :
    (∀ g, (∀ j, Set.EqOn (f j) (g j) (X j)) → step f i x = step g i x) →
    (∀ j, ∀ y ∈ X j, Eval step j y (f j y)) →
    Eval step i x (step f i x)

variable {step : (K → V → Y) → K → V → Y} {i : K} {x : V}

theorem Eval.unique {y₁ y₂ : Y} (h₁ : Eval step i x y₁) (h₂ : Eval step i x y₂) :
    y₁ = y₂ := by
  classical
  induction h₁ generalizing y₂ with
  | intro X f hf _ ih =>
    cases h₂ with
    | intro Z g hg h =>
      let r : K → V → Y := fun j y => if y ∈ X j then f j y else g j y
      have e₁ (j : K) : Set.EqOn (f j) (r j) (X j) := fun _ hy => by
        simp [r, hy]
      have e₂ (j : K) : Set.EqOn (g j) (r j) (Z j) := fun y hy => by
        by_cases hx : y ∈ X j
        · simpa [r, hx] using (ih j y hx (h j y hy)).symm
        · simp [r, hx]
      exact (hf r e₁).trans (hg r e₂).symm

theorem induction (Φ : (K → Set V) →o (K → Set V)) (P : K → V → Prop)
    (h : ∀ j, ∀ y ∈ Φ.lfp j, y ∈ Φ (fun k => {z ∈ Φ.lfp k | P k z}) j → P j y)
    (hx : x ∈ Φ.lfp i) : P i x := by
  let X k := {z ∈ Φ.lfp k | P k z}
  have hX : X ≤ Φ.lfp := fun _ _ hz => hz.1
  have hs : Φ X ≤ X := fun j y hy =>
    have hm := Φ.map_le_lfp hX j hy
    ⟨hm, h j y hm hy⟩
  exact (Φ.lfp_le hs i hx).2

variable [Nonempty Y]

noncomputable def run (step : (K → V → Y) → K → V → Y) (i : K) (x : V) : Y :=
  Classical.epsilon (Eval step i x)

theorem Eval.run_eq {y : Y} (h : Eval step i x y) :
    run step i x = y := by
  have hr : Eval step i x (run step i x) := Classical.epsilon_spec ⟨y, h⟩
  exact hr.unique h

theorem equation (Φ : (K → Set V) →o (K → Set V))
    (hs : ∀ X ≤ Φ.lfp, ∀ f g, (∀ j, Set.EqOn (f j) (g j) (X j)) →
      ∀ j, Set.EqOn (step f j) (step g j) (Φ X j))
    (hx : x ∈ Φ.lfp i) :
    run step i x = step (run step) i x := by
  let P j y := Eval step j y (step (run step) j y)
  suffices P i x from this.run_eq
  refine induction Φ P ?_ hx
  intro j y _ hy
  let X k := {z ∈ Φ.lfp k | P k z}
  exact Eval.intro X (run step) (fun g hg => hs X (fun _ _ h => h.1) _ g hg j hy)
    fun _ _ h => h.2.run_eq.symm ▸ h.2

end Metalean.FixedPoint
