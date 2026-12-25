/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.OmegaCompletePartialOrder

import Mathlib.Order.ScottContinuity.Prod

@[expose] public section

namespace OmegaCompletePartialOrder

variable {W X Y Z : Type*} [OmegaCompletePartialOrder W] [OmegaCompletePartialOrder X]
  [OmegaCompletePartialOrder Y] [OmegaCompletePartialOrder Z]

instance [OrderBot Y] : OrderBot (X →𝒄 Y) where
  bot := .const ⊥
  bot_le _ _ := bot_le

@[fun_prop]
lemma ωScottContinuous.fromProd {f : X × Y → Z}
    (h₁ : ∀ x, ωScottContinuous fun y => f (x, y))
    (h₂ : ∀ y, ωScottContinuous fun x => f (x, y)) : ωScottContinuous f := by
  apply UpperScottContinuousOn.fromProd _ _ (fun x => (h₁ x).monotone) (fun y => (h₂ y).monotone)
  · intro x
    apply UpperScottContinuousOn.mono _ (h₁ x)
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c.map OrderHom.snd, Set.range_comp Prod.snd c⟩
  · intro y
    apply UpperScottContinuousOn.mono _ (h₂ y)
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c.map OrderHom.fst, Set.range_comp Prod.fst c⟩

@[fun_prop]
lemma ContinuousHom.ωScottContinuous_of_apply₂ {f : X → Y →𝒄 Z}
    (h : ∀ y, ωScottContinuous (f · y)) : ωScottContinuous f := by
  apply ωScottContinuous.of_monotone_map_ωSup
  refine ⟨fun _ _ e y => (h y).monotone e, fun c => ?_⟩
  ext y
  exact (h y).map_ωSup c

@[fun_prop]
lemma ContinuousHom.ωScottContinuous_const {f : X → Y} (h : ωScottContinuous f) :
    ωScottContinuous fun x => (ContinuousHom.const (f x) : Z →𝒄 Y) :=
  ContinuousHom.ωScottContinuous_of_apply₂ fun _ => h

@[fun_prop]
lemma ContinuousHom.ωScottContinuous_ofFun {f : X → Y → Z} {hf : ∀ x, ωScottContinuous (f x)}
    (h : ∀ y, ωScottContinuous fun x => f x y) :
    ωScottContinuous fun x => ContinuousHom.ofFun (f x) :=
  ContinuousHom.ωScottContinuous_of_apply₂ h

@[fun_prop]
lemma ContinuousHom.ωScottContinuous_comp {f : W → Y →𝒄 Z} {g : W → X →𝒄 Y}
    (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun w => (f w).comp (g w) :=
  ContinuousHom.ωScottContinuous_of_apply₂ fun _ =>
    ContinuousHom.ωScottContinuous_apply hf
      (ContinuousHom.ωScottContinuous_apply hg ωScottContinuous.const)

namespace ContinuousHom

theorem eq_ωSup {f g : X →𝒄 Y} (c : Chain X) (h : ∀ i, f (c i) = g (c i)) :
    f (ωSup c) = g (ωSup c) := by
  rw [f.continuous, g.continuous]
  apply congrArg ωSup
  ext i : 2
  exact h i

variable [OrderBot X]

noncomputable def leastFix : (X →𝒄 X) →𝒄 X :=
  ωSup (fixedPoints.iterateChain step.toOrderHom ⊥ bot_le)
where
  step : ((X →𝒄 X) →𝒄 X) →𝒄 (X →𝒄 X) →𝒄 X := .ofFun fun g => .ofFun fun f => f (g f)

theorem leastFix_induction (f : X →𝒄 X) {P : X → Prop}
    (hb : P ⊥) (hs : ∀ x, P x → P (f x))
    (hc : ∀ c : Chain X, (∀ i, P (c i)) → P (ωSup c)) : P (leastFix f) := by
  simp only [leastFix, ωSup_def, ωSup_apply]
  apply hc
  intro i
  change P ((leastFix.step^[i] ⊥) f)
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hs _ ih

theorem leastFix_eq (f : X →𝒄 X) : leastFix f = f (leastFix f) := by
  have e := fixedPoints.ωSup_iterate_mem_fixedPoint (leastFix.step (X := X)) ⊥ bot_le
  exact congrArg (fun g : (X →𝒄 X) →𝒄 X => g f) e.symm

theorem leastFix_induction_le (f : X →𝒄 X) {P : X → Prop}
    (hb : P ⊥) (hs : ∀ x, x ≤ f x → x ≤ leastFix f → P x → P (f x))
    (hc : ∀ c : Chain X, (∀ i, P (c i)) → P (ωSup c)) : P (leastFix f) := by
  let Q (x : X) := x ≤ f x ∧ x ≤ leastFix f ∧ P x
  have step (x : X) (h : Q x) : Q (f x) := by
    have ⟨hx, he, ih⟩ := h
    exact ⟨f.monotone hx, (f.monotone he).trans_eq (leastFix_eq f).symm, hs x hx he ih⟩
  have lim (c : Chain X) (h : ∀ i, Q (c i)) : Q (ωSup c) :=
    ⟨ωSup_le _ _ fun i => (h i).1.trans (f.monotone (le_ωSup c i)),
      ωSup_le _ _ fun i => (h i).2.1, hc c fun i => (h i).2.2⟩
  have ⟨_, _, h⟩ : Q (leastFix f) := leastFix_induction f ⟨bot_le, bot_le, hb⟩ step lim
  exact h

end ContinuousHom

variable {m k : Nat}

@[fun_prop] theorem ωScottContinuous_snoc {Y : Type} [OmegaCompletePartialOrder Y]
    {f : X → Fin m → Y} {g : X → Y} (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun x => (Fin.snoc (f x) (g x) : Fin (m + 1) → Y) := by
  apply ωScottContinuous.of_apply₂
  intro i
  cases i using Fin.lastCases <;> simp [hg, hf.apply₂]

@[fun_prop] theorem ωScottContinuous_append {Y : Type} [OmegaCompletePartialOrder Y]
    {f : X → Fin m → Y} {g : X → Fin k → Y} (hf : ωScottContinuous f) (hg : ωScottContinuous g) :
    ωScottContinuous fun x => Fin.append (f x) (g x) := by
  apply ωScottContinuous.of_apply₂
  intro i
  cases i using Fin.addCases <;> simp [hg.apply₂, hf.apply₂]

open scoped Classical in
lemma ωScottContinuous.strict [OrderBot X] [OrderBot Y] {f : X → Y} (hf : ωScottContinuous f) :
    ωScottContinuous fun x => if x = ⊥ then ⊥ else f x := by
  classical
  have hm : Monotone fun x => if x = ⊥ then ⊥ else f x := by
    intro x y h
    dsimp only
    split
    · exact bot_le
    · rename_i hx
      rw [ite_eq_right (show y ≠ ⊥ from fun e => hx (le_bot_iff.mp (h.trans_eq e)))]
      exact hf.monotone h
  refine .of_monotone_map_ωSup ⟨hm, fun c => le_antisymm ?_ (ωSup_le _ _ fun i => hm (le_ωSup c i))⟩
  split
  · exact bot_le
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ ⊥ := by
      by_contra! e
      exact h (le_bot_iff.mp (ωSup_le _ _ fun i => (e i).le))
    rw [hf.map_ωSup]
    apply ωSup_le
    intro j
    have e : c (max i j) ≠ ⊥ := fun a =>
      hi (le_bot_iff.mp ((c.monotone (le_max_left i j)).trans_eq a))
    refine le_trans ?_ (le_ωSup (c.map ⟨_, hm⟩) (max i j))
    simpa [e] using hf.monotone (c.monotone (le_max_right i j))

end OmegaCompletePartialOrder
