/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Conversion.Spec

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Injectivity.Inversion
import Metalean.Typing.InstLevel

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F : FEnv} {a : LocalArena}
  {i j r : ExprId}

theorem Compares.cached {k : CheckM Bool} {mode : Mode} (hE : E ⊢ ok)
    (initial : Bool) (hk : Compares F D E i j mode k) :
    Compares F D E i j mode (do
      if !initial then
        if i == j then return true
        if (← representative i) == (← representative j) then return true
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  vcgen -errorOnMissingSpec [Caches.Valid.representative_spec E D F hE]
  all_goals try assumption
  case vc1 he => exact hp true s hv (.refl _) fun _ => .inl (eq_of_beq he)
  case vc4 he₁ hi _ _ hv he₂ hj he =>
    cases eq_of_beq he
    rw [he₁] at hj
    refine hp _ _ hv ?_ ?_
    · rw [he₂, he₁]
      exact .refl _
    rw [he₂, he₁]
    exact fun _ => hi.trans hE hj.symm
  case vc5 he₁ _ _ s₂ hv he₂ _ _ =>
    have he : s₂.arena = s.arena := he₂.trans he₁
    refine (hk post).le_wp s₂ ⟨hv, he.symm ▸ h, ?_⟩
    exact fun _ _ hv he' => hp _ _ hv (he ▸ he')
  case vc6 => exact (hk post).le_wp s ⟨hv, h, hp⟩

theorem isDefEq_spec (hE : E ⊢ ok)
    {core : ExprId → ExprId → Mode → Bool → CheckM Bool}
    (hc : ∀ i j mode initial, Compares F D E i j mode (core i j mode initial))
    (a b : ExprId) (mode : Mode) :
    Compares F D E a b mode (do
      if a == b then return true
      if (← representative a) == (← representative b) then return true
      let key := if a.idx < b.idx then (a, b) else (b, a)
      if (← get).failed.contains key then return false
      let r ← core a b mode true
      if r then merge a b
      else modify fun s => { s with failed := s.failed.insert key }
      return r) := by
  apply Compares.cached hE false
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  unfold Compares CheckM.Spec at hc
  vcgen [hc, Caches.Valid.merge_spec E D F hE]
  all_goals try assumption
  case vc1 => exact hp false s hv (.refl _) nofun
  case vc5 hr he => exact hr he
  case vc6 he hr _ _ hv ha => apply hp _ _ hv <;> rwa [ha]
  case vc7 hv he hr _ => exact hp _ _ (hv.failed _) he hr

theorem ExprId.IsUnitLike.of_whnf (hr : Caches.Stable a D E (i.Reduces r))
    (hu : Caches.Stable a D E r.IsUnitLike) : Caches.Stable a D E i.IsUnitLike := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ t e₁ e₂ ht ht₁ ht₂
  have ⟨_, hs⟩ := ht₁.regular
  have ⟨_, hw, heq⟩ := hr pre he hb hd hE hρ hΓ ht hs
  exact .defeqDF heq.symm (hu pre he hb hd hE hρ hΓ hw
    (.defeqDF heq ht₁) (.defeqDF heq ht₂))

theorem isUnitLike_spec (hE : E ⊢ ok)
    {whnf : ExprId → CheckM ExprId} {core : ExprId → CheckM Bool}
    (hw : Normalizes F D E whnf) (hc : Detects F D E ExprId.IsUnitLike core) :
    Detects F D E ExprId.IsUnitLike (fun t => do
      let w ← whnf t
      if let some b := (← memo w).unit then return b
      let b ← core w
      modifyMemo w b fun m => { m with unit := some b }) := by
  intro t
  apply CheckM.Spec.withMemo
  intro post s hv ht hp hm
  unfold Normalizes CheckM.Spec at hw
  unfold Detects CheckM.Spec at hc
  vcgen -errorOnMissingSpec [-modifyMemo_spec, hw, hc]
  all_goals try assumption
  case vc2 => exact ht.typable
  case vc3 hv' he hr _ hm b hb =>
    refine hp b _ hv' he ?_
    rintro rfl
    exact ExprId.IsUnitLike.of_whnf hr ((hv'.memo _ _ hm).unit hb)
  case vc5 s₁ _ he hr _ _ _ _ _ => exact ht.reduced_type he s₁.arenaWF hE hr
  case vc6 hr _ _ _ _ _ _ hv he₂ hu =>
    refine hm hv (by arena_mono) (fun h => ExprId.IsUnitLike.of_whnf (hr.mono he₂) (hu h)) ?_
    intro _ h
    exact ⟨⟨h.type, h.core, h.normal, h.delta, h.prop, fun h => hu (Option.some.inj h)⟩, rfl⟩

end Metalean.Checker.Fast
