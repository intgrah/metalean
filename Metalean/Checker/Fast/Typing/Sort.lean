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
  {i r t : ExprId}

@[spec] theorem sortLevel_spec (i : ExprId) (post : LevelId → Caches → Prop) :
    ⦃ fun s => ∀ l, s.arena.node? i = some (.sort l) → post l s ⦄
    sortLevel i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [sortLevel]
  rename_i h _ hn l he
  exact h l (he ▸ hn)

theorem ExprId.Sorted.of_whnf {check : Bool} {l : LevelId}
    (hi : Caches.Stable a D E (i.Infers #[] t check))
    (hr : Caches.Stable a D E (t.Reduces r)) (hn : a.node? r = some (.sort l)) :
    Caches.Stable a D E (i.Sorted l check) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e h ht
  have ⟨_, hv, ht⟩ := hi pre he hb hd hE hρ hΓ (h.opens hb #[]) ht
  have ⟨_, hs⟩ := ht.regular
  have ⟨_, hw, hu⟩ := hr pre he hb hd hE hρ hΓ hv hs
  have hn := he.node hn
  cases hw with
  | sort hn' hl =>
    cases Option.some.inj (hn'.symm.trans hn)
    exact ⟨_, hl, .defeqDF hu ht⟩
  | _ => grind

theorem ExprId.Sorted.isProp {check : Bool} {l : LevelId} {c : LevelCell}
    (hi : Caches.Stable a D E (i.Sorted l check))
    (hc : a.level? l = some c) (hz : c.alwaysZero) :
    Caches.Stable a D E i.IsProp := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e hv ht
  have ⟨_, ht⟩ := ht
  have ⟨v, hl, hs⟩ := hi pre he hb hd hE hρ hΓ hv (fun _ => ⟨_, ht⟩)
  have hz : (⟦v⟧ : Level ℓ) = Level.zero :=
    (Level.eval_eq_zero_iff (fun _ => Nat.one_ne_zero) (⟦v⟧ : Level ℓ)).mp
      ((hl.flags hb (he.levels _ _ hc)).1.mp hz)
  rw [hz] at hs
  exact hs

theorem inferSortedLevel_spec (hE : E ⊢ ok)
    {infer : ExprId → Bool → CheckM ExprId} {whnf : ExprId → CheckM ExprId}
    (hi : ∀ i check, InferSpec F D E #[] i check (infer i check)) (hw : Normalizes F D E whnf) :
    SortSpec F D E (fun e check => do
      let l ← sortLevel (← whnf (← infer e check))
      let b := (← readLevel l).alwaysZero
      modifyMemo e l fun m => { m with prop := some b }) := by
  intro e check
  apply CheckM.Spec.withMemo
  intro post s hv hx _ hm
  unfold InferSpec at hi
  unfold Normalizes at hw
  unfold CheckM.Spec at hi hw
  vcgen -errorOnMissingSpec [-modifyMemo_spec, hi, hw]
  case vc1 | vc2 | vc3 => assumption
  case vc4 s₁ _ he hi hs ht =>
    exact (hx.inferred he s₁.arenaWF hE hi hs ht).typable
  case vc5 hi hs ht _ s₂ hv _ hr hn _ hc =>
    arena_mono s₂ at hi hs ht
    have ht := ExprId.Sorted.of_whnf ht hr hn
    refine hm hv (by arena_mono) ⟨hi, hs, ht⟩ ?_
    intro _ h
    exact ⟨⟨h.type, h.core, h.normal, h.delta,
      fun h => ExprId.Sorted.isProp ht hc (Option.some.inj h), h.unit⟩, rfl⟩

theorem isProp_spec {inferSortedLevel : ExprId → Bool → CheckM LevelId}
    (hs : SortSpec F D E inferSortedLevel) :
    Detects F D E ExprId.IsProp (fun t => do
      if let some b := (← memo t).prop then return b
      if (← node t) matches .sort _ then return false
      return (← readLevel (← inferSortedLevel t false)).alwaysZero) := by
  intro t post
  constructor
  intro s ⟨hv, ht, hp⟩
  unfold SortSpec CheckM.Spec at hs
  vcgen [hs]
  case vc1 m hm b hb =>
    refine hp b s hv (.refl _) ?_
    rintro rfl
    exact (hv.memo _ _ hm).prop hb
  case vc2 => exact hp false s hv (.refl _) nofun
  case vc3 => exact hv
  case vc4 => exact ht.typable.inferInput s.arenaWF false
  case vc5 hv he _ _ hs _ hc =>
    exact hp _ _ hv he (ExprId.Sorted.isProp hs hc)

theorem visit.sort_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FCtx) (i : ExprId) (check : Bool) (l : LevelId) :
    Branch F D E G i check (.sort l) (do intern (.sort (← level (.succ l)))) := by
  intro post
  constructor
  intro s ⟨hv, ⟨_, hn⟩, hp⟩
  vcgen
  case vc1 hl hc _ s' _ hr =>
    arena_mono s' at hv hn
    refine hp _ _ hv (by arena_mono) ⟨.sort hn, .closed s'.arenaWF hn rfl, ?_⟩
    intro ζ' b D' E' pre _ hb hd hE ℓ n Γ ρ hρ hΓ e ho _
    arena_mono b at hn hr hl
    obtain ⟨_, hv, rfl⟩ := (ho.closed hb (.closed hb hn rfl)).of_sort hn
    exact ⟨_, .sort hr (.succ hl hc hv), .sortDF⟩

end Metalean.Checker.Fast
