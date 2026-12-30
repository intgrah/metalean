/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Reduction.Spec

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F : FEnv}

theorem whnfCore_spec (hE : E ⊢ ok) {core : ExprId → CheckM ExprId}
    {step : ExprId → ExprNode → CheckM (Option ExprId)} (hc : Normalizes F D E core)
    (hs : ∀ i n, CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable ∧ a.node? i = some n)
      (fun r a => ∀ j, r = some j → Caches.Stable a D E (i.Reduces j)) (step i n)) :
    Normalizes F D E (fun e => do
      if let some w := (← memo e).core.get? then return w
      let n ← node e
      if n.isWhnf then return e
      let v ← step e n
      let w ← match v with
        | some r => core r
        | none => pure e
      modifyMemo e w fun m => { m with core := .some w }) := by
  intro e
  apply CheckM.Spec.withMemo
  intro post s hv hx hp hm
  unfold Normalizes CheckM.Spec at hc
  unfold CheckM.Spec at hs
  vcgen -errorOnMissingSpec [-modifyMemo_spec, hc, hs]
  all_goals try assumption
  case vc1 hm _ he => exact hp _ s hv (.refl _) ((hv.memo _ _ hm).core _ he)
  case vc2 => exact hp e s hv (.refl _) (.refl _)
  case vc7 s₁ _ he hr _ hh => exact hx.reduced he s₁.arenaWF hE (hr _ hh)
  case vc8 hr _ hh _ _ hv he₂ hw =>
    have hr := ExprId.Reduces.trans ((hr _ hh).mono he₂) hw
    exact hm hv (by arena_mono) hr fun _ h => ⟨h.setCore hr, rfl⟩
  case vc9 hv he _ _ =>
    exact hm hv he (.refl _) fun _ h => ⟨h.setCore (.refl _), rfl⟩

theorem whnf_spec (hE : E ⊢ ok) {whnf core delta : ExprId → CheckM ExprId}
    (hw : Normalizes F D E whnf) (hc : Normalizes F D E core) (hd : Normalizes F D E delta) :
    Normalizes F D E (fun e => do
      if let some w := (← memo e).normal.get? then return w
      if (← node e).isWhnf then return e
      let r ← core e
      let w ← if (← isDelta F r).isSome then do
        whnf (← delta r)
      else pure r
      modifyMemo e w fun m => { m with normal := .some w }) := by
  intro e
  apply CheckM.Spec.withMemo
  intro post s hv hx hp hm
  unfold Normalizes CheckM.Spec at hw hc hd
  vcgen -errorOnMissingSpec [-modifyMemo_spec, hw, hc, hd]
  all_goals try assumption
  case vc1 hm _ he => exact hp _ s hv (.refl _) ((hv.memo _ _ hm).normal _ he)
  case vc2 => exact hp e s hv (.refl _) (.refl _)
  case vc6 s₁ _ he hr _ _ => exact hx.reduced he s₁.arenaWF hE hr
  case vc8 s₁ _ he₁ hr _ _ _ s₂ _ he₂ hd =>
    exact (hx.reduced he₁ s₁.arenaWF hE hr).reduced he₂ s₂.arenaWF hE hd
  case vc9 hr _ _ _ _ _ _ hd _ s₃ hv _ hw =>
    arena_mono s₃ at hr hd
    have hr := ExprId.Reduces.trans hr (.trans hd hw)
    exact hm hv (by arena_mono) hr fun _ h => ⟨h.setNormal hr, rfl⟩
  case vc10 hv he hr _ _ =>
    exact hm hv he hr fun _ h => ⟨h.setNormal hr, rfl⟩

end Metalean.Checker.Fast
