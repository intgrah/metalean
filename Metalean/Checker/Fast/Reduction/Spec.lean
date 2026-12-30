/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Spec

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena} {i r : ExprId}

def Normalizes (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (f : ExprId → CheckM ExprId) :
    Prop :=
  ∀ i, CheckM.Spec F D E (fun a => Caches.Realized a D E i.Typable)
    (fun r a => Caches.Stable a D E (i.Reduces r)) (f i)

theorem Caches.Realized.reduced {b : LocalArena} (h : Realized a D E i.Typable)
    (he : b.Extends a) (hb : b.WF) (hE : E ⊢ ok)
    (hr : Stable b D E (i.Reduces r)) : Realized b D E r.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩ := h
  arena_mono b at hρ hd
  have ⟨_, hd, heq⟩ := hr.apply hb hE hρ hΓ hd ht
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hd, heq.right⟩

theorem Caches.Realized.reduced_type {b : LocalArena} (h : Realized a D E i.IsType)
    (he : b.Extends a) (hb : b.WF) (hE : E ⊢ ok)
    (hr : Stable b D E (i.Reduces r)) : Realized b D E r.IsType := by
  have ⟨_, _, _, _, hρ, hΓ, _, hd, _, ht⟩ := h
  arena_mono b at hρ hd
  have ⟨_, hd, heq⟩ := hr.apply hb hE hρ hΓ hd ht
  exact ⟨_, _, _, _, hρ, hΓ, _, hd, _, heq.right⟩

end Metalean.Checker.Fast
