/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Input
public import Metalean.Checker.Fast.Reduction.Projection

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.List
import Metalean.Typing.Env
import Metalean.Typing.InstLevel

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {D : Interpretation ζ} {a b : LocalArena}
  {ρ : Nat → Option Nat} {Γ : Ctx ζ ℓ 0 n} {F : FEnv} {i x t r v : ExprId}
  {G : FCtx} {check : Bool} {p j : Nat}

theorem ExprId.InferInput.of_proj (h : InferInput G i check a D E Γ ρ)
    (ha : a.WF) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hn : a.node? i = some (.proj p j x)) :
    InferInput G x check a D E Γ ρ := by
  have ⟨hf, hg, ht⟩ := h
  have ⟨_, hu⟩ := hf.info
  refine ⟨hf.of_proj hn, (hg _ hu).at_info (ha.projInfo hn hu), ?_⟩
  intro hc
  have ⟨_, _, ho, ht⟩ := ht hc
  obtain ⟨_, _, rfl, _, hx⟩ := ho.of_proj ha hn
  have ⟨_, _, _, _, _, _, _, _, _, hv, _⟩ := ht.proj_typed hE hΓ
  exact ⟨_, _, hx, hv⟩

theorem ExprId.Infers.proj {k : Nat} {y : ExprId} (hn : a.node? i = some (.proj p j x))
    (hi : Caches.Stable a D E (x.Infers G t check))
    (hw : Caches.Stable a D E (t.Reduces v))
    (hx : Subst.Applies a (.inst G #[]) 0 x y)
    (hj : D.field p j = some k)
    (hp : Caches.Stable a D E (y.Projects k v r)) :
    Caches.Stable a D E (i.Infers G r check) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e hi' ht
  arena_mono b at hn hx
  obtain ⟨_, _, rfl, hl, ho⟩ := hi'.of_proj hb hn
  cases Option.some.inj ((hd.field _ _ _ hj).symm.trans hl)
  have ⟨_, hu, hf⟩ := hi pre he hb hd hE hρ hΓ ho fun h => by
    have ⟨_, ht⟩ := ht h
    have ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := ht.proj_typed hE hΓ
    exact ⟨_, hf⟩
  have ⟨_, ht⟩ := hf.regular
  have ⟨_, hv, heq⟩ := hw pre he hb hd hE hρ hΓ hu ht
  exact hp pre he hb hd hE hρ hΓ (ho.inst hb hx) hv (.defeqDF heq hf)

variable {inferOpen : FCtx → ExprId → Bool → CheckM ExprId} {whnf : ExprId → CheckM ExprId}
  (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c)) (hw : Normalizes F D E whnf)

include hi hw in
theorem visit.proj_spec (hD : D.WF F E) (hf : F.Fields D) (G : FCtx) (i : ExprId)
    (check : Bool) (p j : Nat) (x : ExprId) :
    Branch F D E G i check (.proj p j x) (visit.proj F whnf inferOpen G p j x check) := by
  unfold visit.proj
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  have hx : Caches.Realized s.arena D E (x.InferInput G check) := by
    have ⟨_, _, _, _, hρ, hΓ, hi⟩ := h
    exact ⟨_, _, _, _, hρ, hΓ, hi.of_proj s.arenaWF hD.env hΓ hn⟩
  unfold InferSpec CheckM.Spec at hi
  unfold Normalizes CheckM.Spec at hw
  have hproj := projType_spec hD hf p j
  unfold CheckM.Spec at hproj
  vcgen [hi, hw, hproj, Caches.Valid.instMany_spec F D E]
  all_goals try assumption
  case vc4 s' _ he hl hs hi =>
    exact (hx.inferred he s'.arenaWF hD.env hl hs hi).typable
  case vc7 s₁ _ he₁ hl hs hi _ _ _ hw _ s₃ _ _ _ =>
    arena_mono s₃ at hw
    exact (hx.inferred he₁ s₁.arenaWF hD.env hl hs hi).reduced_type (by arena_mono)
      s₃.arenaWF hD.env hw
  case vc8 hl hs hi _ _ _ hw _ _ _ _ ha _ s₄ hv _ hr =>
    have ⟨j, hj, hp'⟩ := hr
    arena_mono s₄ at hn hl hs hi hw ha
    exact hp _ _ hv (by arena_mono) ⟨.proj hn hj hl,
      (ExprId.Scoped.proj_iff s₄.arenaWF hn).mpr hs, ExprId.Infers.proj hn hi hw ha hj hp'⟩

end

end Metalean.Checker.Fast
