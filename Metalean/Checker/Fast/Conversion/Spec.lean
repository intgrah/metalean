/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Reduction.Spec

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Meta.Judgement
import Metalean.Typing.InstLevel

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {F : FEnv}

judgement Mode.Typed (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e₁ e₂ : Expr ζ ℓ n) : Mode → Prop where

  E[Γ] ⊢ e₁ typ
  E[Γ] ⊢ e₂ typ
  ──────────────────── types
  Mode.Typed E Γ e₁ e₂ .types

  E[Γ] ⊢ e₁ : t
  E[Γ] ⊢ e₂ : t
  ──────────────────── terms {t}
  Mode.Typed E Γ e₁ e₂ .terms

  E[Γ] ⊢ e₁ : t₁
  E[Γ] ⊢ e₂ : t₂
  ∀ u v, ¬ E[Γ] ⊢ t₁ ≡ .forallE u v typ
  ∀ u v, ¬ E[Γ] ⊢ t₂ ≡ .forallE u v typ
  ──────────────────── majors {t₁ t₂}
  Mode.Typed E Γ e₁ e₂ .terms

  E[Γ] ⊢ e₁ : t
  E[Γ] ⊢ e₂ : t
  ──────────────────── arguments {t}
  Mode.Typed E Γ e₁ e₂ .arguments

def ExprId.Comparable (i j : ExprId) (mode : Mode) : Caches.Claim :=
  fun a D E Γ ρ => ∃ e₁ e₂, Denotes a D ρ 0 i e₁ ∧ Denotes a D ρ 0 j e₂ ∧
    mode.Typed E Γ e₁ e₂

def Compares (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (i j : ExprId) (mode : Mode) : CheckM Bool → Prop :=
  CheckM.Spec F D E (fun a => Caches.Realized a D E (i.Comparable j mode))
    (fun v a => v = true → ExprId.Equivalent a D E i j)

def Detects (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (Q : ExprId → Caches.Claim) (f : ExprId → CheckM Bool) : Prop :=
  ∀ i, CheckM.Spec F D E (fun a => Caches.Realized a D E i.IsType)
    (fun v a => v = true → Caches.Stable a D E (Q i)) (f i)

theorem Conversion.of_specs (hE : E ⊢ ok)
    (hw : ∀ ℓ, Normalizes F D E (Fast.whnf F ℓ))
    (hc : ∀ ℓ i j mode, Compares F D E i j mode (@isDefEq F ℓ i j mode)) :
    Conversion F D E (Caches.Valid F D E) := by
  constructor
  · intro ℓ n Γ ρ hΓ i post
    constructor
    intro s ⟨hv, hρ, e, hd, ⟨u, ht⟩, hp⟩
    refine (hw ℓ i post).le_wp s ⟨hv, ⟨_, _, Γ, ρ, hρ, hΓ, e, _, hd, ht⟩, ?_⟩
    intro r s' hv' he hr
    arena_mono s' at hρ hd
    have ⟨v, hd', hm⟩ := hr.apply s'.arenaWF hE hρ hΓ hd ht
    exact hp r s' hv' he v hd' (.ofDefEq hm)
  · intro ℓ n Γ ρ hΓ i j post
    constructor
    intro s ⟨hv, hρ, e₁, e₂, hi, hj, ht₁, ht₂, hp⟩
    refine (hc ℓ i j .types post).le_wp s ⟨hv,
      ⟨_, _, Γ, ρ, hρ, hΓ, e₁, e₂, hi, hj, .types ht₁ ht₂⟩, ?_⟩
    intro r s' hv' he hr
    have ⟨_, ht⟩ := ht₁
    arena_mono s' at hρ hi hj
    exact hp r s' hv' he fun hb => .ofDefEq ((hr hb).defeq hρ hi hj hE hΓ ht)
  intro ℓ n Γ ρ hΓ i j post
  constructor
  intro s ⟨hv, hρ, e₁, e₂, t, hi, hj, ht₁, ht₂, hp⟩
  refine (hc ℓ i j .terms post).le_wp s ⟨hv,
    ⟨_, _, Γ, ρ, hρ, hΓ, e₁, e₂, hi, hj, .terms ht₁ ht₂⟩, ?_⟩
  intro r s' hv' he hr
  arena_mono s' at hρ hi hj
  exact hp r s' hv' he fun hb => (hr hb).defeq hρ hi hj hE hΓ ht₁

variable {a b : LocalArena} {G : FCtx} {i t r : ExprId}

theorem Caches.Realized.comparable_of_inferred (h : Realized a D E (i.CheckInput G t))
    (he : b.Extends a) (hb : b.WF) (hE : E ⊢ ok)
    (hi : ExprId.Linked b D i) (hs : ExprId.Scoped b G.size i)
    (hr : Stable b D E (i.Infers G r true)) :
    Realized b D E (r.Comparable t .types) := by
  have ⟨ℓ, _, _, _, hρ, hΓ, hp⟩ := h
  arena_mono b at hp hρ
  have ⟨hx, ht⟩ := hp
  have ⟨_, hl, hv, hρ, hΓ, hf, hg, _⟩ := hx.levels hb hρ hΓ
  have ⟨e, ho⟩ := hi.opens hb hv hρ hf hs hg
  have ⟨_, hd, ht'⟩ := hr.apply hb hE hρ hΓ ho nofun
  have ⟨_, hd', ht⟩ := ht.castLE hl
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hd, hd', .types ht'.regular ht⟩

end Metalean.Checker.Fast
