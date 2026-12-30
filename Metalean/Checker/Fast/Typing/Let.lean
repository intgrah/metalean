/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Input

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Injectivity.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {G : FCtx} {i t r x y : ExprId}

theorem ExprId.InferInput.of_letE {z : ExprId}
    (h : InferInput G i true a D E Γ ρ) (ha : a.WF)
    (hn : a.node? i = some (.letE t y z)) :
    InferInput G t true a D E Γ ρ ∧ InferInput G y true a D E Γ ρ ∧
      ∀ x d w, Denotes a D ρ 0 x d → E[Γ] ⊢ d : w →
        InferInput (G.push x) z true a D E Γ ρ := by
  have ⟨hf, hg, _⟩ := h
  have ⟨ht, hy, hz⟩ := hf.of_letE hn
  have ⟨_, hu⟩ := hf.info
  obtain ⟨_, _, _, hd, he, hb, rfl⟩ := ha.letInfo hn hu
  have hg := hg _ hu
  have hg' := hg.subset (.left _ _)
  exact ⟨⟨ht, (hg'.subset (.left _ _)).at_info hd, nofun⟩,
    ⟨hy, (hg'.subset (.right _ _)).at_info he, nofun⟩, fun _ _ _ hx hw =>
      ⟨hz, ((hg.subset (.right _ _)).push hx hw).at_info hb, nofun⟩⟩

theorem ExprId.Scoped.letE {v : ExprId}
    (ha : a.WF) (hn : a.node? i = some (.letE t v y))
    (ht : Scoped a G.size t) (hv : Scoped a G.size v)
    (hy : Scoped a (G.push x).size y) : Scoped a G.size i :=
  (letE_iff ha hn).mpr ⟨ht, hv, by simpa using hy⟩

theorem ExprId.Checks.letE {v z : ExprId} {k : LevelId}
    (hn : a.node? i = some (.letE y v z))
    (hr : Subst.Applies a (.inst G #[]) 0 y r)
    (hs : Caches.Stable a D E (r.Sorted k true))
    (hx : Subst.Applies a (.inst G #[]) 0 v x)
    (hv : Caches.Stable a D E (x.Checks #[] r))
    (hc : Caches.Stable a D E (z.Checks (G.push x) t)) :
    Caches.Stable a D E (i.Checks G t) := by
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e T ho hT hty
  arena_mono b at hn hr hx
  obtain ⟨_, _, _, rfl, hu, ha, hz⟩ := ho.of_letE hb hn
  have hu := hu.inst hb hr
  have ha := ha.inst hb hx
  have ⟨_, _, hsort⟩ := hs pre he hb hD hE hρ hΓ hu nofun
  have hv := hv pre he hb hD hE hρ hΓ (ha.opens hb #[]) hu ⟨_, hsort⟩
  have hc := hc pre he hb hD hE hρ hΓ (hz ha hv) hT hty
  have ⟨_, hty⟩ := hty
  exact (Defeq.zeta hsort hv hty hc).left

theorem ExprId.InferInput.letValue {z : ExprId} {k : LevelId}
    (h : InferInput G i true a D E Γ ρ) (ha : a.WF) (hE : E ⊢ ok)
    (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok) (hn : a.node? i = some (.letE t y z))
    (hr : Subst.Applies a (.inst G #[]) 0 t r) (hx : Subst.Applies a (.inst G #[]) 0 y x)
    (hi : Linked a D r) (hv : Scoped a 0 r) (hs : Caches.Stable a D E (r.Sorted k true)) :
    Caches.Realized a D E (x.CheckInput #[] r) ∧
    ∀ {b : LocalArena}, b.Extends a → b.WF → Linked b D x → Scoped b 0 x →
      Caches.Stable b D E (x.Checks #[] r) →
      Caches.Realized b D E (z.InferInput (G.push x) true) ∧
      ∀ u, IsType u a D E Γ ρ → Caches.Realized b D E (z.CheckInput (G.push x) u) := by
  have ⟨ht, hy, _⟩ := h.of_letE ha hn
  have ht := (ht.inst ha hr).1
  have hy := hy.inst ha hx
  constructor
  · have ⟨_, hl, hd, hρ, hΓ, hy⟩ := hy.levels ha hρ hΓ
    exact ⟨_, _, _, _, hρ, hΓ, hy, Sorted.isType hs ha hE hρ hΓ hd hi hv ht⟩
  intro b he hb hl hu hc
  arena_mono b at h hρ hn hs hi hv ht
  have ⟨_, hk, hd, hρ, hΓ, h⟩ := h.levels hb hρ hΓ
  have ⟨_, _, hz⟩ := h.of_letE hb hn
  have ⟨_, hx⟩ := hl.closed hb hd hρ (hy.1.mono he) hu
  have ⟨_, hr, ht⟩ := Sorted.isType hs hb hE hρ hΓ hd hi hv ht
  have hz := hz _ _ _ hx (hc.apply hb hE hρ hΓ (hx.opens hb #[]) hr ht)
  exact ⟨⟨_, _, _, _, hρ, hΓ, hz⟩, fun _ hu =>
    ⟨_, _, _, _, hρ, hΓ, hz, (hu.mono he).castLE hk⟩⟩

variable {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {inferOpen : FCtx → ExprId → Bool → CheckM ExprId}
  {inferSortedLevel : ExprId → Bool → CheckM LevelId}
  (hE : E ⊢ ok)
  (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c))
  (hs : SortSpec F D E inferSortedLevel)
  (hc : CheckSpec F D E checkAgainst)

include hE hc hs in
theorem checkAgainst.letE_spec (G : FCtx) (e t u y z : ExprId) :
    Branch F D E G e t (.letE u y z)
      (Fast.checkAgainst.letE inferSortedLevel checkAgainst G t u y z) := by
  unfold Fast.checkAgainst.letE
  intro post
  constructor
  intro s ⟨hv, ⟨⟨ℓ, n, Γ, ρ, hρ, hΓ, he, ht⟩, hn⟩, hp⟩
  have ⟨hu, _⟩ := he.of_letE s.arenaWF hn
  rw [MonadicWP.wp_bind_eq]
  refine (Caches.Valid.instMany_spec F D E G u #[] _).le_wp s ⟨hv, ?_⟩
  intro r s₁ hv _ hr
  arena_mono s₁ at hρ hu
  rw [discard, LawfulFunctor.map_const, Function.comp_apply, bind_map_left, MonadicWP.wp_bind_eq]
  refine (hs r true _).le_wp s₁ ⟨hv,
    ⟨_, _, _, _, hρ, hΓ, hu.inst s₁.arenaWF hr⟩, ?_⟩
  intro k s₂ hv _ ⟨hl, hu, hs⟩
  rw [MonadicWP.wp_bind_eq]
  refine (Caches.Valid.instMany_spec F D E G y #[] _).le_wp s₂ ⟨hv, ?_⟩
  intro x s₃ hv _ hx
  arena_mono s₃ at he hρ hn hr hl hu hs ht
  have ⟨hy, hz⟩ := he.letValue s₃.arenaWF hE hρ hΓ hn hr hx hl hu hs
  rw [MonadicWP.wp_bind_eq]
  refine (hc #[] x r _).le_wp s₃ ⟨hv, hy, ?_⟩
  intro _ s₄ hv he₄ ⟨hy, hy', hx'⟩
  have ⟨_, hz⟩ := hz he₄ s₄.arenaWF hy hy' hx'
  have ⟨hy, hy'⟩ := (hx.mono he₄).linked_scoped s₄.arenaWF hy hy'
  refine (hc (G.push x) z t _).le_wp s₄ ⟨hv, hz t ht, ?_⟩
  intro _ s₅ hv _ ⟨hz, hz', ht⟩
  arena_mono s₅ at hn hr hl hu hs hx hx' hy hy'
  have ⟨hl, hu⟩ := hr.linked_scoped s₅.arenaWF hl hu
  exact hp _ _ hv (by arena_mono) ⟨.letE hn hl hy hz, .letE s₅.arenaWF hn hu hy' hz',
    .letE hn hr hs hx hx' ht⟩

variable {v z : ExprId} {check : Bool}

theorem ExprId.Infers.letE (hn : a.node? i = some (.letE t y z))
    (hx : Subst.Applies a (.inst G #[]) 0 y x)
    (hc : check = true → ∃ r k, Subst.Applies a (.inst G #[]) 0 t r ∧
      Caches.Stable a D E (r.Sorted k true) ∧ Caches.Stable a D E (x.Checks #[] r))
    (hi : Caches.Stable a D E (z.Infers (G.push x) v check)) :
    Caches.Stable a D E (i.Infers G v check) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho hp
  arena_mono b at hn hx
  obtain ⟨u, d, w, rfl, hu, ha, hz⟩ := ho.of_letE hb hn
  have ha := ha.inst hb hx
  have ⟨⟨_, hs⟩, hv, ht⟩ : E'[Γ] ⊢ u typ ∧ E'[Γ] ⊢ d : u ∧
      (check = false → ∃ r, E'[Γ] ⊢ w.inst d : r) := by
    cases check with
    | false =>
      have ⟨_, hp⟩ := hp rfl
      have ⟨_, hu, hv, ht, _⟩ := hp.letE_inv
      exact ⟨hu, hv, fun _ => ⟨_, ht⟩⟩
    | true =>
      have ⟨_, _, hr, hs, hc⟩ := hc rfl
      have hu := hu.inst hb (hr.mono he)
      have ⟨_, _, hs⟩ := hs pre he hb hd hE hρ hΓ hu nofun
      exact ⟨⟨_, hs⟩, hc pre he hb hd hE hρ hΓ (ha.opens hb #[]) hu ⟨_, hs⟩, nofun⟩
  have ⟨_, hr, hi⟩ := hi pre he hb hd hE hρ hΓ (hz ha hv) ht
  have ⟨_, ht⟩ := hi.regular
  exact ⟨_, hr, (Defeq.zeta hs hv ht hi).left⟩

include hE hi hs hc in
theorem visit.letE_spec (G : FCtx) (i : ExprId) (check : Bool) (t y z : ExprId) :
    Branch F D E G i check (.letE t y z)
      (visit.letE inferOpen inferSortedLevel checkAgainst G t y z check) := by
  unfold visit.letE
  intro post
  constructor
  intro s ⟨hv, ⟨⟨ℓ, n, Γ, ρ, hρ, hΓ, he⟩, hn⟩, hp⟩
  rw [MonadicWP.wp_bind_eq]
  refine (Caches.Valid.instMany_spec F D E G y #[] _).le_wp s ⟨hv, ?_⟩
  intro x s₁ hv _ hx
  cases check with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨_, _, ht⟩ := he
    have ⟨_, _, ho, ht⟩ := ht rfl
    have hl := ho.linked
    have hu := ho.scoped s.arenaWF
    arena_mono s₁ at ho hn hρ
    obtain ⟨_, _, _, rfl, _, hy, hz⟩ := ho.of_letE s₁.arenaWF hn
    have ⟨_, _, hy', ht, _⟩ := ht.letE_inv
    have hz := (hz (hy.inst s₁.arenaWF hx) hy').inferInput (check := false) s₁.arenaWF ht
    refine (hi (G.push x) z false post).le_wp s₁ ⟨hv, ⟨_, _, _, _, hρ, hΓ, hz⟩, ?_⟩
    intro _ s₂ hv _ ⟨_, _, hi⟩
    arena_mono s₂ at hl hu hn hx
    exact hp _ _ hv (by arena_mono) ⟨hl, hu, .letE hn hx nofun hi⟩
  | true =>
    simp only [↓reduceIte]
    have ⟨ht, _⟩ := he.of_letE s.arenaWF hn
    rw [MonadicWP.wp_bind_eq]
    refine (Caches.Valid.instMany_spec F D E G t #[] _).le_wp s₁ ⟨hv, ?_⟩
    intro r s₂ hv _ hr
    arena_mono s₂ at hρ ht
    rw [discard, LawfulFunctor.map_const, Function.comp_apply, bind_map_left, MonadicWP.wp_bind_eq]
    refine (hs r true _).le_wp s₂ ⟨hv,
      ⟨_, _, _, _, hρ, hΓ, ht.inst s₂.arenaWF hr⟩, ?_⟩
    intro k s₃ hv _ ⟨hl, hu, hs⟩
    arena_mono s₃ at he hρ hn hr hx
    have ⟨hy, hz⟩ := he.letValue s₃.arenaWF hE hρ hΓ hn hr hx hl hu hs
    rw [MonadicWP.wp_bind_eq]
    refine (hc #[] x r _).le_wp s₃ ⟨hv, hy, ?_⟩
    intro _ s₄ hv he₄ ⟨hy, hy', hx'⟩
    have ⟨hz, _⟩ := hz he₄ s₄.arenaWF hy hy' hx'
    have ⟨hy, hy'⟩ := (hx.mono he₄).linked_scoped s₄.arenaWF hy hy'
    refine (hi (G.push x) z true post).le_wp s₄ ⟨hv, hz, ?_⟩
    intro _ s₅ hv _ ⟨hz, hz', ht⟩
    arena_mono s₅ at hn hr hl hu hs hx hx' hy hy'
    have ⟨hl, hu⟩ := hr.linked_scoped s₅.arenaWF hl hu
    exact hp _ _ hv (by arena_mono) ⟨.letE hn hl hy hz, .letE s₅.arenaWF hn hu hy' hz',
      .letE hn hx (fun _ => ⟨_, _, hr, hs, hx'⟩) ht⟩

end Metalean.Checker.Fast
