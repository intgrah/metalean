/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Binder
public import Metalean.Checker.Fast.Typing.Sort

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Typing.InstLevel
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena}
  {F : FEnv} {G : FCtx} {check : Bool} {i t r v x y z w : ExprId} {j k l : LevelId}

theorem LevelId.Denotes.zero_of_flag {c : LevelCell} {ℓ : Nat} {u : RawLevel ℓ}
    (h : Denotes a.level? j u) (ha : a.WF) (hc : a.level? j = some c) (hz : c.alwaysZero) :
    (⟦u⟧ : Level ℓ) = Level.zero :=
  (Level.eval_eq_zero_iff (fun _ => Nat.one_ne_zero) (⟦u⟧ : Level ℓ)).mp ((h.flags ha hc).1.mp hz)

def LevelId.Imax (a : LocalArena) (j k l : LevelId) : Prop :=
  ∀ ⦃b : LocalArena⦄, b.Extends a → b.WF → ∀ {ℓ : Nat} {u v : RawLevel ℓ},
    Denotes b.level? j u → Denotes b.level? k v →
      ∃ w : RawLevel ℓ, Denotes b.level? l w ∧ (⟦w⟧ : Level ℓ) = Level.imax ⟦u⟧ ⟦v⟧

theorem visit.imax_spec (j k : LevelId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ r s', s'.Extends s → ∀ l, s'.arena.node? r = some (.sort l) →
        LevelId.Imax s'.arena j k l → post r s' ⦄
    (do
      let l ← if (← readLevel k).alwaysZero then level .zero
        else if (← readLevel j).alwaysZero || j == k then pure k
        else level (.imax j k)
      intern (.sort l))
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s hp
  vcgen
  case vc1 hk _ _ hz _ _ _ _ hl hn _ _ _ hr =>
    apply hp _ _ (by arena_mono) _ hr
    intro b _ hb ℓ u v hu hv
    arena_mono b at hl hk
    refine ⟨.zero, .zero hl hn, ?_⟩
    rw [hv.zero_of_flag hb hk hz, Level.imax_zero]
    rfl
  case vc2 hj _ h _ _ he hr =>
    apply hp _ _ he _ hr
    intro b _ hb ℓ u v hu hv
    refine ⟨_, hv, ?_⟩
    rcases Bool.or_eq_true_iff.mp h with hz | heq
    · arena_mono b at hj
      rw [hu.zero_of_flag hb hj hz]
      exact Level.ext (by simp)
    cases eq_of_beq heq
    cases hu.unique hv
    exact Level.ext (by simp)
  case vc3 hl hn _ _ _ hr =>
    apply hp _ _ (by arena_mono) _ hr
    intro b _ _ ℓ u v hu hv
    arena_mono b at hl
    exact ⟨_, .imax hl hn hu hv, rfl⟩

theorem ExprId.Infers.forallE
    (hn : a.node? i = some (.forallE t y)) (hr : Subst.Applies a (.inst G #[]) 0 t r)
    (hs : Caches.Stable a D E (r.Sorted j check)) (he : Entered a G i x r)
    (hi : Caches.Stable a D E (y.Infers (G.push x) v check))
    (hw : Caches.Stable a D E (v.Reduces w)) (hv : a.node? w = some (.sort k))
    (hl : LevelId.Imax a j k l) (hz : a.node? z = some (.sort l)) :
    Caches.Stable a D E (i.Infers G z check) := by
  intro ζ' b D' E' pre ha hb hd hE ℓ n Γ ρ hρ hΓ e ho hp
  arena_mono b at he hn hr hv hz
  have ⟨_, _, hx, hu, hf, hg⟩ := he
  obtain ⟨u, d, rfl, ht, hy⟩ := ho.of_forallE hb hn hu
  have h := ht.inst hb hr
  have hp (hc : check = false) : (∃ t, E'[Γ] ⊢ u : t) ∧ ∃ t, E'[Γ.snoc u] ⊢ d : t := by
    have ⟨_, ht⟩ := hp hc
    have ⟨⟨_, hu⟩, _, hd⟩ := ht.forallE_inv
    exact ⟨⟨_, hu⟩, _, hd⟩
  have ⟨_, hj, ht⟩ := hs pre ha hb hd hE hρ hΓ h fun hc => (hp hc).1
  have hρ := hρ.enter hb hx h
  have hΓ := hΓ.snoc ⟨_, ht⟩
  have ⟨_, hd', hty⟩ := hi pre ha hb hd hE hρ hΓ (hy hx ⟨_, ht⟩ hf hg) fun hc => (hp hc).2
  have ⟨_, ht'⟩ := hty.regular
  have ⟨_, hw, hu⟩ := hw pre ha hb hd hE hρ hΓ hd' ht'
  obtain ⟨_, hk, rfl⟩ := hw.of_sort hv
  have ⟨_, hl, heq⟩ := hl ha hb hj hk
  refine ⟨_, .sort hz hl, ?_⟩
  rw [heq]
  exact .forallEDF ht (.defeqDF hu hty) (.defeqDF hu hty)

variable {inferSortedLevel : ExprId → Bool → CheckM LevelId}
  {inferOpen : FCtx → ExprId → Bool → CheckM ExprId} {whnf : ExprId → CheckM ExprId}
  (hE : E ⊢ ok) (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c))
  (hs : SortSpec F D E inferSortedLevel) (hw : Normalizes F D E whnf)

include hE hi hs hw in
theorem visit.forallE_spec (G : FCtx) (i : ExprId) (check : Bool) (t y : ExprId) :
    Branch F D E G i check (.forallE t y)
      (visit.forallE whnf inferOpen inferSortedLevel G i t y check) := by
  unfold visit.forallE
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  have ⟨_, _, _, _, hρ, hΓ, h⟩ := h
  have ht := h.domain s.arenaWF (.inr hn)
  rw [MonadicWP.wp_bind_eq]
  apply (Caches.Valid.instMany_spec F D E G t #[] _).le_wp s
  refine ⟨hv, ?_⟩
  intro r s₀ hv _ hr
  arena_mono s₀ at hρ ht
  rw [MonadicWP.wp_bind_eq]
  apply (hs r check _).le_wp s₀
  refine ⟨hv, ⟨_, _, _, _, hρ, hΓ, ht.inst s₀.arenaWF hr⟩, ?_⟩
  intro j s₁ hv _ ⟨hl, hs, hj⟩
  arena_mono s₁ at hr hρ h hn
  apply (binder_spec hE hi G i t r y check _ post).le_wp s₁
  refine ⟨hv, ⟨_, _, _, _, hρ, hΓ, h⟩, .inr hn, hr, ?_, ?_⟩
  · rintro rfl
    exact ⟨hl, hs, _, hj⟩
  intro x v s₂ hv _ hl hs hx ht hi
  rw [MonadicWP.wp_bind_eq]
  apply (hw v _).le_wp s₂
  refine ⟨hv, ht.typable, ?_⟩
  intro w s₃ hv _ hw
  rw [MonadicWP.wp_bind_eq]
  apply (sortLevel_spec w _).le_wp s₃
  intro k hk
  apply (imax_spec j k post).le_wp s₃
  intro z s₄ he₄ l hz hl'
  arena_mono s₄ at hl hs hn hr hj hx hi hw hk
  exact hp _ _ (hv.mono he₄) (by arena_mono)
    ⟨hl, hs, ExprId.Infers.forallE hn hr hj hx hi hw hk hl' hz⟩

end

end Metalean.Checker.Fast
