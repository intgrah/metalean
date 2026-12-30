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

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {G : FCtx} {check : Bool}
  {i t r x y : ExprId}

theorem ExprId.InferInput.of_binder
    (h : InferInput G i true a D E Γ ρ) (ha : a.WF)
    (hn : a.node? i = some (.lam t y) ∨ a.node? i = some (.forallE t y)) :
    InferInput G t true a D E Γ ρ ∧
      ∀ u, a.info i = some u → ∀ x l r, a.node? x = some (.fvar l r) →
        x.FreshFor a l i → FCtx.FreshFor a x l G u → ∀ w, E[Γ] ⊢ w typ →
          InferInput (G.push x) y true a D E (Γ.snoc w) (Locals.bind a ρ x l n) := by
  have ⟨hf, hg, _⟩ := h
  have ⟨ht, hy⟩ := hf.of_binder hn
  have ⟨_, hu⟩ := hf.info
  obtain ⟨_, _, hd, he, rfl⟩ := ha.binderInfo hn hu
  have hg := hg _ hu
  refine ⟨⟨ht, (hg.subset (.left _ _)).at_info hd, nofun⟩, ?_⟩
  intro v hv x l r hx hf hs w hw
  cases Option.some.inj (hu.symm.trans hv)
  have hg := (hg.subset (.right _ _)).enter ha hx hw (hs.subset (.right _ _))
  exact ⟨hy.enter ha (hf.binder ha hn).2 n, hg.at_info he, nofun⟩

theorem ExprId.Scoped.binder
    (ha : a.WF) (hn : a.node? i = some (.lam t y) ∨ a.node? i = some (.forallE t y))
    (ht : Scoped a G.size t) (hy : Scoped a (G.push x).size y) : Scoped a G.size i :=
  (binder_iff ha hn).mpr ⟨ht, by simpa using hy⟩

def ExprId.Entered (a : LocalArena) (G : FCtx) (i x r : ExprId) : Prop :=
  ∃ l u, a.node? x = some (.fvar l r) ∧ a.info i = some u ∧
    x.FreshFor a l i ∧ FCtx.FreshFor a x l G u

theorem ExprId.Entered.mono (h : Entered a G i x r) (he : b.Extends a) :
    Entered b G i x r := by
  have ⟨_, _, hx, hu, hf, hg⟩ := h
  exact ⟨_, _, he.node hx, he.info hu, hf.mono he hu, hg.mono he⟩

private theorem ExprId.InferInput.of_typed_binder {u : Info}
    (h : InferInput G i false a D E Γ ρ) (ha : a.WF) (hu : a.info i = some u)
    (hn : a.node? i = some (.lam t y) ∨ a.node? i = some (.forallE t y)) :
    ∃ w, Opens a D E Γ ρ G t w ∧ E[Γ] ⊢ w typ ∧
      ∀ {x l r}, a.node? x = some (.fvar l r) → x.FreshFor a l i → FCtx.FreshFor a x l G u →
        InferInput (G.push x) y false a D E (Γ.snoc w) (Locals.bind a ρ x l n) := by
  have ⟨_, _, ht⟩ := h
  have ⟨_, _, ho, ht⟩ := ht rfl
  rcases hn with hn | hn
  · obtain ⟨_, _, rfl, hw, hz⟩ := ho.of_lam ha hn hu
    have ⟨_, hv, ht, _⟩ := ht.lam_inv
    exact ⟨_, hw, hv, fun hx hf hg => (hz hx hv hf hg).inferInput ha ht⟩
  obtain ⟨_, _, rfl, hw, hz⟩ := ho.of_forallE ha hn hu
  have ⟨hv, _, ht⟩ := ht.forallE_inv
  exact ⟨_, hw, hv, fun hx hf hg => (hz hx hv hf hg).inferInput ha ht⟩

theorem ExprId.InferInput.domain (h : InferInput G i check a D E Γ ρ) (ha : a.WF)
    (hn : a.node? i = some (.lam t y) ∨ a.node? i = some (.forallE t y)) :
    InferInput G t check a D E Γ ρ := by
  cases check with
  | true => exact (h.of_binder ha hn).1
  | false =>
    have ⟨_, hu⟩ := h.1.info
    have ⟨_, hw, ⟨_, hv⟩, _⟩ := h.of_typed_binder ha hu hn
    exact hw.inferInput ha hv

def ExprId.CheckedDomain (a : LocalArena) (D : Interpretation ζ) (E : Env ζ)
    (r : ExprId) (check : Bool) : Prop :=
  check = true → Linked a D r ∧ Scoped a 0 r ∧ ∃ k, Caches.Stable a D E (r.Sorted k true)

theorem ExprId.CheckedDomain.mono (h : CheckedDomain a D E r check) (he : b.Extends a) :
    CheckedDomain b D E r check := by
  intro hc
  have ⟨hi, hs, _, hk⟩ := h hc
  exact ⟨hi.mono he, hs.mono he, _, hk.mono he⟩

theorem ExprId.InferInput.enter (h : InferInput G i check a D E Γ ρ)
    (ha : a.WF) (hE : E ⊢ ok) (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (hn : a.node? i = some (.lam t y) ∨ a.node? i = some (.forallE t y))
    (hr : Subst.Applies a (.inst G #[]) 0 t r) (hc : CheckedDomain a D E r check)
    (hx : Entered a G i x r) :
    Linked a D t ∧ Scoped a G.size t ∧ Caches.Realized a D E (y.InferInput (G.push x) check) := by
  have ⟨l, _, hx, hu, hf, hg⟩ := hx
  cases check with
  | true =>
    have ⟨hi, hs, _, hk⟩ := hc rfl
    have ⟨_, _, hd, hρ, hΓ, h⟩ := h.levels ha hρ hΓ
    have ⟨ht, hy⟩ := h.of_binder ha hn
    have ⟨_, hv, hw⟩ := Sorted.isType hk ha hE hρ hΓ hd hi hs (ht.inst ha hr).1
    have ⟨hl, hs⟩ := hr.linked_scoped ha hi hs
    exact ⟨hl, hs, _, _, _, _, hρ.enter ha hx hv, hΓ.snoc hw, hy _ hu _ _ _ hx hf hg _ hw⟩
  | false =>
    have ⟨_, hw, hv, hz⟩ := h.of_typed_binder ha hu hn
    exact ⟨hw.linked, hw.scoped ha, ⟨_, _, _, _, hρ.enter ha hx (hw.inst ha hr),
      hΓ.snoc hv, hz hx hf hg⟩⟩

variable {inferOpen : FCtx → ExprId → Bool → CheckM ExprId}
  (hE : E ⊢ ok) (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c))

include hE hi in
theorem visit.binder_spec (G : FCtx) (i t r y : ExprId) (check : Bool)
    (k : ExprId → ExprId → CheckM ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ Caches.Realized s.arena D E (i.InferInput G check) ∧
      (s.arena.node? i = some (.lam t y) ∨ s.arena.node? i = some (.forallE t y)) ∧
      Subst.Applies s.arena (.inst G #[]) 0 t r ∧ ExprId.CheckedDomain s.arena D E r check ∧
      ∀ x v s', s'.Valid F D E → s'.arena.Extends s.arena → ExprId.Linked s'.arena D i →
        ExprId.Scoped s'.arena G.size i → ExprId.Entered s'.arena G i x r →
        Caches.Realized s'.arena D E v.IsType →
        Caches.Stable s'.arena D E (y.Infers (G.push x) v check) →
        wp (k x v) post (fun _ _ => True) s' ⦄
    (do
      let x ← enter G i r
      let v ← inferOpen (G.push x) y check
      k x v)
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, ⟨_, _, Γ, ρ, hρ, hΓ, h⟩, hn, hr, hc, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (Caches.Valid.enter_spec F D E Γ ρ G i r none _).le_wp s
  have ⟨_, hg, _⟩ := h
  refine ⟨hv, hg, by simp, ?_⟩
  intro u hu x s₁ hv he l hx hf _ hg
  arena_mono s₁ at h hρ hr hc hu hn
  have he' : ExprId.Entered s₁.arena G i x r := ⟨l, u, hx, hu, hf, hg⟩
  have ⟨hl, hs, hy⟩ := h.enter s₁.arenaWF hE hρ hΓ hn hr hc he'
  rw [MonadicWP.wp_bind_eq]
  apply (hi (G.push x) y check _).le_wp s₁
  refine ⟨hv, hy, ?_⟩
  intro v s₂ hv ha ⟨hy₁, hy₂, ht⟩
  arena_mono s₂ at hn hl hs he'
  have hs := ExprId.Scoped.binder s₂.arenaWF hn hs hy₂
  refine hp _ _ s₂ hv (by arena_mono) ?_ hs he'
    (hy.inferred ha s₂.arenaWF hE hy₁ hy₂ ht) ht
  rcases hn with hn | hn
  · exact .lam hn hl hy₁
  exact .forallE hn hl hy₁

end Metalean.Checker.Fast
