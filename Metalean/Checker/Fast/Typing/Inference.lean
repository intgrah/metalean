/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Variable
public import Metalean.Checker.Fast.Typing.Sort
public import Metalean.Checker.Fast.Typing.Literal
public import Metalean.Checker.Fast.Typing.Application
public import Metalean.Checker.Fast.Typing.Projection
public import Metalean.Checker.Fast.Typing.Lambda
public import Metalean.Checker.Fast.Typing.Forall
public import Metalean.Checker.Fast.Typing.Let

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}

theorem visit_spec {whnf : ExprId → CheckM ExprId}
    {inferOpen : FCtx → ExprId → Bool → CheckM ExprId}
    {inferSortedLevel : ExprId → Bool → CheckM LevelId}
    {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
    (h : F.Valid D E) (hw : Normalizes F D E whnf) (hc : CheckSpec F D E checkAgainst)
    (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c)) (hs : SortSpec F D E inferSortedLevel)
    (G : FCtx) (i : ExprId) (check : Bool) :
    InferSpec F D E G i check (visit F whnf inferOpen inferSortedLevel checkAgainst G i check) := by
  intro post
  constructor
  intro s ⟨hv, hx, hp⟩
  unfold visit
  rw [MonadicWP.wp_bind_eq]
  apply (node_spec i _).le_wp s
  intro n hn
  have branch {f : CheckM ExprId} (hb : visit.Branch F D E G i check n f) :=
    (hb post).le_wp s ⟨hv, ⟨hx, hn⟩, hp⟩
  cases n with
  | bvar j => exact branch (visit.bvar_spec (hi #[]) G i check j)
  | fvar j t => exact branch (visit.fvar_spec F D E G i check j t)
  | sort l => exact branch (visit.sort_spec F D E G i check l)
  | const p ls => exact branch (visit.const_spec h.wf.valid p ls G i check)
  | app f xs => exact branch (visit.app_spec h.wf.env hc hw hi h.wf.valid G i f xs check)
  | proj p j x => exact branch (visit.proj_spec hi hw h.wf h.fields G i check p j x)
  | forallE t y => exact branch (visit.forallE_spec h.wf.env hi hs hw G i check t y)
  | lam t y => exact branch (visit.lam_spec h.wf.env hi hs G i check t y)
  | letE t y z => exact branch (visit.letE_spec h.wf.env hi hs hc G i check t y z)
  | natLit v => exact branch (visit.natLit_spec h.wf h.inductives h.naturals G i check v)
  | strLit v => exact branch (visit.strLit_spec h.wf h.inductives h.naturals hc hs G i check v)
  | byteArrayLit v =>
    exact branch (visit.byteArrayLit_spec h.wf h.inductives h.naturals hc hs G i check v)

variable {a : LocalArena} {i t : ExprId}

theorem InferSpec.memo {G : FCtx} {check : Bool} {x : CheckM ExprId}
    (h : InferSpec F D E G i check x) :
    InferSpec F D E G i check (do
      let t ← x
      modifyMemo i t fun m => { m with type := .entry G t check }) := by
  apply CheckM.Spec.withMemo
  intro post s hv hi _ hm
  rw [MonadicWP.wp_bind_eq]
  refine (h _).le_wp s ⟨hv, hi, ?_⟩
  intro _ s' hv he ⟨hi, hs, ht⟩
  exact hm hv he ⟨hi, hs, ht⟩ fun _ h =>
    ⟨⟨.entry hi hs ht, h.core, h.normal, h.delta, h.prop, h.unit⟩, rfl⟩

variable {visit : FCtx → ExprId → Bool → CheckM ExprId}
  (hv : ∀ G i check, InferSpec F D E G i check (visit G i check))

open visit in
include hv in
theorem infer_spec (e : ExprId) (check : Bool) :
    InferSpec F D E #[] e check (do
      if let .entry G t checked := (← memo e).type then
        if G.isEmpty && (!check || checked) then return t
      if let .fvar _ t ← node e then return t
      let t ← visit #[] e check
      modifyMemo e t fun m => { m with type := .entry #[] t check }) := by
  intro post
  constructor
  intro s ⟨hs, hx, hp⟩
  vcgen -errorOnMissingSpec
  case vc1 hm G _ _ he hc =>
    have ⟨_, _, _, _, _, _, hf, _⟩ := hx
    have ⟨_, hu⟩ := hf.info
    have ht := (hs.memo _ _ hm).type
    rw [he] at ht
    have ⟨hg, hc⟩ := Bool.and_eq_true _ _ |>.mp hc
    cases Array.isEmpty_iff.mp hg
    exact hp _ s hs (.refl _) (ht.infers s.arenaWF hu (fun _ _ _ => rfl) hc)
  case vc2 hn j t he | vc4 hn j t he =>
    have h := (fvar_spec F D E #[] e check j t post).le_wp s ⟨hs, ⟨hx, he ▸ hn⟩, hp⟩
    rwa [MonadicWP.wp_pure_eq] at h
  case vc3 | vc5 =>
    have h := ((hv #[] e check).memo post).le_wp s ⟨hs, hx, hp⟩
    rwa [MonadicWP.wp_bind_eq] at h

theorem ExprId.InferInput.closed {G : FCtx} {check : Bool} {u : Info}
    (h : Caches.Realized a D E (i.InferInput G check)) (hu : a.info i = some u)
    (hl : u.loose = 0) : Caches.Realized a D E (i.InferInput #[] check) := by
  have ⟨_, _, _, _, hρ, hΓ, hf, _, hv⟩ := h
  refine ⟨_, _, _, _, hρ, hΓ, hf, fun _ _ => .nil, ?_⟩
  intro hc
  have ⟨_, _, hd, ht⟩ := hv hc
  exact ⟨_, _, hd.of_inputs hu (.closed hl), ht⟩

theorem ExprId.Infers.of_closed {G : FCtx} {check : Bool} {u : Info}
    (h : Caches.Stable a D E (i.Infers #[] t check)) (hu : a.info i = some u) (hl : u.loose = 0) :
    Caches.Stable a D E (i.Infers G t check) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho
  exact h pre he hb hd hE hρ hΓ (ho.of_inputs (he.info hu) (.closed hl))

open visit in
include hv in
theorem inferOpen_spec {infer : ExprId → Bool → CheckM ExprId}
    (hi : ∀ i check, InferSpec F D E #[] i check (infer i check))
    (G : FCtx) (e : ExprId) (check : Bool) :
    InferSpec F D E G e check (do
      if G.isEmpty then return ← infer e check
      let d ← info e
      if d.loose == 0 then return ← infer e check
      if let .bvar i ← node e then return ← infer (← G.bound i) false
      if let .entry xs t checked := (← memo e).type then
        if (!check || checked) && FCtx.matchesMask xs G 0 d.looseMask then return t
      let t ← visit G e check
      modifyMemo e t fun m => { m with type := .entry G t check }) := by
  intro post
  constructor
  intro s ⟨hs, hx, hp⟩
  have hb := bvar_spec hi G e check
  unfold InferSpec CheckM.Spec at hi
  vcgen -errorOnMissingSpec [hi, -liftOption_spec]
  all_goals try assumption
  case vc2 hg =>
    cases Array.isEmpty_iff.mp hg
    exact hx
  case vc3 hg t s' hs' he hi hs ht =>
    cases Array.isEmpty_iff.mp hg
    exact hp _ _ hs' he ⟨hi, hs, ht⟩
  case vc5 hu hl => exact ExprId.InferInput.closed hx hu (eq_of_beq hl)
  case vc6 hu hl t s' hs' he hi hs ht =>
    arena_mono s' at hu
    exact hp _ _ hs' he ⟨hi, ⟨_, hu, by simp [eq_of_beq hl]⟩,
      ExprId.Infers.of_closed ht hu (eq_of_beq hl)⟩
  case vc7 hn j he =>
    have h := (hb j post).le_wp s ⟨hs, ⟨hx, he ▸ hn⟩, hp⟩
    rwa [MonadicWP.wp_bind_eq] at h
  case vc8 hu _ _ _ _ _ _ hm _ _ _ he hc =>
    have ht := (hs.memo _ _ hm).type
    rw [he] at ht
    have ⟨hc', heq⟩ := Bool.and_eq_true _ _ |>.mp hc
    exact hp _ s hs (.refl _) (ht.infers s.arenaWF hu (.of_matchesMask heq) hc')
  case vc9 | vc10 =>
    have h := ((hv G e check).memo post).le_wp s ⟨hs, hx, hp⟩
    rwa [MonadicWP.wp_bind_eq] at h

end Metalean.Checker.Fast
