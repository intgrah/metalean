/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Let
public import Metalean.Checker.Fast.Typing.Lambda

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F : FEnv}
  {whnf : ExprId → CheckM ExprId}
  {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {inferOpen : FCtx → ExprId → Bool → CheckM ExprId}
  {inferSortedLevel : ExprId → Bool → CheckM LevelId}
  {isDefEq : ExprId → ExprId → Mode → CheckM Bool}
  (hE : E ⊢ ok) (hw : Normalizes F D E whnf) (hc : CheckSpec F D E checkAgainst)
  (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c))
  (hs : SortSpec F D E inferSortedLevel)
  (heq : ∀ i j m, Compares F D E i j m (isDefEq i j m))

include hE heq in
theorem checkAgainst.cached_spec (G : FCtx) (e t : ExprId) (k : CheckM Unit)
    (hk : CheckM.Spec F D E (fun a => Caches.Realized a D E (e.CheckInput G t))
      (fun _ a => ExprId.Linked a D e ∧ ExprId.Scoped a G.size e ∧
        Caches.Stable a D E (e.Checks G t)) k) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E (e.CheckInput G t))
      (fun _ a => ExprId.Linked a D e ∧ ExprId.Scoped a G.size e ∧
        Caches.Stable a D E (e.Checks G t)) (do
      if G.isEmpty then
        if let .entry xs u true := (← memo e).type then
          if xs.isEmpty then
            if u != t then guard (← isDefEq u t .types)
            return
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  have hm (m : Memo) (xs : FCtx) (r : ExprId) (hg : G.isEmpty)
      (hm : s.localMemo[e.idx]? = some m) (hr : m.type = .entry xs r true) (hx : xs.isEmpty) :
      ExprId.Linked s.arena D e ∧ ExprId.Scoped s.arena G.size e ∧
        Caches.Stable s.arena D E (e.Infers G r true) := by
    cases Array.isEmpty_iff.mp hg
    cases Array.isEmpty_iff.mp hx
    have ⟨_, _, _, _, _, _, ⟨hf, _⟩, _⟩ := h
    have ⟨_, hu⟩ := hf.info
    have hi := (hv.memo _ _ hm).type
    rw [hr] at hi
    exact hi.infers s.arenaWF hu (fun _ _ _ => rfl) rfl
  unfold Compares CheckM.Spec at heq
  have hx := (hk post).le_wp s ⟨hv, h, hp⟩
  vcgen -errorOnMissingSpec [heq]
  all_goals try assumption
  case vc2 hg _ hm' _ _ hr hx _ =>
    have ⟨hi, hs, ht⟩ := hm _ _ _ hg hm' hr hx
    exact h.comparable_of_inferred (.refl _) s.arenaWF hE hi hs ht
  case vc3 hg _ hm' _ _ hr hx _ _ s' hv he heq hb =>
    have ⟨hi, hs, ht⟩ := hm _ _ _ hg hm' hr hx
    arena_mono s' at hi hs ht
    exact hp _ _ hv he ⟨hi, hs, .of_infers ht (heq hb)⟩
  case vc4 hg _ hm' _ _ hr hx hb =>
    have ⟨hi, hs, ht⟩ := hm _ _ _ hg hm' hr hx
    exact hp _ s hv (.refl _) ⟨hi, hs, .of_infers ht (.inl (by simpa using hb))⟩

open checkAgainst in
include hE hw hc hi hs heq in
theorem checkAgainst_spec :
    CheckSpec F D E
      (Fast.checkAgainst.step whnf inferOpen inferSortedLevel checkAgainst isDefEq) := by
  intro G e t
  unfold Fast.checkAgainst.step
  apply cached_spec hE heq
  apply CheckM.Spec.withMemo
  intro post s hv h hp store
  unfold InferSpec CheckM.Spec at hi
  unfold Compares CheckM.Spec at heq
  vcgen -errorOnMissingSpec [hi, heq, -info_spec]
  all_goals try assumption
  case vc3 =>
    have ⟨_, _, _, _, hρ, hΓ, hf, _⟩ := h
    exact ⟨_, _, _, _, hρ, hΓ, hf⟩
  case vc5 s' _ he hi hs ht _ =>
    exact h.comparable_of_inferred he s'.arenaWF hE hi hs ht
  case vc6 hi hs ht _ _ s' hv _ heq hb =>
    arena_mono s' at hi hs ht
    exact hp _ _ hv (by arena_mono) ⟨hi, hs, .of_infers ht (heq hb)⟩
  case vc7 hv he hi hs ht hb =>
    exact hp _ _ hv he ⟨hi, hs, .of_infers ht (.inl (by simpa using hb))⟩
  case' vc1 hn hkind => apply (info_spec e _).le_wp s
  intro d hu
  rw [MonadicWP.wp_bind_eq]
  apply (memo_spec e _).le_wp s
  intro m hm
  split
  next hc =>
    rw [MonadicWP.wp_pure_eq]
    exact hp _ s hv (.refl _) ((hv.memo _ _ hm).type.checks s.arenaWF hu
      (fun _ => .of_matchesMask) hc)
  let G' : FCtx := if d.loose == 0 then #[] else G
  have ⟨hg, h⟩ : G'.Agrees G d ∧ Caches.Realized s.arena D E (e.CheckInput G' t) := by
    unfold G'
    split
    next hl =>
      have ⟨_, _, _, _, hρ, hΓ, ⟨hf, _⟩, ht⟩ := h
      exact ⟨.closed (eq_of_beq hl), _, _, _, _, hρ, hΓ, ⟨hf, fun _ _ => .nil, nofun⟩, ht⟩
    exact ⟨fun _ _ _ => rfl, h⟩
  let k := modifyMemo e () fun m => { m with type := .against G' t }
  have branch {f : CheckM Unit} (hb : Branch F D E G' e t n f) :
      wp (do f; k) post (fun _ _ => True) s := by
    rw [MonadicWP.wp_bind_eq]
    refine (hb _).le_wp s ⟨hv, ⟨h, hn⟩, ?_⟩
    intro _ s' hv he ⟨hi, hs, hc⟩
    arena_mono s' at hu
    exact store hv he ⟨hi, hs.of_inputs s'.arenaWF hi hu hg, .of_inputs hc hu hg⟩ fun _ hm =>
      ⟨⟨.against hi hs hc, hm.core, hm.normal, hm.delta, hm.prop, hm.unit⟩, rfl⟩
  cases n
  case letE y v z => exact branch (letE_spec hE hs hc G' e t y v z)
  case lam y v => exact branch (lam_spec hE hw hc hs heq G' e t y v)
  all_goals cases hkind

end Metalean.Checker.Fast
