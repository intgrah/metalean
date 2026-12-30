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

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i r t : ExprId}

theorem ExprId.Opens.of_bvar {G : FCtx} {e : Expr ζ ℓ n} {j : Nat}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.bvar j))
    (hr : G.bound j = some r) : Denotes a D ρ 0 r e ∧ ∃ t, E[Γ] ⊢ e : t := by
  obtain ⟨u, m, τ, _, hu, hg, hd, rfl⟩ := h
  have ⟨hl, hm⟩ := ha.bvarInfo hn hu
  cases hd with
  | bvar x hx hn' hj =>
    cases Option.some.inj (hn.symm.trans hn')
    cases x using Fin.addCases with
    | left x => simp at hx; omega
    | right x =>
      have ⟨_, _, hr', hd, ht⟩ := hg j (by omega) hm x (by simp at hx; omega)
      cases Option.some.inj (hr.symm.trans hr')
      rw [Expr.subst, Fin.append_right]
      exact ⟨hd, _, ht⟩
  | _ => grind

theorem ExprId.Infers.fvar {G : FCtx} {j : Nat} {check : Bool}
    (hn : a.node? i = some (.fvar j t)) : Caches.Stable a D E (Infers G i t check) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho _
  have hn := he.node hn
  obtain ⟨_, _, _, _, _, _, hv, rfl⟩ := ho
  cases hv with
  | fvar x hn' hx hk =>
    cases Option.some.inj (hn.symm.trans hn')
    cases x using Fin.addCases with
    | left x =>
      have ⟨y, _, _, hy, hv, ht⟩ := hρ.lookup _ _ hx
      cases Option.some.inj (hn.symm.trans hv)
      cases show y = x from Fin.ext hy
      rw [Expr.subst, Fin.append_left]
      exact ⟨_, ht, hΓ.var _⟩
    | right x => simp at hk; omega
  | _ => grind

theorem visit.fvar_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FCtx) (i : ExprId) (check : Bool) (j : Nat) (t : ExprId) :
    Branch F D E G i check (.fvar j t) (pure t) := by
  intro post
  constructor
  intro s ⟨hv, ⟨_, hn⟩, hp⟩
  have ⟨_, hu⟩ := LocalArena.info_of_node hn
  have hl := (s.arenaWF.fvarInfo hn hu).1
  vcgen
  exact hp _ s hv (.refl _) ⟨.fvar hn, ⟨_, hu, by simp [hl]⟩, ExprId.Infers.fvar hn⟩

theorem ExprId.Infers.bvar {G : FCtx} {check : Bool} {j : Nat}
    (hn : a.node? i = some (.bvar j)) (hr : G.bound j = some r)
    (h : Caches.Stable a D E (r.Infers #[] t false)) :
    Caches.Stable a D E (i.Infers G t check) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho _
  have ⟨hv, ht⟩ := ho.of_bvar hb (he.node hn) hr
  exact h pre he hb hd hE hρ hΓ (hv.opens hb #[]) (fun _ => ht)

theorem visit.bvar_spec {infer : ExprId → Bool → CheckM ExprId}
    (hi : ∀ i c, InferSpec F D E #[] i c (infer i c))
    (G : FCtx) (i : ExprId) (check : Bool) (j : Nat) :
    Branch F D E G i check (.bvar j) (do infer (← G.bound j) false) := by
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  have ⟨_, hu⟩ := LocalArena.info_of_node hn
  have ⟨hl, hm⟩ := s.arenaWF.bvarInfo hn hu
  unfold InferSpec CheckM.Spec at hi
  vcgen [hi]
  case vc1 => exact hv
  case vc2 x hy =>
    have ⟨_, _, _, _, hρ, hΓ, _, hg, _⟩ := h
    have ⟨_, _, hd, ht⟩ := hg _ hu _ (by omega) hm _ hy
    exact (show Caches.Realized _ D E x.Typable from ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩).inferInput
      s.arenaWF false
  case vc3 hy _ s' hv he _ _ ht =>
    arena_mono s' at hn hu
    exact hp _ _ hv he ⟨.bvar hn, ⟨_, hu, hl ▸ FCtx.lt_of_bound hy⟩, .bvar hn hy ht⟩

end Metalean.Checker.Fast
