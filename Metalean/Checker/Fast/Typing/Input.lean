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
  {a : LocalArena} {ρ : Nat → Option Nat} {G : FCtx} {u : Info} {i r : ExprId}

theorem Caches.Valid.instMany_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FCtx) (i : ExprId) (ls : Array LevelId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ ∀ r s', Valid F D E s' → s'.arena.Extends s.arena →
      Subst.Applies s'.arena (.inst G ls) 0 i r → post r s' ⦄
    instMany G i ls
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  case vc1 h _ =>
    exact h.translations.replacements
  case vc2 h hp _ _ he hi =>
    exact hp _ _ (h.of_subst he) he.caches.arena hi

theorem Caches.Valid.enter_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (ρ : Nat → Option Nat)
    (G : FCtx) (i t : ExprId) (expected : Option ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ (∀ u, s.arena.info i = some u → FCtx.Supplies s.arena D E Γ ρ G u) ∧
      (∀ y, expected = some y → ∃ v, s.arena.info y = some v) ∧
      ∀ u, s.arena.info i = some u →
        ∀ x s', Valid F D E s' → s'.arena.Extends s.arena → ∀ l,
        s'.arena.node? x = some (.fvar l t) → x.FreshFor s'.arena l i →
        (∀ y, expected = some y → x.FreshFor s'.arena l y) →
        FCtx.FreshFor s'.arena x l G u → post x s' ⦄
    enter G i t expected
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  rename_i hv hg ht hp u hu x s' he l hn hf _ hr hs
  have hg := (hg _ hu).fresh hs
  arena_mono s' at hv hf hg
  refine hp _ hu _ _ hv he.arena _ hn hf ?_ hg
  intro y hy
  have ⟨_, hi⟩ := ht y hy
  exact (hr y hy).mono he.arena hi

theorem FCtx.Supplies.allFVars (h : Supplies a D E Γ ρ G u) :
    Subst.AllFVars a (fun x => (ρ x.idx).isSome) 0 (.inst G #[]) u := by
  intro j hj hm x hx
  cases he : G.bound j with
  | none => simp [Subst.bvar, he] at hx
  | some y =>
    have heq : y = x := by simpa [Subst.bvar, he] using hx
    have ⟨_, _, hd, _⟩ := h j hj hm y he
    exact heq ▸ hd.allFVars

theorem ExprId.InferInput.inst {check : Bool} (h : InferInput G i check a D E Γ ρ)
    (ha : a.WF) (hr : Subst.Applies a (.inst G #[]) 0 i r) :
    InferInput #[] r check a D E Γ ρ := by
  have ⟨hf, hg, ht⟩ := h
  have ⟨_, hu⟩ := hf.info
  refine ⟨hr.allFVars (.refl _) ha hu hf (hg _ hu).allFVars, fun _ _ => .nil, ?_⟩
  intro hc
  have ⟨_, _, ho, ht⟩ := ht hc
  exact ⟨_, _, (ho.inst ha hr).opens ha #[], ht⟩

theorem ExprId.Linked.closed (h : Linked a D i) (ha : a.WF) (hl : a.DenotesLevels ℓ)
    (hρ : Locals a D Γ ρ) (hf : AllFVars a (fun x => (ρ x.idx).isSome) i)
    (hs : Scoped a 0 i) : ∃ e : Expr ζ ℓ n, Denotes a D ρ 0 i e := by
  have ⟨_, hu, hk⟩ := hs
  apply h.denotes ha hl hu hk _ hf
  intro j v hv
  have ⟨z, _, _, hz, _⟩ := hρ.lookup _ _ hv
  exact hz ▸ z.isLt

theorem ExprId.Scoped.of_inst (hs : Scoped a 0 r) (ha : a.WF)
    (hr : Subst.Applies a (.inst G #[]) 0 i r) (hi : Linked a D r) :
    Scoped a G.size i := by
  simpa using hr.scoped rfl (.refl _) ha le_rfl (hr.linked (.refl _) hi) hs

theorem Subst.Applies.linked_scoped (hr : Applies a (.inst G #[]) 0 i r) (ha : a.WF)
    (hi : ExprId.Linked a D r) (hs : ExprId.Scoped a 0 r) :
    ExprId.Linked a D i ∧ ExprId.Scoped a G.size i :=
  ⟨hr.linked (.refl _) hi, hs.of_inst ha hr hi⟩

theorem ExprId.Sorted.isType {k : LevelId} (h : Caches.Stable a D E (i.Sorted k true))
    (ha : a.WF) (hE : E ⊢ ok) (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (hl : a.DenotesLevels ℓ) (hi : Linked a D i) (hs : Scoped a 0 i)
    (hf : AllFVars a (fun x => (ρ x.idx).isSome) i) : i.IsType a D E Γ ρ := by
  have ⟨_, hd⟩ := hi.closed ha hl hρ hf hs
  have ⟨_, _, ht⟩ := h.apply ha hE hρ hΓ hd nofun
  exact ⟨_, hd, _, ht⟩

variable {check : Bool}

theorem ExprId.Opens.inferInput {e w : Expr ζ ℓ n}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (ht : E[Γ] ⊢ e : w) :
    InferInput G i check a D E Γ ρ :=
  ⟨h.allFVars, fun _ hu => h.supplies ha hu, fun _ => ⟨_, _, h, ht⟩⟩

end Metalean.Checker.Fast
