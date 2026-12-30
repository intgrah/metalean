/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.Validity

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP
open Lean.Order

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F : FEnv}

def CheckM.Spec {α : Type} (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (P : LocalArena → Prop) (Q : α → LocalArena → Prop) (x : CheckM α) : Prop :=
  ∀ post, ⦃ fun s => s.Valid F D E ∧ P s.arena ∧
      ∀ r s', s'.Valid F D E → s'.arena.Extends s.arena → Q r s'.arena → post r s' ⦄
    x
    ⦃ post; fun _ _ => True ⦄

theorem CheckM.admissible_triple {α : Type} (P : Caches → Prop) (post : α → Caches → Prop) :
    Lean.Order.admissible fun x : CheckM α => ⦃ P ⦄ x ⦃ post; fun _ _ => True ⦄ := by
  simp_rw [CheckM.spec_iff]
  refine admissible_pi_apply (β := fun _ : Caches =>
      FlatOrder (EStateM.Result.error (α := α) () Caches.empty))
    (fun s y => P s → ∀ r s', y = EStateM.Result.ok r s' → post r s') ?_
  intro s
  apply admissible_flatOrder
  intro _ r s' h
  cases h

theorem CheckM.Spec.admissible {α : Type} {P : LocalArena → Prop} {Q : α → LocalArena → Prop} :
    Lean.Order.admissible (Spec F D E P Q) := by
  unfold Spec
  apply admissible_pi
  intro post
  exact admissible_triple _ _

theorem CheckM.Spec.withMemo {α : Type} {P : LocalArena → Prop} {Q : α → LocalArena → Prop}
    {x : CheckM α}
    (hx : ∀ post s, s.Valid F D E → P s.arena →
      (∀ r s', s'.Valid F D E → s'.arena.Extends s.arena → Q r s'.arena → post r s') →
      (∀ {i : ExprId} {r : α} {s' : Caches} {f : Memo → Memo}
        {h : ∀ m, m.Parent i.idx → (f m).Parent i.idx},
        s'.Valid F D E → s'.arena.Extends s.arena → Q r s'.arena →
        (∀ m, Memo.Valid s'.arena D E i m → Memo.Valid s'.arena D E i (f m) ∧ (f m).repr = m.repr) →
        wp (modifyMemo i r f h) post (fun _ _ => True) s') →
      wp x post (fun _ _ => True) s) :
    Spec F D E P Q x := by
  intro post
  constructor
  intro s ⟨hv, hp, hq⟩
  refine hx post s hv hp hq ?_
  intro i r s' f h hv he hr hm
  apply (Caches.Valid.modifyMemo_spec E D F i r f h post).le_wp s'
  refine ⟨hv, hm, ?_⟩
  intro s'' hv ha
  exact hq _ _ hv (by rwa [ha]) (by rwa [ha])

def Caches.Realized (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (P : Claim) : Prop :=
  ∃ ℓ n, ∃ Γ : Ctx ζ ℓ 0 n, ∃ ρ, Locals a D Γ ρ ∧ E[Γ] ⊢ ok ∧ P a D E Γ ρ

end Metalean.Checker.Fast
