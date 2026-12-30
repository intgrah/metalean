/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.State

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

@[inline] def ExprNode.spine (e : ExprId) : ExprNode → CheckM (ExprId × Array ExprId × ExprNode)
  | .app f args => do return (f, args, ← node f)
  | n => pure (e, #[], n)

@[spec] theorem ExprNode.spine_spec (i : ExprId) (n : ExprNode)
    (post : ExprId × Array ExprId × ExprNode → Caches → Prop) :
    ⦃ fun s => s.arena.node? i = some n ∧ ∀ f xs, ExprId.Spine s.arena i f xs →
      ∀ m, s.arena.node? f = some m → post (f, xs, m) s ⦄
    n.spine i
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hn, hp⟩
  cases n <;> simp only [spine, MonadicWP.wp_pure_eq]
  all_goals try exact hp _ _ .nil _ hn
  vcgen
  exact hp _ _ (.app hn) _ (by assumption)

@[inline] def constApp (e : ExprId) : CheckM (Option (Nat × Array LevelId × Array ExprId)) := do
  let (_, args, n) ← (← node e).spine e
  let .const p ls := n | return none
  return some (p, ls, args)

@[spec] theorem constApp_spec (i : ExprId)
    (post : Option (Nat × Array LevelId × Array ExprId) → Caches → Prop) :
    ⦃ fun s => post none s ∧ ∀ f xs, ExprId.Spine s.arena i f xs →
      ∀ p ls, s.arena.node? f = some (.const p ls) → post (some (p, ls, xs)) s ⦄
    constApp i
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨h, hp⟩
  vcgen [constApp]
  all_goals try assumption
  case vc2 hn _ _ he => exact hp _ _ ‹ExprId.Spine ..› _ _ (he ▸ hn)

def lambdas (e : ExprId) : CheckM (Nat × ExprId) := do
  let mut b := e
  let mut n := 0
  repeat
    let .lam _ v ← node b | break
    b := v
    n := n + 1
  return (n, b)

judgement Lambdas (a : LocalArena) (e : ExprId) : Nat → ExprId → Prop where

  ──────────────────── nil
  Lambdas a e 0 e

  Lambdas a e n x
  a.node? x = some (.lam t b)
  ──────────────────── step {n x t b}
  Lambdas a e (n + 1) b

@[spec] theorem lambdas_spec (e : ExprId) (post : (Nat × ExprId) → Caches → Prop) :
    ⦃ fun s => ∀ n b, Lambdas s.arena e n b → post (n, b) s ⦄
    lambdas e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [lambdas] invariants
  | inv1 => WhileInvariant.mk fun _ (b, n) s =>
      Lambdas s.arena e n b ∧ ∀ n b, Lambdas s.arena e n b → post (n, b) s
  | inv2 => .ofMeasure fun x (_ : Caches) => x.1.idx
  case vc1 => exact ⟨.nil, by assumption⟩
  case vc2 h =>
    exact h.2 _ _ h.1
  case vc3 s hm _ _ hn _ _ he =>
    rw [he] at hn
    have hb := s.arenaWF.nodeBelow hn
    exact hb.2
  case vc4 h _ hn _ _ he =>
    rw [he] at hn
    exact ⟨.step h.1 hn, h.2⟩
  case vc5 => assumption

end Metalean.Checker.Fast
