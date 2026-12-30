/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Algorithm
public import Metalean.Checker.Fast.Typing.Context

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

variable (F : @& FEnv) (ℓ : Nat)

section

variable (whnf : ExprId → CheckM ExprId)
  (isDefEq : ExprId → ExprId → Mode → CheckM Bool)

@[inline] def stepCore (inferOnly : ExprId → CheckM ExprId) (e : ExprId) (n : ExprNode) :
    CheckM (Option ExprId) := do
  let (f, xs, m) ← n.spine e
  match m with
    | .letE .. => pure (some (← betaSpine f xs))
    | .lam .. =>
      if xs.isEmpty then pure none else do pure (some (← betaSpine f xs))
    | .proj p i a => do
      if let some r ← reduceProj F p i a xs then return some r
      else reduceProj F p i (← normalizeMajor F whnf a false) xs
    | .const p ls => do
      let c ← F.get? p
      match c.entry with
      | .recr i =>
        reduceRec F whnf (inferOnly ·) (fun x y => isDefEq x y .types) (← F.recursors[i]?) ls xs
      | .quot .lift => quotIota F whnf xs 5
      | .quot .ind => quotIota F whnf xs 4
      | _ => pure none
    | _ => pure none

end

section

open Lean.Order

variable {γ : Type} [Lean.Order.PartialOrder γ] (whnf : γ → ExprId → CheckM ExprId)
  (equal : γ → ExprId → ExprId → Mode → CheckM Bool)

@[partial_fixpoint_monotone] theorem monotone_stepCore (infer : γ → ExprId → CheckM ExprId)
    (e : ExprId) (n : ExprNode) (hw : monotone whnf) (he : monotone equal) (hi : monotone infer) :
    monotone fun x => stepCore F (whnf x) (equal x) (infer x) e n := by
  unfold stepCore normalizeMajor
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

end

mutual

def number (e : ExprId) : CheckM (Option Nat) :=
  natValue F whnf number e
partial_fixpoint

def whnf (e : ExprId) : CheckM ExprId := do
  if let some w := (← memo e).normal.get? then return w
  if (← node e).isWhnf then return e
  let r ← whnfCore e
  let w ← if (← isDelta F r).isSome then do
    whnf (← unfoldDefinition F whnf number r)
  else pure r
  modifyMemo e w fun m => { m with normal := .some w }
partial_fixpoint

def whnfCore (e : ExprId) : CheckM ExprId := do
  if let some w := (← memo e).core.get? then return w
  let n ← node e
  if n.isWhnf then return e
  let step ← stepCore F whnf (@isDefEq) inferOnly e n
  let w ← match step with
    | some r => whnfCore r
    | none => pure e
  modifyMemo e w fun m => { m with core := .some w }
partial_fixpoint

def infer (e : ExprId) (check : Bool := true) : CheckM ExprId := do
  if let .entry G t checked := (← memo e).type then
    if G.isEmpty && (!check || checked) then return t
  if let .fvar _ t ← node e then return t
  let t ← visit F whnf inferOpen (@inferSortedLevel) checkAgainst #[] e check
  modifyMemo e t fun m => { m with type := .entry #[] t check }
partial_fixpoint

def inferOnly (e : ExprId) : CheckM ExprId :=
  infer e false
partial_fixpoint

def inferSortedLevel (e : ExprId) (check : Bool := true) : CheckM LevelId := do
  let l ← sortLevel (← whnf (← infer e check))
  let b := (← readLevel l).alwaysZero
  modifyMemo e l fun m => { m with prop := some b }
partial_fixpoint

def inferOpen (G : FCtx) (e : ExprId) (check : Bool) : CheckM ExprId := do
  if G.isEmpty then return ← infer e check
  let d ← info e
  if d.loose == 0 then return ← infer e check
  if let .bvar i ← node e then return ← infer (← G.bound i) false
  if let .entry xs t checked := (← memo e).type then
    if (!check || checked) && FCtx.matchesMask xs G 0 d.looseMask then return t
  let t ← visit F whnf inferOpen (@inferSortedLevel) checkAgainst G e check
  modifyMemo e t fun m => { m with type := .entry G t check }
partial_fixpoint

def checkAgainst (G : FCtx) (e t : ExprId) : CheckM Unit :=
  checkAgainst.step whnf inferOpen (@inferSortedLevel) checkAgainst (@isDefEq) G e t
partial_fixpoint

def isProp (t : ExprId) : CheckM Bool := do
  if let some b := (← memo t).prop then return b
  if (← node t) matches .sort _ then return false
  return (← readLevel (← inferSortedLevel t false)).alwaysZero
partial_fixpoint

def isUnitLike (t : ExprId) : CheckM Bool := do
  let w ← whnf t
  if let some b := (← memo w).unit then return b
  let b ← unitLikeCore F isProp isUnitLike w
  modifyMemo w b fun m => { m with unit := some b }
partial_fixpoint

def isDefEq (a b : ExprId) (mode : Mode := .terms) : CheckM Bool := do
  if a == b then return true
  if (← representative a) == (← representative b) then return true
  let key := if a.idx < b.idx then (a, b) else (b, a)
  if (← get).failed.contains key then return false
  let r ← isDefEqCore a b mode true
  if r then merge a b
  else modify fun s => { s with failed := s.failed.insert key }
  return r
partial_fixpoint

def isDefEqCore (a b : ExprId) (mode : Mode) (initial : Bool) : CheckM Bool :=
  isDefEqCore.step F ℓ number whnf whnfCore inferOnly (@isDefEq) isDefEqCore isProp isUnitLike
    a b mode initial
partial_fixpoint

end

open Std.WP

variable {ζ : Sigs}

structure Inference (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (P : Caches → Prop) : Prop where
  valid : ∀ {s}, P s → s.ValidTranslations F
  extend : ∀ {s s'}, P s → Translation.Extends F s' s → P s'
  sorted : ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat},
    E[Γ] ⊢ ok → ∀ (i : ExprId) (post : LevelId → Caches → Prop),
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧ ExprId.AllFVars s.arena (fun x => (ρ x.idx).isSome) i ∧
      ∀ l s', P s' → s'.arena.Extends s.arena → ExprId.Linked s'.arena D i →
        (∀ {e : Expr ζ ℓ n}, ExprId.Denotes s'.arena D ρ 0 i e →
          ∃ u : RawLevel ℓ, LevelId.Denotes s'.arena.level? l u ∧ E[Γ] ⊢ e : .sort ⟦u⟧) →
        post l s' ⦄
    inferSortedLevel F ℓ i
    ⦃ post; fun _ _ => True ⦄
  against : ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat},
    E[Γ] ⊢ ok → ∀ (i t : ExprId) (post : Unit → Caches → Prop),
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧ ExprId.AllFVars s.arena (fun x => (ρ x.idx).isSome) i ∧
      (∃ u, ExprId.Denotes s.arena D ρ 0 t u ∧ E[Γ] ⊢ u typ) ∧
      ∀ s', P s' → s'.arena.Extends s.arena → ExprId.Linked s'.arena D i →
        (∀ {e u : Expr ζ ℓ n}, ExprId.Denotes s'.arena D ρ 0 t u →
          ExprId.Denotes s'.arena D ρ 0 i e → E[Γ] ⊢ e : u) →
        post () s' ⦄
    checkAgainst F ℓ #[] i t
    ⦃ post; fun _ _ => True ⦄

theorem Inference.mono {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {P : Caches → Prop}
    {s₁ s₂ : Caches} (h : Inference F D E P) (hv : P s₁) (he : s₂.Extends s₁) : P s₂ :=
  h.extend hv (.of_caches he (h.valid hv))

structure Conversion (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (P : Caches → Prop) : Prop where
  whnf : ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat},
    E[Γ] ⊢ ok → ∀ (i : ExprId) (post : ExprId → Caches → Prop),
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧
      ∃ e, ExprId.Denotes s.arena D ρ 0 i e ∧ E[Γ] ⊢ e typ ∧
        ∀ r s', P s' → s'.arena.Extends s.arena → ∀ u, ExprId.Denotes s'.arena D ρ 0 r u →
          E[Γ] ⊢ e ≡ u typ → post r s' ⦄
    whnf F ℓ i
    ⦃ post; fun _ _ => True ⦄
  types : ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat},
    E[Γ] ⊢ ok → ∀ (i j : ExprId) (post : Bool → Caches → Prop),
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧
      ∃ e₁ e₂, ExprId.Denotes s.arena D ρ 0 i e₁ ∧ ExprId.Denotes s.arena D ρ 0 j e₂ ∧
        E[Γ] ⊢ e₁ typ ∧ E[Γ] ⊢ e₂ typ ∧
        ∀ b s', P s' → s'.arena.Extends s.arena → (b = true → E[Γ] ⊢ e₁ ≡ e₂ typ) → post b s' ⦄
    isDefEq F ℓ i j .types
    ⦃ post; fun _ _ => True ⦄
  terms : ∀ {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ρ : Nat → Option Nat},
    E[Γ] ⊢ ok → ∀ (i j : ExprId) (post : Bool → Caches → Prop),
    ⦃ fun s => P s ∧ Locals s.arena D Γ ρ ∧
      ∃ e₁ e₂ t, ExprId.Denotes s.arena D ρ 0 i e₁ ∧ ExprId.Denotes s.arena D ρ 0 j e₂ ∧
        E[Γ] ⊢ e₁ : t ∧ E[Γ] ⊢ e₂ : t ∧
        ∀ b s', P s' → s'.arena.Extends s.arena → (b = true → E[Γ] ⊢ e₁ ≡ e₂ : t) → post b s' ⦄
    isDefEq F ℓ i j
    ⦃ post; fun _ _ => True ⦄

open Export (ExprRef)

theorem Inference.closed {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}
    {P : Caches → Prop} {lps : List Lean.Name} {m n : Nat}
    (h : Inference F D E P) (ρ : Nat → Option Nat) (τ : Metalean.Subst ζ lps.length m n)
    (G : FCtx) (v : ExprRef) (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Denotes s.arena D ρ τ ∧
      ∀ i s', P s' → s'.arena.Extends s.arena →
        ExprId.AllFVars s'.arena (fun x => (ρ x.idx).isSome) i →
        (∀ {a : LocalArena}, a.Extends s'.arena → a.WF → ExprId.Linked a D i →
          ∃ e, F.Reads D lps v e ∧ ExprId.Denotes a D ρ 0 i (e.subst τ)) →
        post i s' ⦄
    translateClosed F lps #[] G v
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, hp⟩
  refine (translateClosed_spec F lps #[] G v _).le_wp s ⟨h.valid hs, ?_⟩
  intro i t he m p ht u hu hz
  have hg := hg.mono he.caches.arena
  refine hp i t (h.extend hs he) he.caches.arena (ht.allFVars (.refl _) t.arenaWF (.of_args hg)) ?_
  intro a _ hw hl
  arena_mono a at ht hg hu
  exact ht.read hw hg hu hz hl

end Metalean.Checker.Fast
