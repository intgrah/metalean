/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Substitution.Instantiate
public import Metalean.Checker.Fast.Translation.Reads

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Std.WP

set_option experimental.vcgen true

variable (F : @& FEnv) (lps : @& List Lean.Name) (ls : @& Array LevelId)

def translateLevel : (l : @& ELevel) → CheckM LevelId
  | .zero => level .zero
  | .param p => do
    let i ← lps.idxOf? p
    if ls.isEmpty then level (.param i) else ls[i]?
  | .succ l => do level (.succ (← translateLevel l))
  | .max l₁ l₂ => do level (.max (← translateLevel l₁) (← translateLevel l₂))
  | .imax l₁ l₂ => do level (.imax (← translateLevel l₁) (← translateLevel l₂))

def hasLevelParam : ELevel → Bool
  | .zero => false
  | .param _ => true
  | .succ l => hasLevelParam l
  | .max u v | .imax u v => hasLevelParam u || hasLevelParam v

def LevelId.Translates (a : LocalArena) (lps : List Lean.Name) (ls : Array LevelId)
    (e : ELevel) (i : LevelId) : Prop :=
  ∀ {b : LocalArena} {lps' : List Lean.Name} {ls' : Array LevelId},
    b.Extends a → (hasLevelParam e → lps = lps' ∧ ls = ls') →
    ∃ l, readLevelExpr lps' e = some l ∧
      ∀ {ℓ : Nat} (σ : Param lps'.length → RawLevel ℓ), Arguments b ls' σ → Denotes b.level? i l{σ}

theorem LevelId.Translates.mono {a₁ a₂ : LocalArena} {lps : List Lean.Name}
    {ls : Array LevelId} {e : ELevel} {i : LevelId} (h : Translates a₁ lps ls e i)
    (he : a₂.Extends a₁) : Translates a₂ lps ls e i :=
  fun hb => h (hb.trans he)

@[spec] theorem translateLevel_spec (lps : List Lean.Name) (ls : Array LevelId) (e : ELevel)
    (post : LevelId → Caches → Prop) :
    ⦃ fun s => ∀ i t, Caches.Extends t s → LevelId.Translates t.arena lps ls e i → post i t ⦄
    translateLevel lps ls e
    ⦃ post; fun _ _ => True ⦄ := by
  induction e generalizing post with
  | zero =>
    rw [translateLevel]
    vcgen
    rename_i hp i t c he hc hn
    apply hp i t he
    intro b _ _ hb _
    exact ⟨.zero, rfl, fun _ _ => .zero (hb.levels _ _ hc) hn⟩
  | param name =>
    rw [translateLevel]
    vcgen
    case vc1 hp hi hem j t c he hc hn =>
      rw [List.idxOf?_eq_map_finIdxOf?_val] at hi
      obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hi
      apply hp j t he
      intro b _ _ hb hl
      obtain ⟨rfl, rfl⟩ := hl rfl
      refine ⟨.param p, by simp [readLevelExpr, hp'], ?_⟩
      intro _ _ hs
      rw [Array.isEmpty_iff.mp hem] at hs
      exact hs.empty (.param p (hb.levels _ _ hc) hn)
    case vc2 hp hi hem j hj =>
      rw [List.idxOf?_eq_map_finIdxOf?_val] at hi
      obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hi
      apply hp j _ (.refl _)
      intro b _ _ hb hl
      obtain ⟨rfl, rfl⟩ := hl rfl
      refine ⟨.param p, by simp [readLevelExpr, hp'], ?_⟩
      intro _ σ hs
      cases hs with
      | nil => contradiction
      | inst hs =>
        have ⟨i, h, hd⟩ := hs p
        cases Option.some.inj (h.symm.trans hj)
        exact hd
  | succ e ih =>
    rw [translateLevel]
    vcgen [ih]
    rename_i hp _ _ _ h j t _ _ hc hn
    apply hp j t (by arena_mono)
    intro b lps' ls' _ hl
    arena_mono b at h hc
    have ⟨l, hr, hd⟩ := h (.refl _) hl
    exact ⟨.succ l, by simp [readLevelExpr, hr], fun σ hs => .succ hc hn (hd σ hs)⟩
  | max e₁ e₂ ih₁ ih₂ | imax e₁ e₂ ih₁ ih₂ =>
    rw [translateLevel]
    vcgen [ih₁, ih₂]
    rename_i hp _ _ _ h₁ _ _ _ h₂ j t _ _ hc hn
    apply hp j t (by arena_mono)
    intro b lps' ls' _ hl
    arena_mono b at h₁ h₂ hc
    have ⟨l₁, hr₁, hd₁⟩ := h₁ (.refl _) (fun he => hl (by simp [hasLevelParam, he]))
    have ⟨l₂, hr₂, hd₂⟩ := h₂ (.refl _) (fun he => hl (by simp [hasLevelParam, he]))
    refine ⟨_, by simp [readLevelExpr, hr₁, hr₂]; rfl, ?_⟩
    intro _ σ hs
    constructor
    · exact hc
    · exact hn
    · exact hd₁ σ hs
    exact hd₂ σ hs

def translateLevels (acc : Array LevelId) : (us : @& List ELevel) → CheckM (Array LevelId)
  | [] => pure acc
  | u :: us => do translateLevels (acc.push (← translateLevel lps ls u)) us

@[spec] theorem translateLevels_spec (lps : List Lean.Name) (ls acc : Array LevelId)
    (us : List ELevel) (post : Array LevelId → Caches → Prop) :
    ⦃ fun s => ∀ is t, Caches.Extends t s →
      List.Forall₂ (LevelId.Translates t.arena lps ls) us is →
      post (acc ++ is.toArray) t ⦄
    translateLevels lps ls acc us
    ⦃ post; fun _ _ => True ⦄ := by
  induction us generalizing acc post with
  | nil =>
    rw [translateLevels]
    vcgen
    rename_i hp
    simpa using hp _ _ (.refl _) .nil
  | cons u us ih =>
    rw [translateLevels]
    vcgen [ih]
    rename_i hp i _ _ h is s₂ he₂ hs
    rw [Array.push_eq_append, Array.append_assoc, ← List.toArray_cons]
    apply hp (i :: is) s₂ (by arena_mono)
    exact .cons (h.mono he₂.arena) hs

def translateConst (name : Lean.Name) (us : @& List ELevel) : CheckM ExprId := do
  let pos ← F.names[name]?
  let c ← F.get? pos
  guard (c.name == name && us.length == c.nlevels)
  intern (.const pos (← translateLevels lps ls #[] us))

@[spec] theorem translateConst_spec (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (name : Lean.Name) (us : List ELevel) (post : ExprId → Caches → Prop) :
    ⦃ fun s => ∀ p, F.lookup name = some p → ∀ c, F.get? p = some c → us.length = c.nlevels →
      ∀ is t, Caches.Extends t s →
        List.Forall₂ (LevelId.Translates t.arena lps ls) us is →
        ∀ i, t.arena.node? i = some (.const p is.toArray) → post i t ⦄
    translateConst F lps ls name us
    ⦃ post; fun _ _ => True ⦄ := by
  unfold translateConst
  vcgen
  rename_i hp h₁ h₂ h₃ is _ _ hs i s₂ _ hn
  rw [Array.empty_append] at hn
  have ⟨hname, hnlevels⟩ := (Bool.and_eq_true _ _).mp h₃
  have h := FEnv.lookup_eq_some_iff.mpr ⟨h₁, c, h₂, eq_of_beq hname⟩
  arena_mono s₂ at hs
  exact hp pos h c h₂ (eq_of_beq hnlevels) is s₂ (by arena_mono) hs i hn

variable {ζ : Sigs} {D : Interpretation ζ}

theorem LevelId.Translates.const {a₁ a₂ : LocalArena} {lps lps' : List Lean.Name}
    {ls ls' : Array LevelId} {es : List ELevel} {is : List LevelId} {p : Nat} {i : ExprId}
    {t : Expr ζ es.length 0} (h : List.Forall₂ (Translates a₁ lps' ls') es is)
    (ha : a₂.Extends a₁) (hl : es.any hasLevelParam → lps' = lps ∧ ls' = ls)
    (hn : a₂.node? i = some (.const p is.toArray)) (hc : D.code p es.length = some t) :
    ∃ us : Fin es.length → RawLevel lps.length,
      (∀ j, readLevelExpr lps es[j] = some (us j)) ∧
      ∀ {ℓ n k : Nat} (σ : Param lps.length → RawLevel ℓ) (ρ : Nat → Option Nat),
        Arguments a₂ ls σ →
          ExprId.Denotes a₂ D ρ k i
            (t{(fun j => (⟦(us j){σ}⟧ : Level ℓ))}.wkClosed : Expr ζ ℓ n) := by
  have ⟨hs, ht⟩ := List.forall₂_iff_get.mp h
  have hu (j : Fin es.length) := ht j.val j.isLt (hs ▸ j.isLt) ha
    (fun he => hl (List.any_eq_true.mpr ⟨_, List.get_mem _ _, he⟩))
  choose us hr hd using hu
  refine ⟨us, hr, ?_⟩
  intro ℓ n k σ ρ hσ
  apply ExprId.Denotes.const_of_size (us := fun j => (us j){σ}) hn hc (by simp [hs])
  intro j
  simpa using hd j σ hσ

end Metalean.Checker.Fast
