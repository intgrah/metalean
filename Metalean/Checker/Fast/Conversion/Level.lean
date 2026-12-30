/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.State

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

def checkLevel (a : LocalArena) (ha : a.WF) (ℓ : Nat) (i : LevelId) :
    Option {l : RawLevel ℓ // i.Denotes a.level? l} := do
  let ⟨c, hc⟩ ← (a.level? i).attach
  match h : c.node with
  | .zero => pure ⟨.zero, .zero hc h⟩
  | .param p =>
    if hp : p < ℓ then pure ⟨.param ⟨p, hp⟩, .param ⟨p, hp⟩ hc h⟩ else failure
  | .succ j => do
    let ⟨l, hl⟩ ← checkLevel a ha ℓ j
    pure ⟨.succ l, .succ hc h hl⟩
  | .max j k => do
    let ⟨l₁, h₁⟩ ← checkLevel a ha ℓ j
    let ⟨l₂, h₂⟩ ← checkLevel a ha ℓ k
    pure ⟨.max l₁ l₂, .max hc h h₁ h₂⟩
  | .imax j k => do
    let ⟨l₁, h₁⟩ ← checkLevel a ha ℓ j
    let ⟨l₂, h₂⟩ ← checkLevel a ha ℓ k
    pure ⟨.imax l₁ l₂, .imax hc h h₁ h₂⟩
termination_by i.idx
decreasing_by
  all_goals
    have hb := ha.levelBelow hc
    rw [h] at hb
    simp only [LevelNode.Below] at hb
    omega

def isDefEqLevel (ℓ : Nat) (i j : LevelId) : CheckM Bool := do
  if i == j then return true
  let s ← get
  let l₁ ← checkLevel s.arena s.arenaWF ℓ i
  let l₂ ← checkLevel s.arena s.arenaWF ℓ j
  return decide ((⟦l₁.val⟧ : Level ℓ) = ⟦l₂.val⟧)

@[spec] theorem isDefEqLevel_spec (ℓ : Nat) (i j : LevelId) (post : Bool → Caches → Prop) :
    ⦃ fun s => ∀ b,
      (∀ l₁ l₂ : RawLevel ℓ, i.Denotes s.arena.level? l₁ → j.Denotes s.arena.level? l₂ →
        (b = true ↔ (⟦l₁⟧ : Level ℓ) = ⟦l₂⟧)) → post b s ⦄
    isDefEqLevel ℓ i j
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [isDefEqLevel]
  case vc1 h hij =>
    cases eq_of_beq hij
    apply h
    intro l₁ l₂ h₁ h₂
    simp [h₁.unique h₂]
  case vc2 h _ _ _ =>
    apply h
    intro u₁ u₂ h₁ h₂
    simp [h₁.unique l₁.property, h₂.unique l₂.property]

def isDefEqLevels (ℓ : Nat) (ls₁ ls₂ : Array LevelId) : CheckM Bool := do
  if h : ls₁.size = ls₂.size then
    for hk : k in [:ls₁.size] do
      have hk₂ : k < ls₂.size := h ▸ hk.upper
      unless ← isDefEqLevel ℓ ls₁[k] ls₂[k] do return false
    return true
  else return false

@[spec] theorem isDefEqLevels_spec (ℓ : Nat) (ls₁ ls₂ : Array LevelId)
    (post : Bool → Caches → Prop) :
    ⦃ fun s => ∀ b,
      (b = true → ls₁.size = ls₂.size ∧
        ∀ (k : Nat) (i j : LevelId) (l₁ l₂ : RawLevel ℓ), ls₁[k]? = some i → ls₂[k]? = some j →
          i.Denotes s.arena.level? l₁ → j.Denotes s.arena.level? l₂ →
          (⟦l₁⟧ : Level ℓ) = ⟦l₂⟧) → post b s ⦄
    isDefEqLevels ℓ ls₁ ls₂
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [isDefEqLevels] invariants
  | inv1 => by
    rename_i s₀ _ _
    exact fun pref _ _ s => s = s₀ ∧
      ∀ k ∈ pref, ∀ (i j : LevelId) (l₁ l₂ : RawLevel ℓ), ls₁[k]? = some i → ls₂[k]? = some j →
        i.Denotes s.arena.level? l₁ → j.Denotes s.arena.level? l₂ → (⟦l₁⟧ : Level ℓ) = ⟦l₂⟧
  all_goals grind [Std.Internal.LawfulMemForInId.mem_toList_iff]

end Metalean.Checker.Fast
