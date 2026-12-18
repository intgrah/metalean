/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Level
public import Metalean.Level.Quot.Basic
public import Metalean.Level.Raw.Normalize
public import Metalean.Control.Fin
public import Metalean.Control.Guard
public import Metalean.Failure

@[expose] public section

namespace Metalean.Checker.Fast

section

variable (ℓ : Nat)

def LevelEqSpec (l₁ l₂ : FLevel) : Prop :=
  ∀ {l₁' l₂' : RawLevel ℓ},
  FLevel.Denotes l₁ l₁' →
  FLevel.Denotes l₂ l₂' →
  (⟦l₁'⟧ : Level ℓ) = ⟦l₂'⟧

end

def checkLevel (ℓ : Nat) (l : FLevel) :
    Except Failure {l' : RawLevel ℓ // FLevel.Denotes l l'} :=
  match h : l.toRaw ℓ with
  | some l' => pure ⟨l', FLevel.toRaw_eq_some_iff.mp h⟩
  | none => throw (.reject .unknownLevelParam)

def checkLevels (ℓ : Nat) (ls : Array FLevel) :
    Except Failure (PLift (∀ i : Fin ls.size, LevelWF ℓ ls[i])) :=
  Fin.sequenceM fun i : Fin ls.size => do
    let r ← checkLevel ℓ ls[i]
    pure ⟨r.val, r.property⟩

def isDefEqLevel (ℓ : Nat) (l₁ l₂ : FLevel) : Except Failure (PLift (LevelEqSpec ℓ l₁ l₂)) := do
  if h : l₁ = l₂ then
    return ⟨fun h₁ h₂ => by subst h; rw [h₁.unique h₂]⟩
  let ⟨l₁', h₁⟩ ← checkLevel ℓ l₁
  let ⟨l₂', h₂⟩ ← checkLevel ℓ l₂
  let ⟨heq⟩ ← guardProofOr ((⟦l₁'⟧ : Level ℓ) = ⟦l₂'⟧) (.reject .notDefEq)
  pure ⟨fun h₁' h₂' => by rw [h₁.unique h₁', h₂.unique h₂'] at heq; exact heq⟩

def isDefEqLevels (ℓ : Nat) (ls₁ ls₂ : Array FLevel) :
    Except Failure (PLift (∀ {m : Nat} {ls₁' ls₂' : Fin m → RawLevel ℓ}
      (h₁ : ls₁.size = m) (h₂ : ls₂.size = m),
      (∀ i, FLevel.Denotes (ls₁[i.val]'(h₁.symm ▸ i.isLt)) (ls₁' i)) →
      (∀ i, FLevel.Denotes (ls₂[i.val]'(h₂.symm ▸ i.isLt)) (ls₂' i)) →
      (fun i => (⟦ls₁' i⟧ : Level ℓ)) = (⟦ls₂' ·⟧))) := do
  let ⟨hls⟩ ← guardProofOr (ls₁.size = ls₂.size) (.reject .notDefEq)
  let hl ← Fin.sequenceM fun i : Fin ls₁.size =>
    isDefEqLevel ℓ (ls₁[i.val]) (ls₂[i.val]'(hls ▸ i.isLt))
  pure ⟨fun h₁ _ hd₁ hd₂ => funext fun i =>
    hl.down ⟨i.val, h₁.symm ▸ i.isLt⟩ (hd₁ i) (hd₂ i)⟩

end Metalean.Checker.Fast
