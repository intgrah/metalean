/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Basic
public import Metalean.Level.Quot.Order
import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' : Nat}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
  {u : Level ℓ} {ν : Param ℓ → Nat}

namespace Inductive

@[mk_iff subsingleton_iff]
structure Subsingleton (I : Inductive ζ ι) : Prop where
  single : ι.nsorts = 1
  unique : ∀ s, ∀ c₁ c₂ : Fin (ι.nctors s), c₁ = c₂
  no_recursive : ∀ s c, (ι.ctors s c).nrecFields = 0
  shape : ∀ s c, ι.nindices s = 0 ∨ I.level = .zero ∧ (ι.ctors s c).nfields = 0
  ordinary : ∀ s c f, ((I.ctors s c).ordinary f).level ≤ I.level

def LargeElim (I : Inductive ζ ι) : Prop :=
  I.Subsingleton ∨ Level.one ≤ I.level

def RecAllowed (I : Inductive ζ ι) (l : Level ℓ) : Prop :=
  I.LargeElim ∨ l = .zero

namespace Subsingleton

theorem field_eval_zero (h : I.Subsingleton) {ls : Fin ι.nlevels → Level ℓ}
    (hz : I.level{ls}.eval ν = 0) {c : Fin (ι.nctors s)} (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level{ls}.eval ν = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← hz, Level.eval_inst, Level.eval_inst]
  exact h.ordinary s c f _

theorem field_zero (h : I.Subsingleton) {ls : Fin ι.nlevels → Level ℓ}
    (hz : I.level{ls} = .zero) {c : Fin (ι.nctors s)} (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level{ls} = .zero :=
  Level.ext fun ν => h.field_eval_zero (ls := ls) (ν := ν) (by simp [hz]) f

theorem nctors_eq_one (h : I.Subsingleton) {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) :
    ι.nctors s = 1 := by
  refine Nat.le_antisymm ?_ (Nat.zero_lt_of_lt c.isLt)
  by_contra hlt
  have h01 : (⟨0, by omega⟩ : Fin (ι.nctors s)) = ⟨1, by omega⟩ := h.unique s _ _
  simp at h01

end Subsingleton

instance Subsingleton.instDecidable (I : Inductive ζ ι) : Decidable I.Subsingleton :=
  decidable_of_iff _ (subsingleton_iff I).symm

instance LargeElim.instDecidable (I : Inductive ζ ι) : Decidable I.LargeElim := by
  unfold LargeElim
  infer_instance

instance RecAllowed.instDecidable (I : Inductive ζ ι) (l : Level ℓ) :
    Decidable (I.RecAllowed l) := by
  unfold Inductive.RecAllowed
  infer_instance

theorem LargeElim.subsingleton {ls : Fin ι.nlevels → Level ℓ}
    (h : I.LargeElim) (hI : I.level{ls}.eval ν = 0) :
    I.Subsingleton := by
  rcases h with h | hlevel
  · exact h
  have hp : 1 ≤ I.level{ls}.eval ν := by
    rw [Level.eval_inst]
    exact hlevel fun p => (ls p).eval ν
  omega

theorem RecAllowed.instL (h : I.RecAllowed u)
    (ls' : Param ℓ → Level ℓ') : I.RecAllowed u{ls'} := by
  rcases h with h | rfl
  · exact .inl h
  · exact .inr rfl

@[simp] theorem subsingleton_map (I : Inductive ζ₁ ι) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (I.map pre).Subsingleton ↔ I.Subsingleton := by
  simp [subsingleton_iff, Inductive.map, Ctor.map, Field.map]

@[simp] theorem largeElim_map (I : Inductive ζ₁ ι) (pre : Sigs.Prefix ζ₁ ζ₂) :
    (I.map pre).LargeElim ↔ I.LargeElim := by
  simp only [LargeElim, subsingleton_map]
  exact Iff.rfl

@[simp] theorem recAllowed_map (I : Inductive ζ₁ ι)
    (pre : Sigs.Prefix ζ₁ ζ₂) (l : Level ℓ) :
    (I.map pre).RecAllowed l ↔ I.RecAllowed l :=
  or_congr (I.largeElim_map pre) Iff.rfl

end Inductive

end Metalean
