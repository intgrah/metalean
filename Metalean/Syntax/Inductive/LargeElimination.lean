/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.PosField

import Mathlib.Tactic.MkIffOfInductiveProp
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ ℓ' : Nat}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
  {u : Level ℓ} {ν : Param ℓ → Nat}

/-- The field contains no recursive occurrence of the block, even under nested types. -/
judgement FieldSig.Nonrecursive {α : IndArity} : FieldSig α → Prop where

  ──────────────────── const
  Nonrecursive .const

  Nonrecursive d
  ──────────────────── pi {d : FieldSig α}
  Nonrecursive (.pi d)

  ──────────────────── input {i : Fin α.nnestables}
  Nonrecursive (.input i)

  ∀ i, Nonrecursive (args i)
  ──────────────────── nested {κ : IndArity} {fields} {s : Fin κ.nsorts} {args :
    Fin κ.nnestables → FieldSig α}
  Nonrecursive (.nested κ fields s args)

instance FieldSig.Nonrecursive.instDecidable {α : IndArity} :
    (d : FieldSig α) → Decidable d.Nonrecursive
  | .const => .isTrue .const
  | .pi d =>
    match instDecidable d with
    | .isTrue h => .isTrue (.pi h)
    | .isFalse h => .isFalse fun | .pi hd => h hd
  | .leaf _ => .isFalse nofun
  | .input _ => .isTrue .input
  | .nested _ _ _ args =>
    letI := fun i => instDecidable (args i)
    decidable_of_iff (∀ i, (args i).Nonrecursive)
      ⟨.nested, fun | .nested h => h⟩

/--
The block's level and constructor shapes justify its impredicativity, K, projection,
η and large elimination flags.
-/
@[mk_iff]
structure IndSig.FlagsWF (ι : IndSig) (u : Level ι.nlevels) : Prop where
  impredicative : ι.isImpredicative → u = .zero
  k : ι.isK → ι.nsorts = 1 ∧ u = .zero ∧
    ∀ s, ι.nctors s = 1 ∧ ∀ c, (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nposFields = 0
  projections : ∀ s : Fin ι.nsorts, ι.hasProjections[s] →
    ¬ι.isImpredicative ∧ ι.nctors s = 1 ∧ ι.nindices s = 0
  eta : ∀ s : Fin ι.nsorts, ι.hasEta[s] → ι.hasProjections[s] ∧
    ∀ t c j, (ι.fields t c j).Nonrecursive
  largeElim : ι.hasLargeElim → ¬ι.isImpredicative ∧
    (Level.one ≤ u ∨ ι.nsorts = 1 ∧ ∀ s : Fin ι.nsorts, ι.nctors s = 0 ∨ ι.hasEta[s] ∨ ι.isK)

instance (ι : IndSig) (u : Level ι.nlevels) : Decidable (ι.FlagsWF u) :=
  decidable_of_iff _ (IndSig.flagsWF_iff ι u).symm

namespace Inductive

/--
The block has one sort and at most one constructor. Its fields are nonrecursive and
bounded by the block level. A constructor must support η or be fieldless at level zero.
-/
@[mk_iff subsingleton_iff]
structure Subsingleton (I : Inductive ζ ι) (E : Env ζ) : Prop where
  single : ι.nsorts = 1
  unique : ∀ s, ∀ c₁ c₂ : Fin (ι.nctors s), c₁ = c₂
  no_recursive : ∀ s c j, (ι.fields s c j).Nonrecursive
  shape : ∀ s c, ι.hasEta.get s ∧ ι.nindices s = 0 ∨
    I.level = .zero ∧ (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nposFields = 0
  ordinary : ∀ s c f, ((I.ctors s c).ordinary f).level ≤ I.level
  positive : ∀ s c j, ((I.ctors s c).positive j).level E I Level.param ≤ I.level

/--
Large elimination is enabled and the block satisfies the subsingleton conditions or
has level at least one.
-/
def LargeElim (I : Inductive ζ ι) (E : Env ζ) : Prop :=
  ι.hasLargeElim ∧ (I.Subsingleton E ∨ Level.one ≤ I.level)

/-- The target is `Prop` or the block admits large elimination. -/
def RecAllowed (I : Inductive ζ ι) (E : Env ζ) (l : Level ℓ) : Prop :=
  I.LargeElim E ∨ l = .zero

namespace Subsingleton

theorem field_eval_zero (h : I.Subsingleton E) {ls : Fin ι.nlevels → Level ℓ}
    (hz : I.level{ls}.eval ν = 0) {c : Fin (ι.nctors s)} (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level{ls}.eval ν = 0 :=
  Nat.eq_zero_of_le_zero ((Level.inst_mono ls (h.ordinary s c f) ν).trans_eq hz)

theorem field_zero (h : I.Subsingleton E) {ls : Fin ι.nlevels → Level ℓ}
    (hz : I.level{ls} = .zero) {c : Fin (ι.nctors s)} (f : Fin (ι.ctors s c).nfields) :
    ((I.ctors s c).ordinary f).level{ls} = .zero :=
  inst_eq_zero_of_le (h.ordinary s c f) ls hz

theorem positive_eval_zero (h : I.Subsingleton E) {ls : Fin ι.nlevels → Level ℓ}
    (hz : I.level{ls}.eval ν = 0) {c : Fin (ι.nctors s)} (j : Fin (ι.ctors s c).nposFields) :
    (((I.ctors s c).positive j).level E I Level.param){ls}.eval ν = 0 :=
  Nat.eq_zero_of_le_zero ((Level.inst_mono ls (h.positive s c j) ν).trans_eq hz)

theorem positive_zero (h : I.Subsingleton E) {ls : Fin ι.nlevels → Level ℓ}
    (hz : I.level{ls} = .zero) {c : Fin (ι.nctors s)} (j : Fin (ι.ctors s c).nposFields) :
    (((I.ctors s c).positive j).level E I Level.param){ls} = .zero :=
  inst_eq_zero_of_le (h.positive s c j) ls hz

end Subsingleton

instance Subsingleton.instDecidable (I : Inductive ζ ι) (E : Env ζ) :
    Decidable (I.Subsingleton E) :=
  decidable_of_iff _ (subsingleton_iff I E).symm

instance LargeElim.instDecidable (I : Inductive ζ ι) (E : Env ζ) :
    Decidable (I.LargeElim E) := by
  unfold LargeElim
  infer_instance

instance RecAllowed.instDecidable (I : Inductive ζ ι) (E : Env ζ) (l : Level ℓ) :
    Decidable (I.RecAllowed E l) := by
  unfold Inductive.RecAllowed
  infer_instance

theorem LargeElim.subsingleton {ls : Fin ι.nlevels → Level ℓ}
    (h : I.LargeElim E) (hI : I.level{ls}.eval ν = 0) :
    I.Subsingleton E := by
  rcases h.2 with h | hlevel
  · exact h
  have hp : 1 ≤ I.level{ls}.eval ν := by
    rw [Level.eval_inst]
    exact hlevel fun p => (ls p).eval ν
  omega

theorem RecAllowed.instL (h : I.RecAllowed E u)
    (ls' : Param ℓ → Level ℓ') : I.RecAllowed E u{ls'} := by
  rcases h with h | rfl
  · exact .inl h
  · exact .inr rfl

@[simp] theorem subsingleton_map (I : Inductive ζ₁ ι) (pre : E₁.Prefix E₂) :
    (I.map pre.sigs).Subsingleton E₂ ↔ I.Subsingleton E₁ := by
  have h (s c j) : (((I.map pre.sigs).ctors s c).positive j).level E₂
      (I.map pre.sigs) Level.param = ((I.ctors s c).positive j).level E₁ I Level.param :=
    PosField.level_map pre I Level.param _
  simp only [subsingleton_iff, h]
  exact Iff.rfl

@[simp] theorem largeElim_map (I : Inductive ζ₁ ι) (pre : E₁.Prefix E₂) :
    (I.map pre.sigs).LargeElim E₂ ↔ I.LargeElim E₁ := by
  simp only [LargeElim, subsingleton_map I pre]
  exact Iff.rfl

@[simp] theorem recAllowed_map (I : Inductive ζ₁ ι)
    (pre : E₁.Prefix E₂) (l : Level ℓ) :
    (I.map pre.sigs).RecAllowed E₂ l ↔ I.RecAllowed E₁ l :=
  or_congr (I.largeElim_map pre) Iff.rfl

end Inductive

end Metalean
