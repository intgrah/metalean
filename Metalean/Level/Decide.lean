/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Raw

import Mathlib.Data.List.Sort
import Mathlib.Order.Preorder.Finite
import Metalean.Data.List
import Metalean.Level.Normalize
import Std.Data.ExtTreeMap

/-!
# Level algebra

This file incorporates code from Lean4Lean.

## References

- Yoan Géran, _A Canonical Form for Universe Levels in Impredicative Type Theory_, CSL 2026,
  <https://doi.org/10.4230/LIPIcs.CSL.2026.39>
-/

namespace Metalean.RawLevel

variable {ℓ : Nat}

abbrev Guard (ℓ : Nat) : Type := List (Param ℓ)

namespace Guard

def sat (G : Guard ℓ) (ν : Param ℓ → Nat) : Bool :=
  G.all fun p => ν p != 0

def subset (G₁ G₂ : Guard ℓ) : Bool :=
  G₁.all fun p => G₂.contains p

variable (ν : Param ℓ → Nat)

@[simp] theorem sat_nil : sat [] ν = true := rfl

@[simp] theorem sat_cons (p : Param ℓ) (G : Guard ℓ) :
    sat (p :: G) ν = ((ν p != 0) && sat G ν) := by
  simp [sat]

theorem sat_iff {G : Guard ℓ} : sat G ν = true ↔ ∀ p ∈ G, ν p ≠ 0 := by
  simp [sat]

theorem subset_iff {G₁ G₂ : Guard ℓ} : subset G₁ G₂ = true ↔ ∀ p ∈ G₁, p ∈ G₂ := by
  simp [subset]

theorem sat_of_subset {G₁ G₂ : Guard ℓ} :
    subset G₁ G₂ = true →
    sat G₂ ν = true →
    sat G₁ ν = true :=
  fun h hs => (sat_iff ν).mpr fun p hp => (sat_iff ν).mp hs p (subset_iff.mp h p hp)

end Guard

inductive Sub (ℓ : Nat) where
  | const (guard : Guard ℓ) (offset : Nat)
  | var (p : Param ℓ) (guard : Guard ℓ) (offset : Nat)
deriving DecidableEq

namespace Sub

def offset : Sub ℓ → Nat
  | const _ k | var _ _ k => k

def eval (ν : Param ℓ → Nat) : Sub ℓ → Nat
  | const G k => if Guard.sat G ν then k else 0
  | var p G k => if Guard.sat (p :: G) ν then ν p + k else 0

def nontrivial : Sub ℓ → Bool
  | const _ k => k != 0
  | var .. => true

def dominates : Sub ℓ → Sub ℓ → Bool
  | const G₂ k₂, const G₁ k₁ => Guard.subset G₂ G₁ && decide (k₁ ≤ k₂)
  | var p₂ G₂ k₂, const G₁ k₁ => Guard.subset (p₂ :: G₂) G₁ && decide (k₁ ≤ k₂ + 1)
  | const .., var .. => false
  | var p₂ G₂ k₂, var p₁ G₁ k₁ =>
    decide (p₂ = p₁) && Guard.subset G₂ (p₁ :: G₁) && decide (k₁ ≤ k₂)

def evalMax (ν : Param ℓ → Nat) (S : List (Sub ℓ)) : Nat :=
  (S.map (eval ν)).foldr Nat.max 0

def subsLe (S₁ S₂ : List (Sub ℓ)) : Bool :=
  S₁.all fun t₁ => S₂.any fun t₂ => dominates t₂ t₁

variable (ν : Param ℓ → Nat)

@[simp] theorem evalMax_nil : evalMax ν ([] : List (Sub ℓ)) = 0 := rfl

@[simp] theorem evalMax_cons (t : Sub ℓ) (S : List (Sub ℓ)) :
    evalMax ν (t :: S) = Nat.max (t.eval ν) (evalMax ν S) := rfl

theorem le_evalMax {t : Sub ℓ} {S : List (Sub ℓ)} :
    t ∈ S →
    t.eval ν ≤ evalMax ν S :=
  fun h => List.foldr_max_le_of_mem (List.mem_map_of_mem h)

theorem evalMax_le {S : List (Sub ℓ)} {n : Nat} (h : ∀ t ∈ S, t.eval ν ≤ n) :
    evalMax ν S ≤ n := by
  refine List.foldr_max_le_of_all fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact h t ht

theorem eval_const_le (G : Guard ℓ) (k : Nat) : eval ν (const G k) ≤ k := by
  simp only [eval]
  split <;> simp

theorem dominates_sound {t₁ t₂ : Sub ℓ} :
    dominates t₂ t₁ = true →
    t₁.eval ν ≤ t₂.eval ν := by
  cases t₂ with
  | const G₂ k₂ =>
    cases t₁ with
    | const G₁ k₁ =>
      simp only [dominates, Bool.and_eq_true, decide_eq_true_eq, eval]
      intro ⟨hsub, hk⟩
      by_cases h₁ : Guard.sat G₁ ν = true
      · simp only [h₁, ↓reduceIte, Guard.sat_of_subset ν hsub h₁, ge_iff_le]
        exact hk
      · simp [h₁]
    | var p₁ G₁ k₁ => simp!
  | var p₂ G₂ k₂ =>
    cases t₁ with
    | const G₁ k₁ =>
      simp only [dominates, Bool.and_eq_true, decide_eq_true_eq, eval]
      intro ⟨hsub, hk⟩
      by_cases h₁ : Guard.sat G₁ ν = true
      · have hsat := Guard.sat_of_subset ν hsub h₁
        have hp : ν p₂ ≠ 0 := (Guard.sat_iff ν).mp hsat p₂ List.mem_cons_self
        rw [ite_eq_left h₁, ite_eq_left hsat]
        omega
      · simp [h₁]
    | var p₁ G₁ k₁ =>
      simp only [dominates, Bool.and_eq_true, decide_eq_true_eq, eval]
      intro ⟨⟨rfl, hsub⟩, hk⟩
      by_cases h₁ : Guard.sat (p₂ :: G₁) ν = true
      · have hsat : Guard.sat (p₂ :: G₂) ν = true :=
          (Guard.sat_iff ν).mpr fun q hq => match List.mem_cons.mp hq with
            | .inl rfl => (Guard.sat_iff ν).mp h₁ q List.mem_cons_self
            | .inr hq => (Guard.sat_iff ν).mp h₁ q (Guard.subset_iff.mp hsub q hq)
        rw [ite_eq_left h₁, ite_eq_left hsat]
        omega
      · simp [h₁]

theorem exists_dominator {S : List (Sub ℓ)} {t : Sub ℓ} :
    t.nontrivial = true →
    (∀ ν, t.eval ν ≤ evalMax ν S) →
    ∃ t' ∈ S, dominates t' t = true := by
  intro hnt h
  cases t with
  | const G k =>
    have hk : k ≠ 0 := by simpa! using hnt
    let ν : Param ℓ → Nat := fun p => if p ∈ G then 1 else 0
    have hmem (p : Param ℓ) : ν p ≠ 0 → p ∈ G := by
      simp only [ν]
      split <;> simp_all
    have hle (p : Param ℓ) : ν p ≤ 1 := by
      simp only [ν]
      split <;> omega
    have hsat : Guard.sat G ν = true := (Guard.sat_iff ν).mpr fun p hp => by simp [ν, hp]
    have hval : eval ν (const G k) = k := by simp! [hsat]
    obtain hz | ⟨y, hy, hyle⟩ := List.le_foldr_max_iff (hval ▸ h ν)
    · exact absurd hz hk
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hy
    refine ⟨t', ht', ?_⟩
    cases t' with
    | const G₂ k₂ =>
      simp only [eval] at hyle
      split at hyle
      · simp only [dominates, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Guard.subset_iff.mpr fun p hp => hmem p ((Guard.sat_iff ν).mp ‹_› p hp), hyle⟩
      · omega
    | var p₂ G₂ k₂ =>
      simp only [eval] at hyle
      split at hyle
      · rename_i hsat₂
        have := hle p₂
        simp only [dominates, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Guard.subset_iff.mpr fun p hp => hmem p ((Guard.sat_iff ν).mp hsat₂ p hp), by omega⟩
      · omega
  | var p G k =>
    let N := (S.map offset).foldr Nat.max 0 + 2
    let ν : Param ℓ → Nat := fun q => if q = p then N else if q ∈ G then 1 else 0
    have hN : 2 ≤ N := by simp only [N]; omega
    have hνp : ν p = N := by simp [ν]
    have hmem (q : Param ℓ) : ν q ≠ 0 → q ∈ p :: G := by
      simp only [ν, List.mem_cons]
      split <;> [simp_all; (split <;> simp_all)]
    have hne (q : Param ℓ) : q ≠ p → ν q ≤ 1 := by
      simp only [ν]
      intro hq
      simp [hq]
      split <;> omega
    have hbound (t' : Sub ℓ) : t' ∈ S → t'.offset + 2 ≤ N := fun ht' => by
      have := List.foldr_max_le_of_mem (List.mem_map_of_mem (f := offset) ht')
      simp only [N]
      omega
    have hsat : Guard.sat (p :: G) ν = true := (Guard.sat_iff ν).mpr fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · simp only [ν]
        split
        · omega
        · simp
    have hval : eval ν (var p G k) = N + k := by simp! [hsat, hνp]
    obtain hz | ⟨y, hy, hyle⟩ := List.le_foldr_max_iff (hval ▸ h ν)
    · omega
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hy
    have hoff := hbound t' ht'
    refine ⟨t', ht', ?_⟩
    cases t' with
    | const G₂ k₂ =>
      have := eval_const_le ν G₂ k₂
      simp only [offset] at hoff
      omega
    | var p₂ G₂ k₂ =>
      simp only [offset] at hoff
      simp only [eval] at hyle
      split at hyle
      · rename_i hsat₂
        have hp₂ : p₂ = p := by
          by_contra hc
          have := hne p₂ hc
          omega
        subst hp₂
        rw [hνp] at hyle
        simp only [dominates, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨trivial, Guard.subset_iff.mpr fun q hq =>
          hmem q ((Guard.sat_iff ν).mp hsat₂ q (List.mem_cons_of_mem _ hq))⟩, by omega⟩
      · omega

theorem dominates_of_le {t₁ t₂ : Sub ℓ} (ht : t₁.nontrivial)
    (h : ∀ ν, t₁.eval ν ≤ t₂.eval ν) : t₂.dominates t₁ := by
  have ⟨t, ht, hd⟩ := exists_dominator (S := [t₂]) ht fun ν => by simpa using h ν
  obtain rfl := List.mem_singleton.mp ht
  exact hd

inductive Valid : Sub ℓ → Prop where
  | const {G : Guard ℓ} {k : Nat} :
    G.SortedLT → k ≠ 0 → Valid (.const G k)
  | var {G : Guard ℓ} {p : Param ℓ} {k : Nat} :
    G.SortedLT → p ∈ G → Valid (.var p G k)

theorem Valid.nontrivial {t : Sub ℓ} (h : t.Valid) : t.nontrivial := by
  cases h <;> simp_all [Sub.nontrivial]

theorem Valid.antisymm {t₁ t₂ : Sub ℓ} (h₁ : t₁.Valid) (h₂ : t₂.Valid)
    (h₁₂ : t₁.dominates t₂) (h₂₁ : t₂.dominates t₁) : t₁ = t₂ := by
  cases h₁ with
  | const hs₁ _ =>
    cases h₂ with
    | const hs₂ _ =>
      simp only [dominates, Bool.and_eq_true, Guard.subset_iff, decide_eq_true_eq] at h₁₂ h₂₁
      exact congrArg₂ Sub.const
        (hs₁.eq_of_mem_iff hs₂ fun p => ⟨h₁₂.1 p, h₂₁.1 p⟩) (Nat.le_antisymm h₂₁.2 h₁₂.2)
    | var => contradiction
  | var hs₁ hp₁ =>
    cases h₂ with
    | const => contradiction
    | var hs₂ hp₂ =>
      simp only [dominates, Bool.and_eq_true, Guard.subset_iff, decide_eq_true_eq] at h₁₂ h₂₁
      obtain ⟨⟨rfl, hsub⟩, hk⟩ := h₁₂
      have hg := hs₁.eq_of_mem_iff hs₂ fun p => by
        have := hsub p
        have := h₂₁.1.2 p
        grind
      rw [hg, Nat.le_antisymm h₂₁.2 hk]

end Sub

abbrev Path (ℓ : Nat) := {G : Guard ℓ // G.SortedLT}

namespace Path

def add (G : Path ℓ) (p : Param ℓ) : Path ℓ :=
  if h : p ∈ G.val then G
  else ⟨G.val.orderedInsert (· ≤ ·) p, by
    have hs := G.property.sortedLE.pairwise.orderedInsert p G.val
    exact hs.sortedLE.sortedLT_of_nodup
      ((List.perm_orderedInsert (· ≤ ·) p G.val).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨h, G.property.nodup⟩))⟩

@[simp] theorem mem_add (G : Path ℓ) (p q : Param ℓ) :
    q ∈ (G.add p).val ↔ q = p ∨ q ∈ G.val := by
  unfold add
  split
  · grind
  · simp

@[simp] theorem sat_add (G : Path ℓ) (p : Param ℓ) (ν : Param ℓ → Nat) :
    Guard.sat (G.add p).val ν = ((ν p != 0) && Guard.sat G.val ν) := by
  rw [Bool.eq_iff_iff]
  simp [Guard.sat_iff, or_imp, forall_and]

end Path

abbrev Key (ℓ : Nat) := Guard ℓ × Option (Param ℓ)

attribute [local instance] lexOrd

def Sub.key : Sub ℓ → Key ℓ
  | .const G _ => (G, none)
  | .var p G _ => (G, some p)

def Key.term (k : Nat) : Key ℓ → Sub ℓ
  | (G, none) => .const G k
  | (G, some p) => .var p G k

@[simp] theorem Sub.term_key (t : Sub ℓ) : t.key.term t.offset = t := by
  cases t <;> rfl

@[simp] theorem Key.key_term (a : Key ℓ) (k : Nat) : (a.term k).key = a := by
  obtain ⟨_, _ | _⟩ := a <;> rfl

@[simp] theorem Key.offset_term (a : Key ℓ) (k : Nat) : (a.term k).offset = k := by
  obtain ⟨_, _ | _⟩ := a <;> rfl

instance : Preorder (Sub ℓ) where
  le t₁ t₂ := ∀ ν, t₁.eval ν ≤ t₂.eval ν
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h₁ h₂ ν := Nat.le_trans (h₁ ν) (h₂ ν)

theorem Sub.le_of_offset {t₁ t₂ : Sub ℓ} (h : t₁.key = t₂.key) (hk : t₁.offset ≤ t₂.offset) :
    t₁ ≤ t₂ := by
  intro ν
  cases t₁ <;> cases t₂ <;> simp_all [key, offset, eval] <;> grind

structure Normal (ℓ : Nat) where
  table : Std.ExtTreeMap (Key ℓ) Nat
  valid : ∀ t : Sub ℓ, table[t.key]? = some t.offset → t.Valid

namespace Normal

def empty : Normal ℓ := ⟨∅, by simp⟩

def terms (s : Normal ℓ) : List (Sub ℓ) :=
  s.table.toList.map fun (a, k) => a.term k

theorem mem_terms {s : Normal ℓ} {t : Sub ℓ} :
    t ∈ s.terms ↔ s.table[t.key]? = some t.offset := by
  constructor
  · intro h
    obtain ⟨⟨a, k⟩, ha, rfl⟩ := List.mem_map.mp h
    simpa using ha
  · intro h
    exact List.mem_map.mpr ⟨(t.key, t.offset), by simpa using h, t.term_key⟩

theorem eq_of_key_offset {t u : Sub ℓ} (hk : t.key = u.key) (ho : t.offset = u.offset) :
    t = u := by
  rw [← t.term_key, hk, ho, u.term_key]

def put (s : Normal ℓ) (t : Sub ℓ) (ht : t.Valid) : Normal ℓ where
  table := s.table.insert t.key t.offset
  valid := by
    intro u hu
    simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hu
    split at hu
    · rename_i hk
      exact eq_of_key_offset hk (Option.some.inj hu) ▸ ht
    · exact s.valid u hu

def add (s : Normal ℓ) (t : Sub ℓ) (ht : t.Valid) : Normal ℓ :=
  if (s.table[t.key]?).any (t.offset ≤ ·) then s else s.put t ht

def addConst (s : Normal ℓ) (G : Path ℓ) (k : Nat) : Normal ℓ :=
  if h : k = 0 then s else s.add (.const G.val k) (.const G.property h)

def addVar (s : Normal ℓ) (G : Path ℓ) (p : Param ℓ) (k : Nat) : Normal ℓ :=
  s.add (.var p (G.add p).val k) (.var (G.add p).property (by simp))

def eval (ν : Param ℓ → Nat) (s : Normal ℓ) : Nat := Sub.evalMax ν s.terms

variable (ν : Param ℓ → Nat)

theorem eval_add (s : Normal ℓ) (t : Sub ℓ) (ht : t.Valid) :
    (s.add t ht).eval ν = Nat.max (s.eval ν) (t.eval ν) := by
  unfold add
  split
  · rename_i h
    obtain ⟨k, hk, hle⟩ := (Option.any_eq_true ..).mp h
    have hmem : t.key.term k ∈ s.terms := mem_terms.mpr (by simpa using hk)
    have ht' : t ≤ t.key.term k := Sub.le_of_offset (by simp) (by simpa using hle)
    exact (Nat.max_eq_left ((ht' ν).trans (Sub.le_evalMax ν hmem))).symm
  · rename_i h
    simp only [Option.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h
    apply Nat.le_antisymm
    · refine Sub.evalMax_le ν fun u hu => ?_
      simp only [mem_terms, put, Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq] at hu
      split at hu
      · rename_i hk
        rw [← eq_of_key_offset hk (Option.some.inj hu)]
        exact Nat.le_max_right _ _
      · exact (Sub.le_evalMax ν (mem_terms.mpr hu)).trans (Nat.le_max_left _ _)
    · have ht' : t.eval ν ≤ (s.put t ht).eval ν :=
        Sub.le_evalMax ν (mem_terms.mpr (by simp [put]))
      refine Nat.max_le.mpr ⟨Sub.evalMax_le ν fun u hu => ?_, ht'⟩
      by_cases hk : t.key = u.key
      · have hle := h u.offset (by rw [hk]; exact mem_terms.mp hu)
        exact (Sub.le_of_offset hk.symm (by omega) ν).trans ht'
      · apply Sub.le_evalMax
        simpa [mem_terms, put, Std.ExtTreeMap.getElem?_insert, hk] using hu

@[simp] theorem eval_addConst (s : Normal ℓ) (G : Path ℓ) (k : Nat) :
    (s.addConst G k).eval ν = Nat.max (s.eval ν) (if Guard.sat G.val ν then k else 0) := by
  unfold addConst
  split
  · simp [*]
  · simp [eval_add, Sub.eval]

@[simp] theorem eval_addVar (s : Normal ℓ) (G : Path ℓ) (p : Param ℓ) (k : Nat) :
    (s.addVar G p k).eval ν =
      Nat.max (s.eval ν) (if (ν p != 0) && Guard.sat G.val ν then ν p + k else 0) := by
  simp [addVar, eval_add, Sub.eval, Guard.sat_cons]

theorem subsLe_iff (s₁ s₂ : Normal ℓ) :
    Sub.subsLe s₁.terms s₂.terms ↔ ∀ ν, s₁.eval ν ≤ s₂.eval ν := by
  simp only [Sub.subsLe, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h ν
    refine Sub.evalMax_le ν fun t ht => ?_
    have ⟨u, hu, hd⟩ := h t ht
    exact (Sub.dominates_sound ν hd).trans (Sub.le_evalMax ν hu)
  · intro h t ht
    exact Sub.exists_dominator (s₁.valid t (mem_terms.mp ht)).nontrivial fun ν =>
      (Sub.le_evalMax ν ht).trans (h ν)

def minimize (s : Normal ℓ) : Normal ℓ where
  table :=
    let ts := s.terms
    s.table.filter fun a k => !(ts.any fun u => u.key != a && u.dominates (a.term k))
  valid := by
    intro t h
    rw [Std.ExtTreeMap.getElem?_filter'] at h
    exact s.valid t (Option.filter_eq_some_iff.mp h).1

theorem mem_minimize {s : Normal ℓ} {t : Sub ℓ} :
    t ∈ s.minimize.terms ↔ t ∈ s.terms ∧ ∀ u ∈ s.terms, u.dominates t → u = t := by
  rw [mem_terms, minimize, Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff]
  simp only [Sub.term_key, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    bne_iff_ne, not_and, ← mem_terms]
  constructor
  · intro ⟨ht, h⟩
    refine ⟨ht, fun u hu hd => ?_⟩
    by_cases hk : u.key = t.key
    · rw [mem_terms, hk, mem_terms.mp ht] at hu
      exact eq_of_key_offset hk (Option.some.inj hu.symm)
    · exact (h u hu hk hd).elim
  · intro ⟨ht, h⟩
    exact ⟨ht, fun u hu hk hd => hk (congrArg Sub.key (h u hu hd))⟩

theorem eval_minimize (s : Normal ℓ) : s.minimize.eval ν = s.eval ν := by
  apply Nat.le_antisymm
  · exact Sub.evalMax_le ν fun _ ht => Sub.le_evalMax ν (mem_minimize.mp ht).1
  · refine Sub.evalMax_le ν fun t ht => ?_
    have ⟨u, htu, hu, hmax⟩ := s.terms.toFinset.exists_le_maximal (List.mem_toFinset.mpr ht)
    have hu' := List.mem_toFinset.mp hu
    apply Nat.le_trans (htu ν)
    refine Sub.le_evalMax ν (mem_minimize.mpr ⟨hu', fun v hv hd => ?_⟩)
    have hvu := hmax (List.mem_toFinset.mpr hv) (fun ν => Sub.dominates_sound ν hd)
    have hv' := s.valid v (mem_terms.mp hv)
    exact hv'.antisymm (s.valid u (mem_terms.mp hu')) hd
      (Sub.dominates_of_le hv'.nontrivial hvu)

theorem subset_of_eval_eq {s₁ s₂ : Normal ℓ} (h : ∀ ν, s₁.eval ν = s₂.eval ν) :
    s₁.minimize.terms ⊆ s₂.minimize.terms := by
  have he (ν) : s₁.minimize.eval ν = s₂.minimize.eval ν := by rw [eval_minimize, h, eval_minimize]
  have h₁₂ := (subsLe_iff s₁.minimize s₂.minimize).mpr fun ν => (he ν).le
  have h₂₁ := (subsLe_iff s₂.minimize s₁.minimize).mpr fun ν => (he ν).ge
  simp only [Sub.subsLe, List.all_eq_true, List.any_eq_true] at h₁₂ h₂₁
  intro t ht
  have ⟨u, hu, hut⟩ := h₁₂ t ht
  have ⟨v, hv, hvu⟩ := h₂₁ u hu
  have ht' := s₁.minimize.valid t (mem_terms.mp ht)
  have hvt := Sub.dominates_of_le ht'.nontrivial fun ν =>
    (Sub.dominates_sound ν hut).trans (Sub.dominates_sound ν hvu)
  obtain rfl := (mem_minimize.mp ht).2 v (mem_minimize.mp hv).1 hvt
  rwa [ht'.antisymm (s₂.minimize.valid _ (mem_terms.mp hu)) hvu hut]

end Normal

def collect (s : Normal ℓ) (G : Path ℓ) (k : Nat) : RawLevel ℓ → Normal ℓ
  | zero => s.addConst G k
  | succ l => collect s G (k + 1) l
  | max l₁ l₂ => collect (collect s G k l₁) G k l₂
  | param p => (s.addConst G k).addVar G p k
  | imax _ zero => s.addConst G k
  | imax l₁ (succ l₂) => collect (collect s G k l₁) G (k + 1) l₂
  | imax l₁ (max l₂ l₃) => collect (collect s G k (l₁.imax l₂)) G k (l₁.imax l₃)
  | imax l₁ (imax l₂ l₃) => collect (collect s G k (l₁.imax l₃)) G k (l₂.imax l₃)
  | imax l₁ (param p) => collect ((s.addConst G k).addVar G p k) (G.add p) k l₁
termination_by l => sizeOf l

theorem eval_collect (ν : Param ℓ → Nat) (s : Normal ℓ) (G : Path ℓ) (k : Nat) (l : RawLevel ℓ) :
    (collect s G k l).eval ν =
      Nat.max (s.eval ν) (if Guard.sat G.val ν then l.eval ν + k else 0) := by
  fun_induction collect s G k l with
  | case1 | case5 => simp
  | case2 _ _ _ _ ih => simp [ih, Nat.add_assoc, Nat.add_comm 1]
  | case3 _ _ _ _ _ ih₁ ih₂ | case6 _ _ _ _ _ ih₁ ih₂ =>
    rw [ih₂, ih₁]
    simp only [eval_max, eval_imax, eval_succ, Nat.imax_succ_right, Nat.max_eq_max]
    split <;> omega
  | case4 _ _ _ p =>
    by_cases hp : ν p = 0 <;> simp [hp, Nat.max_eq_max]
    split_ifs <;> omega
  | case7 _ _ _ _ _ _ ih₁ ih₂ | case8 _ _ _ _ _ _ ih₁ ih₂ =>
    rw [ih₂, ih₁]
    simp only [eval_imax, eval_max, Nat.imax, Nat.max_eq_max, Nat.max_eq_zero_iff]
    split_ifs <;> omega
  | case9 _ _ _ _ p ih =>
    rw [ih]
    by_cases hp : ν p = 0 <;> simp [hp, Nat.imax, Nat.max_eq_max]
    split_ifs <;> omega

def canonical (l : RawLevel ℓ) : Normal ℓ :=
  collect .empty ⟨[], List.sortedLT_nil⟩ 0 l

@[simp] theorem eval_canonical (ν : Param ℓ → Nat) (l : RawLevel ℓ) :
    (canonical l).eval ν = l.eval ν := by
  rw [canonical, eval_collect]
  have he : (Normal.empty (ℓ := ℓ)).table.toList = [] :=
    Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl
  simp [Normal.eval, Normal.terms, he]

public def decLe (l₁ l₂ : RawLevel ℓ) : Bool :=
  Sub.subsLe (canonical l₁.normalize).terms (canonical l₂.normalize).terms

public theorem decLe_iff (l₁ l₂ : RawLevel ℓ) : decLe l₁ l₂ = true ↔ l₁ ≤ l₂ := by
  rw [decLe, Normal.subsLe_iff]
  simp only [eval_canonical, (normalize_equiv l₁).eval, (normalize_equiv l₂).eval]
  rfl

def normalForm (l : RawLevel ℓ) : Std.ExtTreeMap (Key ℓ) Nat :=
  (canonical l).minimize.table

theorem normalForm_eq_iff (l₁ l₂ : RawLevel ℓ) : normalForm l₁ = normalForm l₂ ↔ l₁ ≈ l₂ := by
  constructor
  · intro h
    apply Equiv.of_eval
    intro ν
    rw [← eval_canonical ν l₁, ← eval_canonical ν l₂, ← Normal.eval_minimize,
      ← Normal.eval_minimize ν (canonical l₂)]
    unfold normalForm at h
    simp [Normal.eval, Normal.terms, h]
  · intro h
    have he : ∀ ν, (canonical l₁).eval ν = (canonical l₂).eval ν := fun ν => by
      simpa using h.eval ν
    apply Std.ExtTreeMap.ext_getElem?
    intro a
    apply Option.ext
    intro k
    have hm : a.term k ∈ (canonical l₁).minimize.terms ↔ a.term k ∈ (canonical l₂).minimize.terms :=
      ⟨fun ht => Normal.subset_of_eval_eq he ht,
        fun ht => Normal.subset_of_eval_eq (fun ν => (he ν).symm) ht⟩
    simpa [Normal.mem_terms, normalForm] using hm

public def decEquiv (l₁ l₂ : RawLevel ℓ) : Bool :=
  let u := l₁.normalize
  let v := l₂.normalize
  u == v || normalForm u == normalForm v

public theorem decEquiv_iff (l₁ l₂ : RawLevel ℓ) : decEquiv l₁ l₂ ↔ l₁ ≈ l₂ := by
  simp only [decEquiv, Bool.or_eq_true, beq_iff_eq, normalForm_eq_iff]
  constructor
  · intro h
    have he : l₁.normalize ≈ l₂.normalize := h.elim (fun e => e ▸ Equiv.refl _) id
    exact (normalize_equiv l₁).symm.trans (he.trans (normalize_equiv l₂))
  · intro h
    exact .inr ((normalize_equiv l₁).trans (h.trans (normalize_equiv l₂).symm))

public instance : DecidableLE (RawLevel ℓ) :=
  fun l₁ l₂ => decidable_of_iff _ (decLe_iff l₁ l₂)

public instance (l₁ l₂ : RawLevel ℓ) : Decidable (l₁ ≈ l₂) :=
  decidable_of_iff _ (decEquiv_iff l₁ l₂)

end Metalean.RawLevel
