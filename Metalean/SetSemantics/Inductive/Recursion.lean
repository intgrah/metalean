/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Batteries.Data.Fin.Coding
public import Metalean.SetSemantics.Inductive.Constructor

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {n m level : Nat} {nctors : Fin m → Nat} {s : Fin m} {c : Fin (nctors s)}
  {block bound z vargs : ZFSet} {motive : ZFSet → ZFSet}
  {minors : (s : Fin m) → Fin (nctors s) → ZFSet}
  {γ : Slots n} {codes : (s : Fin m) → Fin (nctors s) → CtorCode n}

def tagOf (s : Fin m) (c : Fin (nctors s)) : Nat :=
  (Fin.encodeSigma nctors ⟨s, c⟩).val

theorem tagOf_injective {s₁ s₂ : Fin m} {c₁ : Fin (nctors s₁)} {c₂ : Fin (nctors s₂)}
    (h : tagOf s₁ c₁ = tagOf s₂ c₂) :
    (⟨s₁, c₁⟩ : (s : Fin m) × Fin (nctors s)) = ⟨s₂, c₂⟩ := by
  simpa using congrArg (Fin.decodeSigma nctors)
    (Fin.ext h : Fin.encodeSigma nctors ⟨s₁, c₁⟩ = Fin.encodeSigma nctors ⟨s₂, c₂⟩)

noncomputable def indOp (codes : (s : Fin m) → Fin (nctors s) → CtorCode.{u} n)
    (γ : Slots.{u} n) (block : ZFSet.{u}) : ZFSet.{u} :=
  range fun p : (s : Fin m) × (c : Fin (nctors s)) × (codes s c).argSet block γ =>
    entry ((codes p.1 p.2.1).targetIndex γ p.2.2) (tagOf p.1 p.2.1) p.2.2

theorem mem_indOp :
    z ∈ indOp codes γ block ↔
      ∃ s c, ∃ vargs ∈ (codes s c).argSet block γ,
        entry ((codes s c).targetIndex γ vargs) (tagOf s c) vargs = z := by
  simp [indOp]

theorem indOp_mono {block₁ block₂ : ZFSet} (h : block₁ ⊆ block₂) :
    indOp codes γ block₁ ⊆ indOp codes γ block₂ := fun _ hz =>
  have ⟨s, c, vargs, hargs, heq⟩ := mem_indOp.mp hz
  mem_indOp.mpr ⟨s, c, vargs, CtorCode.argSet_mono h _ γ hargs, heq⟩

inductive Generated (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (γ : Slots n) : ZFSet → Prop where
  | ctor {s c args children} :
    args ∈ (codes s c).argSet children γ →
    (∀ x ∈ children, Generated codes γ x) →
    Generated codes γ (entry ((codes s c).targetIndex γ args) (tagOf s c) args)

noncomputable def indSet
    (codes : (s : Fin m) → Fin (nctors s) → CtorCode n) (bound : ZFSet) (γ : Slots n) : ZFSet :=
  bound.sep (Generated codes γ)

theorem Generated.mem (h : Generated codes γ z) (hclosed : indOp codes γ block ⊆ block) :
    z ∈ block := by
  induction h with
  | ctor hargs _ ih =>
    exact hclosed (mem_indOp.mpr ⟨_, _, _, CtorCode.argSet_mono (fun x => ih x) _ γ hargs, rfl⟩)

variable (hmaps : Set.MapsTo (indOp codes γ) (Set.Iic bound) (Set.Iic bound))

include hmaps in
theorem Generated.mem_indSet (h : Generated codes γ z) : z ∈ indSet codes bound γ :=
  mem_sep.mpr ⟨h.mem (hmaps (Set.mem_Iic.mpr le_rfl)), h⟩

theorem entry_mem_indSet (hmaps : Set.MapsTo (indOp codes γ) (Set.Iic bound) (Set.Iic bound))
    (hargs : vargs ∈ (codes s c).argSet (indSet codes bound γ) γ) :
    entry ((codes s c).targetIndex γ vargs) (tagOf s c) vargs ∈ indSet codes bound γ :=
  Generated.mem_indSet hmaps (.ctor hargs fun _ h => (mem_sep.mp h).2)

include hmaps in
theorem indSet_unfold :
    indOp codes γ (indSet codes bound γ) = indSet codes bound γ := by
  ext x
  constructor
  · intro h
    obtain ⟨_, _, _, hargs, rfl⟩ := mem_indOp.mp h
    exact entry_mem_indSet hmaps hargs
  · intro h
    have .ctor hargs hchildren := (mem_sep.mp h).2
    exact mem_indOp.mpr ⟨_, _, _, CtorCode.argSet_mono
      (fun x hx => (hchildren x hx).mem_indSet hmaps) _ γ hargs, rfl⟩

inductive Evaluates (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (level : Nat) (minors : (s : Fin m) → Fin (nctors s) → ZFSet)
    (γ : Slots n) : ZFSet → ZFSet → Prop where
  | ctor {s c args children x} {run : ZFSet → ZFSet} :
    entry ((codes s c).targetIndex γ args) (tagOf s c) args = x →
    args ∈ (codes s c).argSet children γ →
    (∀ y ∈ children, Evaluates codes level minors γ y (run y)) →
    Evaluates codes level minors γ x ((codes s c).applyMinor level run γ (minors s c) args)

theorem Evaluates.unique {v₁ v₂ : ZFSet}
    (h₁ : Evaluates codes level minors γ z v₁) (h₂ : Evaluates codes level minors γ z v₂) :
    v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | @ctor s c args children x _ he hargs _ ih =>
    subst x
    have @Evaluates.ctor _ _ _ _ _ _ _ _ _ _ children₂ _ _ he₂ hargs₂ hrec := h₂
    cases tagOf_injective (entry_tag_eq he₂)
    cases entry_args_eq he₂
    exact CtorCode.applyMinor_congr (block := children ∩ children₂)
      (fun y hy => ih y (mem_inter.mp hy).1 (hrec y (mem_inter.mp hy).2)) _ _ _ _
      (CtorCode.argSet_inter (fun _ h₁ h₂ => mem_inter.mpr ⟨h₁, h₂⟩) _ _ _ hargs hargs₂)

noncomputable def runRec (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (level : Nat) (minors : (s : Fin m) → Fin (nctors s) → ZFSet)
    (γ : Slots n) (x : ZFSet) : ZFSet :=
  Classical.epsilon (Evaluates codes level minors γ x)

theorem Generated.evaluates (h : Generated codes γ z) :
    Evaluates codes level minors γ z (runRec codes level minors γ z) := by
  induction h with
  | ctor hargs _ ih => exact Classical.epsilon_spec ⟨_, .ctor rfl hargs ih⟩

theorem runRec_iota (hargs : vargs ∈ (codes s c).argSet block γ)
    (hchildren : ∀ x ∈ block, Generated codes γ x) :
    runRec codes level minors γ (entry ((codes s c).targetIndex γ vargs) (tagOf s c) vargs) =
      (codes s c).applyMinor level (runRec codes level minors γ) γ (minors s c) vargs :=
  (Generated.ctor hargs hchildren).evaluates.unique
    (.ctor rfl hargs fun x hx => (hchildren x hx).evaluates)

def StepSound (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (block : ZFSet) (motive : ZFSet → ZFSet) (level : Nat)
    (minors : (s : Fin m) → Fin (nctors s) → ZFSet) (γ : Slots n) : Prop :=
  ∀ inner ⊆ block, ∀ run : ZFSet → ZFSet, (∀ value ∈ inner, run value ∈ motive value) →
  ∀ s c, ∀ vargs ∈ (codes s c).argSet inner γ,
  (codes s c).applyMinor level run γ (minors s c) vargs ∈
    motive (entry ((codes s c).targetIndex γ vargs) (tagOf s c) vargs)

include hmaps in
theorem runRec_mem
    (hstep : StepSound codes (indSet codes bound γ) motive level minors γ)
    (h : z ∈ indSet codes bound γ) :
    runRec codes level minors γ z ∈ motive z := by
  replace h := (mem_sep.mp h).2
  induction h with
  | ctor hargs hchildren ih =>
    rw [runRec_iota hargs hchildren]
    exact hstep _ (fun x hx => (hchildren x hx).mem_indSet hmaps) _ ih _ _ _ hargs

variable {count : Nat} {arities : Fin count → Nat}
  {vms : Fin count → ZFSet.{u}} {value : ZFSet.{u}}

noncomputable def bundleMotive (level : Nat) (arities : Fin count → Nat)
    (vms : Fin count → ZFSet) (x : ZFSet) : ZFSet :=
  Function.extend (fun s : Fin count => numeral s.val)
    (fun s => Aczel.app (Aczel.appTuple (vms s) (snd (fst x)) (arities s))
      (propVal level (snd x))) (fun _ => ∅) (fst (fst x))

theorem bundleMotive_apply (s : Fin count) (vis : Fin (arities s) → ZFSet) :
    bundleMotive level arities vms (pair (sortKey s.val (encode vis)) value) =
      [zf|$(vms s) vis... $(propVal level value)] := by
  have hi : Function.Injective (fun s : Fin count => (numeral s.val : ZFSet.{u})) :=
    fun _ _ h => Fin.ext (numeral_injective h)
  simp [bundleMotive, sortKey, encode, hi.extend_apply, Aczel.appTuple_encode]

end Metalean
