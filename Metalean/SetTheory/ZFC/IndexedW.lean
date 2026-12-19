/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.Cardinal.Inaccessible
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Universe.Sort

import Mathlib.SetTheory.Ordinal.Univ

@[expose] public section

universe u v w

namespace Metalean

open ZFSet

structure IndexedContainer (K : Type w) where
  Label : Type u
  Branch : Label → Type u
  target : Label → K
  index (a : Label) : Branch a → K

namespace IndexedContainer

variable {K : Type w} {C : IndexedContainer.{u} K} {i : K}

inductive Tree (C : IndexedContainer.{u} K) : K → Type u where
  | mk (a : C.Label) (ts : (p : C.Branch a) → Tree C (C.index a p)) :
    Tree C (C.target a)

noncomputable def Tree.fold {α : Type v} (node : (a : C.Label) → (C.Branch a → α) → α)
    (t : C.Tree i) : α :=
  Tree.rec (motive := fun _ _ => α) (fun a _ ih => node a ih) t

theorem Tree.injective {α : Type v} (f : {i : K} → C.Tree i → α)
    (hlabel : ∀ a₁ a₂ ts₁ ts₂, C.target a₁ = C.target a₂ →
      f (.mk a₁ ts₁) = f (.mk a₂ ts₂) → a₁ = a₂)
    (hchild : ∀ a ts₁ ts₂, f (.mk a ts₁) = f (.mk a ts₂) → ∀ p, f (ts₁ p) = f (ts₂ p)) :
    Function.Injective (@f i) := by
  have he {i j : K} (t₁ : C.Tree i) (t₂ : C.Tree j)
      (hi : i = j) (h : f t₁ = f t₂) : HEq t₁ t₂ := by
    induction t₁ generalizing j with
    | mk a₁ ts₁ ih =>
      cases t₂ with
      | mk a₂ ts₂ =>
        obtain rfl := hlabel a₁ a₂ ts₁ ts₂ hi h
        have ht : ts₁ = ts₂ := funext fun p => eq_of_heq (ih p _ rfl (hchild _ _ _ h p))
        rw [ht]
  exact fun _ _ h => eq_of_heq (he _ _ rfl h)

theorem Tree.card_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (ha : Cardinal.mk C.Label < κ) (hb : ∀ a, Cardinal.mk (C.Branch a) < κ) :
    Cardinal.mk (C.Tree i) < κ := by
  refine lt_of_le_of_lt (Cardinal.mk_le_of_injective
    (Tree.injective (C := C) (fun t => t.fold WType.mk) ?_ ?_)) (hκ.wType_lt ha hb)
  · intro a₁ a₂ ts₁ ts₂ _ h
    exact (WType.mk.inj h).1
  · intro a ts₁ ts₂ h p
    exact congrFun (eq_of_heq (WType.mk.inj h).2) p

variable (C : IndexedContainer.{u + 1} K) (level : Nat)
  (node : (a : C.Label) → (C.Branch a → ZFSet.{u}) → ZFSet.{u})

noncomputable def value {i : K} (t : C.Tree i) : ZFSet.{u} :=
  t.fold fun a xs => propVal level (node a xs)

structure Family where
  carrier (i : K) : ZFSet.{u}
  small : ∀ i, carrier i ∈ S_ level
  mem : ∀ {i x}, x ∈ carrier i ↔ ∃ t : C.Tree i, C.value level node t = x

noncomputable def family
    (hsize : ∀ n, level = n + 1 →
      Cardinal.mk C.Label < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} n) ∧
      ∀ a, Cardinal.mk (C.Branch a) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} n))
    (hnode : ∀ n, level = n + 1 → ∀ a xs, (∀ p, xs p ∈ U_ n) → node a xs ∈ U_ n) :
    C.Family level node := by
  cases level with
  | zero =>
    refine ⟨fun i => verum.sep (fun x => ∃ t : C.Tree i, C.value 0 node t = x),
      fun _ => mem_powerset.mpr sep_subset, fun {_ _} => ⟨fun h => (mem_sep.mp h).2,
        fun h => mem_sep.mpr ⟨?_, h⟩⟩⟩
    obtain ⟨t, rfl⟩ := h
    cases t
    exact proof_mem_verum
  | succ n =>
    have ⟨ha, hb⟩ := hsize n rfl
    have ht (i : K) := Tree.card_lt (i := i) (Cardinal.inaccessible_isInaccessible n).lift ha hb
    letI (i : K) : Small.{u} (C.Tree i) :=
      Cardinal.small_of_lift_mk_le_lift (c := Cardinal.inaccessible n)
        (by rw [Cardinal.lift_id'.{u, u + 1}]; exact (ht i).le)
    refine ⟨fun i => range (C.value (i := i) (n + 1) node), fun i => ?_, fun {_ _} => mem_range⟩
    refine range_mem_type ?_ fun t => ?_
    · apply Cardinal.lift_lt.{u, u + 1}.mp
      rw [Cardinal.lift_mk_shrink'']
      exact ht i
    induction t with
    | mk a ts ih => exact hnode n rfl a _ ih

namespace Family

variable {C : IndexedContainer.{u + 1} K} {level : Nat}
  {node : (a : C.Label) → (C.Branch a → ZFSet.{u}) → ZFSet.{u}}
  (W : C.Family level node)

theorem cases {P : K → ZFSet.{u} → Prop} {x} (hx : x ∈ W.carrier i)
    (h : ∀ a xs, (∀ p, xs p ∈ W.carrier (C.index a p)) →
      P (C.target a) (propVal level (node a xs))) :
    P i x := by
  obtain ⟨t, rfl⟩ := W.mem.mp hx
  cases t with
  | mk a ts => exact h a (fun p => C.value level node (ts p)) fun p => W.mem.mpr ⟨ts p, rfl⟩

variable {a : C.Label} {xs : C.Branch a → ZFSet.{u}}
  (hxs : ∀ p, xs p ∈ W.carrier (C.index a p))

include hxs in
theorem intro : propVal level (node a xs) ∈ W.carrier (C.target a) := by
  have ht := fun p => W.mem.mp (hxs p)
  exact W.mem.mpr ⟨.mk a fun p => (ht p).choose,
    congrArg (fun ys => propVal level (node a ys)) (funext fun p => (ht p).choose_spec)⟩

variable (step : (a : C.Label) → (C.Branch a → ZFSet.{u}) → (C.Branch a → ZFSet.{u}) → ZFSet.{u})

noncomputable def treeRec (t : C.Tree i) : ZFSet.{u} :=
  Tree.rec (C := C) (motive := fun _ _ => ZFSet) (fun a ts ih =>
    step a (fun p => C.value level node (ts p)) ih) t

noncomputable def run (i : K) : ZFSet.{u} → ZFSet.{u} :=
  Function.extend (C.value level node (i := i)) (treeRec (level := level) (node := node) step)
    (fun _ => ∅)

theorem run_mem (P : K → ZFSet.{u} → ZFSet.{u})
    (hs : ∀ a xs ih, (∀ p, xs p ∈ W.carrier (C.index a p)) →
      (∀ p, ih p ∈ P (C.index a p) (xs p)) →
      step a xs ih ∈ P (C.target a) (propVal level (node a xs)))
    {x} (hx : x ∈ W.carrier i) :
    run (level := level) (node := node) step i x ∈ P i x := by
  classical
  have ht {j} (t : C.Tree j) :
      treeRec (level := level) (node := node) step t ∈ P j (C.value level node t) := by
    induction t with
    | mk a ts ih =>
      exact hs a (fun p => C.value level node (ts p)) _ (fun p => W.mem.mpr ⟨ts p, rfl⟩) ih
  have h := W.mem.mp hx
  rw [run, Function.extend_def, dite_eq_left h]
  have hm := ht h.choose
  rw [h.choose_spec] at hm
  exact hm

include hxs in
theorem run_eq (hinj : ∀ j, Function.Injective (C.value level node (i := j))) :
    run (level := level) (node := node) step (C.target a) (propVal level (node a xs)) =
      step a xs (fun p => run (level := level) (node := node) step (C.index a p) (xs p)) := by
  have ht := fun p => W.mem.mp (hxs p)
  have he : (fun p => C.value level node (ht p).choose) = xs :=
    funext fun p => (ht p).choose_spec
  rw [← he]
  have hr {j} (t : C.Tree j) :
      run (level := level) (node := node) step j (C.value level node t) =
        treeRec (level := level) (node := node) step t :=
    (hinj j).extend_apply _ _ _
  refine (hr (.mk a fun p => (ht p).choose)).trans ?_
  exact congrArg (step a _) (funext fun p => (hr (ht p).choose).symm)

end Family

end IndexedContainer

end Metalean
