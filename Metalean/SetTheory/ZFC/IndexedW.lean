/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Universe.Sort
public import Metalean.SetTheory.Cardinal.Inaccessible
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

theorem exists_fibre (i : K)
    (hsize : ∀ n, level = n + 1 →
      Cardinal.mk C.Label < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} n) ∧
      ∀ a, Cardinal.mk (C.Branch a) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} n))
    (hnode : ∀ n, level = n + 1 → ∀ a xs, (∀ p, xs p ∈ U_ n) → node a xs ∈ U_ n) :
    ∃ X ∈ S_ level, ∀ x, x ∈ X ↔ ∃ t : C.Tree i, C.value level node t = x := by
  cases level with
  | zero =>
    refine ⟨verum.sep (fun x => ∃ t : C.Tree i, C.value 0 node t = x),
      mem_powerset.mpr sep_subset, fun x => ⟨fun h => (mem_sep.mp h).2,
        fun h => mem_sep.mpr ⟨?_, h⟩⟩⟩
    obtain ⟨t, rfl⟩ := h
    cases t
    exact proof_mem_verum
  | succ n =>
    have ⟨ha, hb⟩ := hsize n rfl
    have ht := Tree.card_lt (i := i) (Cardinal.inaccessible_isInaccessible n).lift ha hb
    have : Small.{u} (C.Tree i) :=
      Cardinal.small_of_lift_mk_le_lift (by rw [Cardinal.lift_id'.{u, u + 1}]; exact ht.le)
    refine ⟨range (C.value (i := i) (n + 1) node), ?_, fun _ => mem_range⟩
    refine range_mem_type ?_ fun t => ?_
    · apply Cardinal.lift_lt.{u, u + 1}.mp
      rwa [Cardinal.lift_mk_shrink'']
    clear this ht
    induction t with
    | mk a ts ih => exact hnode n rfl a _ ih

end IndexedContainer

end Metalean
