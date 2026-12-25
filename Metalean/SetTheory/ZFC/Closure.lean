/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Aczel.Universe
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.SetTheory.ZFC.IndexedW

@[expose] public section

universe u

namespace ZFSet

open Metalean

structure Closed (S W : ZFSet) : Prop where
  subset : S ⊆ W
  numeral : ∀ n, ZFSet.numeral n ∈ W
  pair : ∀ {x y}, x ∈ W → y ∈ W → ZFSet.pair x y ∈ W
  lam : ∀ {A f}, A ∈ S → (∀ x ∈ A, f x ∈ W) → Aczel.lam A f ∈ W

namespace Closed

variable {S T W : ZFSet.{u}}

theorem mono (h : Closed T W) (hS : S ⊆ T) : Closed S W :=
  ⟨fun _ hx => h.subset (hS hx), h.numeral, h.pair, fun ha => h.lam (hS ha)⟩

theorem empty (h : Closed S W) : ∅ ∈ W := by
  simpa using h.numeral 0

theorem encode (h : Closed S W) {n : Nat} {xs : Fin n → ZFSet}
    (hx : ∀ i, xs i ∈ W) : ZFSet.encode xs ∈ W := by
  induction n with
  | zero => exact h.empty
  | succ n ih => exact h.pair (ih fun i => hx i.castSucc) (hx (Fin.last n))

private abbrev Label (S : ZFSet.{u}) :=
  ↥S ⊕ ULift.{u + 1} Nat ⊕ ULift.{u + 1} Unit ⊕ ↥S

private def branch : Label S → Type (u + 1)
  | .inl _ => ULift.{u + 1} Empty
  | .inr (.inl _) => ULift.{u + 1} Empty
  | .inr (.inr (.inl _)) => ULift.{u + 1} Bool
  | .inr (.inr (.inr A)) => ↥A.val

private def container (S : ZFSet.{u}) : IndexedContainer.{u + 1} Unit where
  Label := Label S
  Branch := branch
  target _ := ()
  index _ _ := ()

open scoped Classical in
private noncomputable def node :
    (a : Label S) → (branch a → ZFSet.{u}) → ZFSet.{u}
  | .inl x => fun _ => x.val
  | .inr (.inl n) => fun _ => ZFSet.numeral n.down
  | .inr (.inr (.inl _)) => fun xs => ZFSet.pair (xs ⟨false⟩) (xs ⟨true⟩)
  | .inr (.inr (.inr A)) => fun xs => Aczel.lam A.val fun x =>
    if hx : x ∈ A.val then xs ⟨x, hx⟩ else ∅

theorem exists_mem_type {k : Nat} (hS : S ∈ U_ k) :
    ∃ W ∈ U_ k, Closed S W := by
  classical
  let κ := Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} k)
  have hk : κ.IsInaccessible := (Cardinal.inaccessible_isInaccessible k).lift
  have hcard {X : ZFSet.{u}} (hx : X ∈ U_ k) : Cardinal.mk (↥X) < κ := by
    rw [cardinalMk_coe_sort]
    exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann
      (Cardinal.inaccessible_isInaccessible k) hx)
  have hl : Cardinal.mk (Label S) < κ := by
    simpa [Label, Cardinal.mk_nat, Cardinal.mk_unit] using
      Cardinal.add_lt_of_lt hk.aleph0_lt.le (hcard hS)
        (Cardinal.add_lt_of_lt hk.aleph0_lt.le hk.aleph0_lt
          (Cardinal.add_lt_of_lt hk.aleph0_lt.le (hk.nat_lt 1) (hcard hS)))
  have hb (a : Label S) : Cardinal.mk (branch a) < κ := by
    rcases a with x | n | b | A
    · simpa [branch, Cardinal.mk_empty] using hk.pos
    · simpa [branch, Cardinal.mk_empty] using hk.pos
    · simpa [branch, Cardinal.mk_bool] using hk.nat_lt 2
    · exact hcard (mem_type_of_mem hS A.property)
  have hn (a : Label S) (xs : branch a → ZFSet.{u}) (hx : ∀ p, xs p ∈ U_ k) : node a xs ∈ U_ k := by
    rcases a with x | n | b | A
    · exact mem_type_of_mem hS x.property
    · exact numeral_mem_type k n.down
    · exact pair_mem_type (hx ⟨false⟩) (hx ⟨true⟩)
    · rw [node]
      exact Aczel.lam_mem_vonNeumann (Cardinal.inaccessible_isInaccessible k)
        (mem_type_of_mem hS A.property) fun x hx' => by
          rw [dite_eq_left hx']
          exact hx ⟨x, hx'⟩
  let C := container S
  let W := C.family (k + 1) (node)
    (fun n h => by
      have e : n = k := Nat.succ.inj h.symm
      subst n
      exact ⟨hl, hb⟩)
    (fun n h => by
      have e : n = k := Nat.succ.inj h.symm
      subst n
      exact hn)
  have hmem (a : Label S) (xs : branch a → ZFSet.{u}) (hx : ∀ p, xs p ∈ W.carrier ()) :
      node a xs ∈ W.carrier () := by
    have h := W.intro hx
    change propVal (k + 1) (node a xs) ∈ W.carrier () at h
    simpa using h
  refine ⟨W.carrier (), W.small (), ?_⟩
  constructor
  · intro x hx
    exact hmem (.inl ⟨x, hx⟩) (fun p => p.down.elim) (fun p => p.down.elim)
  · exact fun n => hmem (.inr (.inl ⟨n⟩)) (fun p => p.down.elim) (fun p => p.down.elim)
  · intro x y hx hy
    exact hmem (.inr (.inr (.inl ⟨()⟩))) (fun p => if p.down then y else x) fun p => by
      cases p.down <;> simp [hx, hy]
  · intro A f hA hf
    have h := hmem (.inr (.inr (.inr ⟨A, hA⟩))) (fun x => f x.val) (fun x => hf x.val x.property)
    change Aczel.lam A (fun x => if hx : x ∈ A then f x else ∅) ∈ W.carrier () at h
    rw [Aczel.lam_congr (g := f) (fun x hx => by simp [hx])] at h
    exact h

end Closed

end ZFSet
