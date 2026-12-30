/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.FEnv
public import Metalean.Data.UInt64

@[expose] public section

namespace Metalean.Checker.Fast

abbrev FCtx := Array ExprId

@[inline] def FCtx.bound (G : FCtx) (i : Nat) : Option ExprId :=
  if h : i < G.size then some G[G.size - 1 - i] else none

theorem FCtx.lt_of_bound {G : FCtx} {j : Nat} {x : ExprId} (h : G.bound j = some x) :
    j < G.size := by
  unfold bound at h
  split at h
  · assumption
  cases h

theorem FCtx.le_of_bound_eq_none {G : FCtx} {j : Nat} (h : G.bound j = none) :
    G.size ≤ j := by
  unfold bound at h
  split at h
  · cases h
  omega

@[simp] theorem FCtx.bound_push_zero (G : FCtx) (x : ExprId) :
    bound (G.push x) 0 = some x := by
  simp [bound]

@[simp] theorem FCtx.bound_push_succ (G : FCtx) (x : ExprId) (j : Nat) :
    bound (G.push x) (j + 1) = G.bound j := by
  simp only [bound, Array.size_push, Nat.add_lt_add_iff_right]
  split
  · rw [Array.getElem_push_lt (by omega)]
    simp [Nat.sub_sub, Nat.add_comm 1 j]
  rfl

private theorem FCtx.bound_bit {m : UInt64} {G₁ G₂ : FCtx} {j : Nat}
    (h : G₁.bound m.trailingZeros = G₂.bound m.trailingZeros)
    (hj : m.toNat.testBit j)
    (hr : (m &&& (m - 1)).toNat.testBit j → G₁.bound j = G₂.bound j) :
    G₁.bound j = G₂.bound j := by
  cases hb : (m &&& (m - 1)).toNat.testBit j with
  | false => rwa [UInt64.trailingZeros_eq_of_testBit hj hb] at h
  | true => exact hr hb

theorem and_sub_one_lt {m : UInt64} (h : m ≠ 0) :
    (m &&& (m - 1)).toNat < m.toNat :=
  UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt UInt64.and_le_right
    (UInt64.sub_lt (by decide)
      (UInt64.le_iff_toNat_le.mpr (UInt64.lt_iff_toNat_lt.mp
        (UInt64.pos_iff_ne_zero.mpr h)))))

@[inline] def FCtx.matchesBound (G₁ G₂ : FCtx) (j : Nat) : Bool :=
  match G₂.bound j with
  | some x => (G₁.bound j).isEqSome x
  | none => (G₁.bound j).isNone

@[simp] theorem FCtx.matchesBound_iff (G₁ G₂ : FCtx) (j : Nat) :
    matchesBound G₁ G₂ j ↔ G₁.bound j = G₂.bound j := by
  unfold matchesBound
  cases G₁.bound j <;> cases G₂.bound j <;> simp

def FCtx.matchesBits (G₁ G₂ : @& FCtx) (m : UInt64) : Bool :=
  if h : m = 0 then true
  else if matchesBound G₁ G₂ m.trailingZeros then matchesBits G₁ G₂ (m &&& (m - 1)) else false
termination_by m.toNat
decreasing_by exact and_sub_one_lt h

theorem FCtx.matchesBits_self (G : FCtx) (m : UInt64) : matchesBits G G m := by
  induction m using (measure UInt64.toNat).wf.induction with
  | h m ih =>
    rw [matchesBits]
    split
    · rfl
    next h => simpa using ih _ (and_sub_one_lt h)

def FCtx.matchesMask (G₁ G₂ : @& FCtx) (d : Nat) (m : UInt64) : Bool :=
  withPtrEq G₁ G₂ (fun _ =>
    if m >>> 63 != 0 then G₁ == G₂
    else matchesBits G₁ G₂ (m >>> d.toUInt64)) fun h => by
      simp [h, matchesBits_self]

theorem FCtx.bound_of_matchesBits {G₁ G₂ : FCtx} {m : UInt64} {j : Nat}
    (hm : matchesBits G₁ G₂ m) (hj : m.toNat.testBit j) : G₁.bound j = G₂.bound j := by
  induction m using (measure UInt64.toNat).wf.induction with
  | h m ih =>
    rw [matchesBits] at hm
    split at hm
    · next h => simp [h] at hj
    next h =>
      split at hm
      · next he => exact bound_bit ((matchesBound_iff ..).mp he) hj (ih _ (and_sub_one_lt h) hm)
      contradiction

theorem FCtx.bound_of_matchesMask {G₁ G₂ : FCtx} {d j : Nat} {m : UInt64}
    (hm : matchesMask G₁ G₂ d m) (hj : InMask (d + j) m) :
    G₁.bound j = G₂.bound j := by
  simp only [matchesMask, withPtrEq, bne_iff_ne] at hm
  split at hm
  · rw [eq_of_beq hm]
  next h =>
    have ⟨hl, hb⟩ := Or.resolve_right hj fun he => h (InMask.high he)
    apply bound_of_matchesBits hm
    rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hb

def FCtx.Agrees (G₁ G₂ : FCtx) (u : Info) : Prop :=
  ∀ j, j < u.loose → InMask j u.looseMask → G₁.bound j = G₂.bound j

namespace FCtx.Agrees

variable {G₁ G₂ : FCtx} {u : Info}

theorem symm (h : Agrees G₁ G₂ u) : Agrees G₂ G₁ u :=
  fun j hl hj => (h j hl hj).symm

theorem closed (h : u.loose = 0) : Agrees G₁ G₂ u := by
  intro j hl
  omega

theorem of_matchesMask (h : matchesMask G₁ G₂ 0 u.looseMask) : Agrees G₁ G₂ u :=
  fun _ _ hj => bound_of_matchesMask h (by simpa using hj)

end FCtx.Agrees

end Metalean.Checker.Fast
