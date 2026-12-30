/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

private theorem Nat.trailingZeros_succ_of_testBit {n i : Nat} (ha : (n + 1).testBit i)
    (hb : n.testBit i = false) : (n + 1).trailingZeros = i := by
  induction i generalizing n with
  | zero => exact Nat.trailingZeros_eq_of_testBit ha fun _ h => by omega
  | succ i ih =>
    rw [Nat.testBit_succ] at ha hb
    have hd : (n + 1) / 2 ≠ n / 2 := by
      intro h
      rw [h, hb] at ha
      contradiction
    rw [Nat.trailingZeros_def, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show (n + 1) / 2 = n / 2 + 1 by omega] at ha ⊢
    exact congrArg Nat.succ (ih ha hb)

private theorem Nat.trailingZeros_eq_of_sub {n i : Nat}
    (hi : n.testBit i) (hr : (n - 1).testBit i = false) : n.trailingZeros = i := by
  cases n with
  | zero => simp at hi
  | succ n => exact Nat.trailingZeros_succ_of_testBit hi hr

namespace UInt64

@[inline] def trailingZeros (m : UInt64) : Nat :=
  index (m &&& (0 - m))
where
  @[inline] index (x : UInt64) : Nat :=
    let t := #[0, 1, 48, 2, 57, 49, 28, 3, 61, 58, 50, 42, 38, 29, 17, 4,
        62, 55, 59, 36, 53, 51, 43, 22, 45, 39, 33, 30, 24, 18, 12, 5,
        63, 47, 56, 27, 60, 41, 37, 16, 54, 35, 52, 21, 44, 32, 23, 11,
        46, 26, 40, 15, 34, 20, 31, 10, 25, 14, 19, 9, 13, 8, 7, 6]
    let i := ((x * 0x03f79d71b4cb0a89) >>> 58).toNat
    have hi : i < t.size := by
      change i < 64
      unfold i
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (UInt64.toNat_lt _)
    t[i]

private theorem index_two_pow (i : Fin 64) : trailingZeros.index (ofNat (2 ^ i.val)) = i.val :=
  (by decide : ∀ j : Fin 64, trailingZeros.index (ofNat (2 ^ j.val)) = j.val) i

private theorem bit_and_neg (m : UInt64) (hn : m.toNat ≠ 0) (j : Nat) :
    (m &&& (0 - m)).toNat.testBit j = (m.toNat.testBit j && !(m.toNat - 1).testBit j) := by
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_sub]
  have hs := m.toNat_lt
  have he : (2 ^ 64 - m.toNat + (0 : UInt64).toNat) % 2 ^ 64 =
      2 ^ 64 - (m.toNat - 1 + 1) := by
    change (2 ^ 64 - m.toNat + 0) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [he, Nat.testBit_two_pow_sub_succ (by omega)]
  cases hj : m.toNat.testBit j with
  | false => rfl
  | true =>
    have h := Nat.ge_two_pow_of_testBit hj
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt h hs)
    simp [hlt]

theorem trailingZeros_eq (m : UInt64) : m.trailingZeros = m.toNat.trailingZeros := by
  by_cases hn : m.toNat = 0
  · have : m = 0 := UInt64.toNat_inj.mp hn
    subst m
    decide
  have existsBit : ∃ i, m.toNat.testBit i ∧ (m.toNat - 1).testBit i = false := by
    apply Classical.byContradiction
    intro h
    have he : m.toNat &&& (m.toNat - 1) = m.toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      cases hi : m.toNat.testBit i with
      | false => rfl
      | true =>
        cases ht : (m.toNat - 1).testBit i
        · exact (h ⟨i, hi, ht⟩).elim
        rfl
    have hle : m.toNat &&& (m.toNat - 1) ≤ m.toNat - 1 := Nat.and_le_right
    omega
  have ⟨i, hi, hr⟩ := existsBit
  have hd := Nat.trailingZeros_eq_of_sub hi hr
  have hlt := Nat.lt_of_le_of_lt (Nat.ge_two_pow_of_testBit hi) m.toNat_lt
  have hm : m &&& (0 - m) = ofNat (2 ^ i) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [bit_and_neg m hn, Nat.testBit_two_pow]
    by_cases hj : i = j
    · subst j
      simp [hi, hr]
    have h : ¬(m.toNat.testBit j = true ∧ (m.toNat - 1).testBit j = false) :=
      fun ⟨h, ht⟩ => hj (hd.symm.trans (Nat.trailingZeros_eq_of_sub h ht))
    simpa [hj] using h
  rw [trailingZeros, hm, hd]
  exact index_two_pow ⟨i, (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt⟩

theorem trailingZeros_eq_of_testBit {m : UInt64} {i : Nat} (hi : m.toNat.testBit i)
    (hm : (m &&& (m - 1)).toNat.testBit i = false) : m.trailingZeros = i := by
  have hn : m.toNat ≠ 0 := by
    intro he
    simp [he] at hi
  have h : 1 ≤ m := UInt64.le_iff_toNat_le.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ h, Nat.testBit_and, hi, Bool.true_and] at hm
  rw [trailingZeros_eq]
  exact Nat.trailingZeros_eq_of_sub hi hm

end UInt64
