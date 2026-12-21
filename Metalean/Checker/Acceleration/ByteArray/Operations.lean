/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Division

@[expose] public section

namespace Metalean.Checker.Acceleration.ByteArray

def getAsNat (bs : ByteArray) (i : Nat) : Nat :=
  if h : i < bs.size then bs[i].toNat else 0

structure Code (ζ : Sigs) where
  nat : Head ζ (.inductive Nat.sig)
  list : Head ζ (.inductive List.sig)
  byte : Head ζ (.inductive .singleField)
  ofNat : Head ζ (.const .def 0)
  array : Head ζ (.inductive Array.sig)
  bytes : Head ζ (.inductive .singleField)

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {n : Nat}

namespace Code

def resolve (nat : Head ζ (.inductive Nat.sig))
    (find : (sig : Sig) → Lean.Name → Option (Head ζ sig)) : Option (Code ζ) := do
  pure ⟨nat, ← find _ ``List, ← find _ ``UInt8, ← find _ ``UInt8.ofNat, ← find _ ``Array,
    ← find _ ``ByteArray⟩

variable (C : Code ζ)

def map (p : Sigs.Prefix ζ ζ') : Code ζ' :=
  ⟨C.nat.map p, C.list.map p, C.byte.map p, C.ofNat.map p, C.array.map p, C.bytes.map p⟩

abbrev lit (bs : ByteArray) : Expr ζ 0 0 :=
  .byteArrayLit C.nat C.list C.byte C.ofNat C.array C.bytes bs

local notation "ℕ" => Expr.nat C.nat
local notation "N" => Expr.natLit C.nat
local notation "S" => Expr.succ C.nat
local notation "Z" => Expr.zero C.nat
local notation "U" => Expr.uint8 C.byte
local notation "L" => Expr.list C.list Level.zero U
local notation "M" => Expr.byteArrayMk C.byte C.array C.bytes
local notation "B" => Expr.byteList C.nat C.list C.byte C.ofNat

attribute [local simp↓] Nat.nat_subst Nat.succ_subst Nat.zero_subst Expr.byteArrayMk_subst
  Expr.byteList_subst

def cons (b bs : Expr ζ 0 n) := Expr.listCons C.list .zero U (.op₁ C.ofNat b) bs

@[local simp↓] theorem cons_subst {k : Nat} (σ : Subst ζ 0 n k) (b bs : Expr ζ 0 n) :
    (C.cons b bs).subst σ = C.cons (b.subst σ) (bs.subst σ) := by
  simp [cons, Expr.listCons, funext_iff, Fin.forall_fin_succ]

@[local simp↓] theorem list_subst {k : Nat} (σ : Subst ζ 0 n k) :
    (L).subst σ = L := by simp [Expr.list, funext_iff]

variable {m : Type → Type} [Monad m] [∀ α, OrElse (m α)] (check : Rule.Check E m)

def verifyList : m (PLift (∀ bs : List UInt8, E[(#t[] : Ctx ζ 0 0 0)] ⊢ B bs : L)) := do
  let ⟨hz⟩ ← Rule.checkIn check #t[] (B []) (B []) L
  let ⟨hc⟩ ← Rule.checkIn check #t[ℕ, L]
    (C.cons (.var 0) (.var 1)) (C.cons (.var 0) (.var 1)) L
  return ⟨by
    intro bs
    induction bs with
    | nil => exact hz.defeq
    | cons b bs ih =>
      have hb := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat b.toNat
      rule_have h := hc using hb, ih
      exact h⟩

variable (op : Head ζ (.const .def 0))

abbrev Size (E : Env ζ) :=
  ∀ bs : ByteArray, E[#t[]] ⊢ .op₁ op (C.lit bs) ≡ N bs.size : ℕ

abbrev Get (E : Env ζ) :=
  ∀ (bs : ByteArray) (i : Nat), E[#t[]] ⊢ .op₂ op (C.lit bs) (N i) ≡ N (getAsNat bs i) : ℕ

def verifySize : m (PLift (C.Size op E)) := do
  let ⟨hl⟩ ← C.verifyList check
  let ⟨hz⟩ ← Rule.checkIn check #t[] (.op₁ op (M (B []))) Z ℕ
  let ⟨hc⟩ ← Rule.checkIn check #t[ℕ, L]
    (.op₁ op (M (C.cons (.var 0) (.var 1)))) (S (.op₁ op (M (.var 1)))) ℕ
  return ⟨by
    have h (bs : List UInt8) : E[(#t[] : Ctx ζ 0 0 0)] ⊢ .op₁ op (M (B bs)) ≡ N bs.length : ℕ := by
      induction bs with
      | nil => exact hz.defeq
      | cons b bs ih =>
        have hb := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat b.toNat
        rule_have c := hc using hb, hl bs
        exact c.trans (Nat.succ_congr ih)
    intro bs
    simpa [lit, Expr.byteArrayLit] using h bs.data.toList⟩

attribute [-simp] Expr.natLit in
def verifyGet (rem pow : Head ζ (.const .def 0)) (hm : Nat.Division.Correct E C.nat rem Nat.mod)
    (hp : Nat.Division.Correct E C.nat pow Nat.pow) :
    m (PLift (C.Get op E)) := do
  let ⟨hl⟩ ← C.verifyList check
  let ⟨hn⟩ ← Rule.checkIn check #t[ℕ] (.op₂ op (M (B [])) (.var 0)) Z ℕ
  let ⟨hz⟩ ← Rule.checkIn check #t[ℕ, L]
    (.op₂ op (M (C.cons (.var 0) (.var 1))) Z) (.op₂ rem (.var 0) (.op₂ pow (N 2) (N 8))) ℕ
  let ⟨hc⟩ ← Rule.checkIn check #t[ℕ, ℕ]
    (.op₂ rem (.var 0) (.var 1)) (.op₂ rem (.var 0) (.var 1)) ℕ
  let ⟨hs⟩ ← Rule.checkIn check #t[ℕ, L, ℕ]
    (.op₂ op (M (C.cons (.var 0) (.var 1))) (S (.var 2))) (.op₂ op (M (.var 1)) (.var 2)) ℕ
  return ⟨by
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat i
    have h (bs : List UInt8) (i : Nat) :
        E[(#t[] : Ctx ζ 0 0 0)] ⊢ .op₂ op (M (B bs)) (N i) ≡ N (ByteArray.getAsNat!.go bs i) : ℕ := by
      induction bs generalizing i with
      | nil =>
        rule_have n := hn using hN i
        exact n
      | cons b bs ih =>
        cases i with
        | zero =>
          rule_have z := hz using hN b.toNat, hl bs
          rule_have c := hc using hN b.toNat, hp 2 8
          have e := hm b.toNat 256
          rw [show Nat.mod b.toNat 256 = b.toNat from Nat.mod_eq_of_lt b.toNat_lt] at e
          exact z.trans (c.trans e)
        | succ i =>
          rule_have s := hs using hN b.toNat, hl bs, hN i
          exact s.trans (ih i)
    intro bs i
    rw [show getAsNat bs i = bs.getAsNat! i from ByteArray.getAsNat!_eq.symm]
    exact h bs.data.toList i⟩

end Code

end Metalean.Checker.Acceleration.ByteArray
