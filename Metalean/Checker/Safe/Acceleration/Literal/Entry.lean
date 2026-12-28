/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Typing
public import Metalean.Checker.Safe.Infer
public import Metalean.Control.Guard

@[expose] public section

namespace Metalean.Checker.Safe.Literal

variable {ζ : Sigs} {E : Env ζ}
  (ηNat : Head ζ (.inductive Nat.sig))
  (ηList : Head ζ (.inductive List.sig))
  (ηOfNat : Head ζ (.const .def 0))

def numeral {ℓ n : Nat} : Nat → Expr ζ ℓ n
  | 0 => .zero ηNat
  | k + 1 => .ctor ηNat 0 1 ![] ![] nofun ![] (fun _ => numeral k)

theorem numeral_eq {ℓ n : Nat} (k : Nat) :
    (numeral ηNat k : Expr ζ ℓ n) = Expr.natLit ηNat k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [numeral, Expr.natLit, ← ih]
    unfold Expr.succ
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl

abbrev LiteralEntry (E : Env ζ) :=
  {entry : Entry ζ (.const .def 0) // E ⊢ entry entry}

def natEntry (k : Nat) : LiteralEntry E :=
  have h : E[.nil] ⊢ (numeral ηNat k : Expr ζ 0 0) : Expr.nat ηNat := by
    rw [numeral_eq]
    exact Expr.natLit_typed ηNat k
  ⟨.def _ _, .def h.regular h⟩

def payload {α : Type} (t : Expr ζ 0 0) (code : α → Nat) : List α → Expr ζ 0 0
  | [] => .listNil ηList .zero t
  | x :: xs => .listCons ηList .zero t (.op₁ ηOfNat (numeral ηNat (code x))) (payload t code xs)

variable (hE : E ⊢ ok)

def wrap {t : Expr ζ 0 0} (xs : Expr ζ 0 0) (h : E[.nil] ⊢ xs : t)
    (body : Expr ζ 0 1) : Option {e : LiteralEntry E // e.val.defValue = body.inst xs} := do
  let .isTrue B hb := infer hE (.snoc .nil h.regular) body | none
  have hv := hb.substitution_congr (.extend .id h.regular (by simpa using h))
  pure ⟨⟨.def (B.inst xs) (body.inst xs), .def hv.regular hv⟩, rfl⟩

def stringEntry (ηChar : Head ζ (.inductive Char.sig))
    (ηOfList : Head ζ (.const .def 0)) (string : Expr ζ 0 0) (s : String) :
    Option (LiteralEntry E) := do
  let ⟨hl⟩ ← guardProof ((E.get ηList).block = List.block)
  let ⟨hc⟩ ← guardProof ((E.get ηChar).block.level = .succ .zero)
  let .isTrue _ hn := checkValue (ℓ := 0) hE .nil (.const ηOfNat ![])
    (.forallE (.nat ηNat) (.char ηChar)) | none
  have he : ∀ cs, payload ηNat ηList ηOfNat (.char ηChar) Char.toNat cs =
      Expr.charList ηNat ηList ηChar ηOfNat cs := by
    intro cs
    induction cs <;> simp [payload, Expr.charList, numeral_eq, Expr.op₁, Expr.charOfNat, *]
  let .isTrue t ht := infer (ℓ := 0) hE .nil (.const ηOfList ![]) | none
  let ⟨h⟩ ← guardProof (t = .forallE (.list ηList .zero (.char ηChar)) string.wk)
  let xs := payload ηNat ηList ηOfNat (.char ηChar) Char.toNat s.toList
  have hx : E[.nil] ⊢ xs : .list ηList .zero (.char ηChar) := by
    rw [show xs = _ from he s.toList]
    exact Expr.charList_typed hl hc hn.2 s.toList
  have hs : E[.nil] ⊢ .stringOfList ηOfList xs : string := by
    subst t
    simpa using ht.app hx
  return ⟨.def string (.stringOfList ηOfList xs), .def hs.regular hs⟩

def byteArrayEntry (ηUInt8 : Head ζ (.inductive .singleField))
    (ηArray : Head ζ (.inductive Array.sig)) (ηByteArray : Head ζ (.inductive .singleField))
    (bs : ByteArray) : Option {e : LiteralEntry E // e.val.defValue =
      Expr.byteArrayLit ηNat ηList ηUInt8 ηOfNat ηArray ηByteArray bs} := do
  let ⟨hl⟩ ← guardProof ((E.get ηList).block = List.block)
  let ⟨hu⟩ ← guardProof ((E.get ηUInt8).block.level = .succ .zero)
  let .isTrue _ hn := checkValue (ℓ := 0) hE .nil (.const ηOfNat ![])
    (.forallE (.nat ηNat) (.uint8 ηUInt8)) | none
  have he : ∀ xs, payload ηNat ηList ηOfNat (.uint8 ηUInt8) UInt8.toNat xs =
      Expr.byteList ηNat ηList ηUInt8 ηOfNat xs := by
    intro xs
    induction xs <;> simp [payload, Expr.byteList, numeral_eq, *]
  let ⟨e, hv⟩ ← wrap hE (t := .list ηList .zero (.uint8 ηUInt8))
    (payload ηNat ηList ηOfNat (.uint8 ηUInt8) UInt8.toNat bs.data.toList)
    (by rw [he]; exact Expr.byteList_typed hl hu hn.2 bs.data.toList)
    (.byteArrayMk ηUInt8 ηArray ηByteArray (.var 0))
  return ⟨e, by rw [hv, he]; simp [Expr.inst, Expr.byteArrayLit, Subst.extend, Fin.snoc]⟩

end Metalean.Checker.Safe.Literal
