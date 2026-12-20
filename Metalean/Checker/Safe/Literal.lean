/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.LiteralTyping
public import Metalean.Checker.Safe.Infer
public import Metalean.Control.Guard

@[expose] public section

namespace Metalean.Checker.Safe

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
  {entry : Entry ζ (.const .def 0) // EntryWF E entry}

def natEntry (k : Nat) : LiteralEntry E :=
  have h : E[.nil] ⊢ (numeral ηNat k : Expr ζ 0 0) : Expr.nat ηNat := by
    rw [numeral_eq]
    exact Expr.natLit_typed ηNat k
  ⟨.def _ _, .def h.regular h⟩

def payload {α : Type} (t : Expr ζ 0 0) (code : α → Nat) : List α → Expr ζ 0 0
  | [] => .listNil ηList .zero t
  | x :: xs => .listCons ηList .zero t (.op₁ ηOfNat (numeral ηNat (code x))) (payload t code xs)

def ofNatTyped (hE : EnvWF E) (t : Expr ζ 0 1) :
    Option (PLift (E[.nil] ⊢ (.const ηOfNat ![]) : .forallE (.nat ηNat) t)) := do
  let A := Expr.forallE (.nat ηNat) t
  let .isTrue u h := checkIsType hE .nil A | none
  let .isTrue hv := checkAgainst hE .nil (.const ηOfNat ![]) A ⟨u, h⟩ | none
  pure ⟨hv⟩

def wrap (hE : EnvWF E) {t : Expr ζ 0 0} (xs : Expr ζ 0 0) (h : E[.nil] ⊢ xs : t)
    (body : Expr ζ 0 1) : Option (LiteralEntry E) := do
  let .isTrue B hb := infer hE (.snoc .nil h.regular) body | none
  have hv := hb.inst_congr h
  pure ⟨.def (B.inst xs) (body.inst xs), .def hv.regular hv⟩

def stringEntry (hE : EnvWF E) (ηChar : Head ζ (.inductive Char.sig))
    (ηOfList : Head ζ (.const .def 0)) (s : String) : Option (LiteralEntry E) := do
  let ⟨hl⟩ ← guardProof ((E.get ηList).block = List.block)
  let ⟨hc⟩ ← guardProof ((E.get ηChar).block.level = .succ .zero)
  let ⟨hn⟩ ← ofNatTyped ηNat ηOfNat hE (.char ηChar)
  have he : ∀ cs, payload ηNat ηList ηOfNat (.char ηChar) Char.toNat cs =
      Expr.charList ηNat ηList ηChar ηOfNat cs := by
    intro cs
    induction cs <;> simp [payload, Expr.charList, numeral_eq, Expr.op₁, Expr.charOfNat, *]
  wrap hE (t := .list ηList .zero (.char ηChar))
    (payload ηNat ηList ηOfNat (.char ηChar) Char.toNat s.toList)
    (by rw [he]; exact Expr.charList_typed hl hc hn s.toList)
    (.stringOfList ηOfList (.var 0))

def byteArrayEntry (hE : EnvWF E) (ηUInt8 : Head ζ (.inductive .singleField))
    (ηArray : Head ζ (.inductive Array.sig)) (ηByteArray : Head ζ (.inductive .singleField))
    (bs : ByteArray) : Option (LiteralEntry E) := do
  let ⟨hl⟩ ← guardProof ((E.get ηList).block = List.block)
  let ⟨hu⟩ ← guardProof ((E.get ηUInt8).block.level = .succ .zero)
  let ⟨hn⟩ ← ofNatTyped ηNat ηOfNat hE (.uint8 ηUInt8)
  have he : ∀ xs, payload ηNat ηList ηOfNat (.uint8 ηUInt8) UInt8.toNat xs =
      Expr.byteList ηNat ηList ηUInt8 ηOfNat xs := by
    intro xs
    induction xs <;> simp [payload, Expr.byteList, numeral_eq, *]
  wrap hE (t := .list ηList .zero (.uint8 ηUInt8))
    (payload ηNat ηList ηOfNat (.uint8 ηUInt8) UInt8.toNat bs.data.toList)
    (by rw [he]; exact Expr.byteList_typed hl hu hn bs.data.toList)
    (.byteArrayMk ηUInt8 ηArray ηByteArray (.var 0))

end Metalean.Checker.Safe
