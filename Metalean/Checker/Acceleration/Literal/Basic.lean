/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

protected abbrev Nat.zero.sig : CtorSig where
  nfields := 0
  nposFields := 0

protected abbrev Nat.succ.sig : CtorSig where
  nfields := 0
  nposFields := 1

protected abbrev Nat.sig : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => Nat.zero.sig
    | 1 => Nat.succ.sig
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _
    | 0 => ![]
    | 1 => ![.leaf 0]

protected abbrev List.nil.sig : CtorSig where
  nfields := 0
  nposFields := 0

protected abbrev List.cons.sig : CtorSig where
  nfields := 0
  nposFields := 2

protected abbrev List.sig : IndSig where
  nlevels := 1
  nparams := 0
  nnestables := 1
  arity _ := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => List.nil.sig
    | 1 => List.cons.sig
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _
    | 0 => ![]
    | 1 => ![.input 0, .leaf 0]

protected abbrev Bool.false.sig : CtorSig where
  nfields := 0
  nposFields := 0

protected abbrev Bool.true.sig : CtorSig where
  nfields := 0
  nposFields := 0

protected abbrev Bool.sig : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 2
  ctors _
    | 0 => Bool.false.sig
    | 1 => Bool.true.sig
  isImpredicative := false
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _
    | 0 => ![]
    | 1 => ![]

protected abbrev Char.mk.sig : CtorSig where
  nfields := 2
  nposFields := 0

protected abbrev Char.sig : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _
    | 0 => Char.mk.sig
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _
    | 0 => ![]

abbrev IndSig.singleField : IndSig where
  nlevels := 0
  nparams := 0
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ⟨1, 0⟩
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _ _ := ![]

protected abbrev Array.sig : IndSig where
  nlevels := 1
  nparams := 0
  nnestables := 1
  arity _ := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ⟨0, 1⟩
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _ _ _ := .nested List.sig.toIndArity List.sig.fields 0 ![.input 0]

namespace Expr

variable {ζ ζ₂ : Sigs} {ℓ n : Nat}
  (ηNat : Head ζ (.inductive Nat.sig))
  (ηBool : Head ζ (.inductive Bool.sig))
  (ηList : Head ζ (.inductive List.sig))
  (ηChar : Head ζ (.inductive Char.sig))
  (ηUInt8 : Head ζ (.inductive .singleField))
  (ηOfNat : Head ζ (.const .def 0))
  (ηArray : Head ζ (.inductive Array.sig))
  (ηByteArray : Head ζ (.inductive .singleField))
  (ηOfList : Head ζ (.const .def 0))
  {kind : ConstKind}
  (η : Head ζ (.const kind 0))

abbrev nat : Expr ζ ℓ n := ind ηNat 0 ![] ![] nofun ![]
local notation "ℕ" => nat ηNat
abbrev zero : Expr ζ ℓ n := .ctor ηNat 0 0 ![] ![] nofun ![] ![]
abbrev succ (e : Expr ζ ℓ n) : Expr ζ ℓ n := .ctor ηNat 0 1 ![] ![] nofun ![] ![e]
abbrev natToNat : Expr ζ ℓ n := .forallE ℕ ℕ
abbrev natToNatToNat : Expr ζ ℓ n := .forallE ℕ (natToNat ηNat)

@[simp] def natLit : Nat → Expr ζ ℓ n
  | 0 => zero ηNat
  | k + 1 => succ ηNat (natLit k)

abbrev bool : Expr ζ ℓ n := ind ηBool 0 ![] ![] nofun ![]
local notation "𝔹" => bool ηBool
abbrev boolFalse : Expr ζ ℓ n := .ctor ηBool 0 0 ![] ![] nofun ![] ![]
abbrev boolTrue : Expr ζ ℓ n := .ctor ηBool 0 1 ![] ![] nofun ![] ![]

def boolLit : Bool → Expr ζ ℓ n
  | false => boolFalse ηBool
  | true => boolTrue ηBool

abbrev op₁ (e : Expr ζ ℓ n) : Expr ζ ℓ n := Expr.const η ![] |>.app e
abbrev op₂ (e₁ e₂ : Expr ζ ℓ n) : Expr ζ ℓ n := .appList (.const η ![]) [e₁, e₂]

abbrev list (u : Level ℓ) (α : Expr ζ ℓ n) : Expr ζ ℓ n := ind ηList 0 ![u] ![] ![α] ![]
abbrev listNil (u : Level ℓ) (α : Expr ζ ℓ n) : Expr ζ ℓ n := .ctor ηList 0 0 ![u] ![] ![α] ![] ![]
abbrev listCons (u : Level ℓ) (α h t : Expr ζ ℓ n) : Expr ζ ℓ n :=
    .ctor ηList 0 1 ![u] ![] ![α] ![] ![h, t]

abbrev char : Expr ζ ℓ n := ind ηChar 0 ![] ![] nofun ![]

abbrev charOfNat (e : Expr ζ ℓ n) : Expr ζ ℓ n := Expr.const η ![] |>.app e
abbrev stringOfList (e : Expr ζ ℓ n) : Expr ζ ℓ n := Expr.const η ![] |>.app e

def charList : List Char → Expr ζ ℓ n
  | [] => listNil ηList .zero (char ηChar)
  | c :: cs =>
    listCons ηList .zero (char ηChar)
      (charOfNat ηOfNat (natLit ηNat c.toNat)) (charList cs)

abbrev strLit (str : String) : Expr ζ ℓ n :=
  stringOfList ηOfList (charList ηNat ηList ηChar ηOfNat str.toList)

abbrev uint8 : Expr ζ ℓ n := ind ηUInt8 0 ![] ![] nofun ![]

def byteList : List UInt8 → Expr ζ ℓ n
  | [] => listNil ηList .zero (uint8 ηUInt8)
  | b :: bs =>
    listCons ηList .zero (uint8 ηUInt8)
      (op₁ ηOfNat (natLit ηNat b.toNat)) (byteList bs)

abbrev byteArray : Expr ζ ℓ n := ind ηByteArray 0 ![] ![] nofun ![]

def byteArrayMk (bs : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor ηByteArray 0 0 ![] ![] nofun
    ![.ctor ηArray 0 0 ![.zero] ![] ![uint8 ηUInt8] ![] ![bs]] ![]

abbrev byteArrayLit (bs : ByteArray) : Expr ζ ℓ n :=
  byteArrayMk ηUInt8 ηArray ηByteArray (byteList ηNat ηList ηUInt8 ηOfNat bs.data.toList)

variable {ηNat ηBool ηList ηChar ηUInt8 ηOfNat ηArray ηByteArray η}

@[simp] theorem boolLit_instL {ℓ' : Nat} (σ : Param ℓ → Level ℓ') (b : Bool) :
    (boolLit ηBool b : Expr ζ ℓ n){σ} = boolLit ηBool b := by
  cases b <;> simp! [funext_iff]

@[simp] theorem boolLit_map (pre : ζ ≤ ζ₂) (b : Bool) :
    (boolLit ηBool b : Expr ζ ℓ n).map pre = boolLit (ηBool.map pre) b := by
  cases b <;> simp! [funext_iff]

theorem charListLevels :
    (![.zero] : Fin 1 → Level ℓ) = (⟦(![.zero] : Fin 1 → RawLevel ℓ) ·⟧) :=
  funext (Fin.cases rfl nofun)

theorem charList_nil :
    (charList ηNat ηList ηChar ηOfNat [] : Expr ζ ℓ n) =
      .ctor ηList 0 0 (⟦(![.zero] : Fin 1 → RawLevel ℓ) ·⟧) ![] ![char ηChar] ![] ![] :=
  congr(.ctor ηList 0 0 $charListLevels ![] ![char ηChar] ![] ![])

theorem charList_cons (c : Char) (cs : List Char) :
    (charList ηNat ηList ηChar ηOfNat (c :: cs) : Expr ζ ℓ n) =
      .ctor ηList 0 1 (⟦(![.zero] : Fin 1 → RawLevel ℓ) ·⟧) ![] ![char ηChar] ![]
        ![charOfNat ηOfNat (natLit ηNat c.toNat), charList ηNat ηList ηChar ηOfNat cs] :=
  congr(.ctor ηList 0 1 $charListLevels ![] ![char ηChar] ![]
    ![charOfNat ηOfNat (natLit ηNat c.toNat), charList ηNat ηList ηChar ηOfNat cs])

@[simp, subst_simps]
theorem natLit_subst {m : Nat} (σ : Subst ζ ℓ m n) (η : Head ζ (.inductive Nat.sig))
    (num : Nat) :
    (natLit η num).subst σ = natLit η num := by
  induction num <;> simp_all [funext_iff]

@[simp↓] theorem char_subst {m : Nat} (σ : Subst ζ ℓ m n) (η : Head ζ (.inductive Char.sig)) :
    (char η).subst σ = char η := by
  simp [funext_iff]

@[simp, subst_simps] theorem charList_subst {m : Nat} (σ : Subst ζ ℓ m n)
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat : Head ζ (.const .def 0))
    (cs : List Char) :
    (charList ηNat ηList ηChar ηOfNat cs).subst σ = charList ηNat ηList ηChar ηOfNat cs := by
  induction cs <;> simp_all! [funext_iff]

@[simp, instL_simps] theorem natLit_instL {ℓ' : Nat} (σ : Param ℓ → Level ℓ')
    (η : Head ζ (.inductive Nat.sig)) (num : Nat) :
    (natLit η num : Expr ζ ℓ n){σ} = natLit η num := by
  induction num <;> simp_all [funext_iff]

@[simp, instL_simps] theorem charList_instL {ℓ' : Nat} (σ : Param ℓ → Level ℓ')
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat : Head ζ (.const .def 0))
    (cs : List Char) :
    (charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ n){σ} =
      charList ηNat ηList ηChar ηOfNat cs := by
  induction cs <;> simp_all! [funext_iff]

@[simp, map_simps] theorem natLit_map {ζ₂ : Sigs} (pre : ζ ≤ ζ₂) (η : Head ζ (.inductive Nat.sig))
    (num : Nat) :
    (natLit η num : Expr ζ ℓ n).map pre = natLit (η.map pre) num := by
  induction num <;> simp_all [funext_iff]

@[simp, map_simps] theorem charList_map {ζ₂ : Sigs} (pre : ζ ≤ ζ₂)
    (ηNat : Head ζ (.inductive Nat.sig)) (ηList : Head ζ (.inductive List.sig))
    (ηChar : Head ζ (.inductive Char.sig)) (ηOfNat : Head ζ (.const .def 0))
    (cs : List Char) :
    (charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ n).map pre =
      charList (ηNat.map pre) (ηList.map pre) (ηChar.map pre) (ηOfNat.map pre) cs := by
  induction cs <;> simp_all! [funext_iff]

@[simp] theorem boolLit_rename {m : Nat} (ρ : Ren n m) (b : Bool) :
    (boolLit ηBool b : Expr ζ ℓ n).rename ρ = boolLit ηBool b := by
  cases b <;> simp! [funext_iff]

@[simp] theorem natLit_rename {m : Nat} (ρ : Ren n m) (num : Nat) :
    (natLit ηNat num : Expr ζ ℓ n).rename ρ = natLit ηNat num := by
  induction num <;> simp_all [funext_iff]

@[simp] theorem charList_rename {m : Nat} (ρ : Ren n m) (cs : List Char) :
    (charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ n).rename ρ =
      charList ηNat ηList ηChar ηOfNat cs := by
  induction cs <;> simp_all! [funext_iff]

@[simp↓] theorem uint8_subst {m : Nat} (σ : Subst ζ ℓ m n) :
    (uint8 ηUInt8).subst σ = uint8 ηUInt8 := by
  simp [funext_iff]

@[simp, subst_simps] theorem byteList_subst {m : Nat} (σ : Subst ζ ℓ m n) (bs : List UInt8) :
    (byteList ηNat ηList ηUInt8 ηOfNat bs).subst σ = byteList ηNat ηList ηUInt8 ηOfNat bs := by
  induction bs <;> simp_all! [funext_iff]

@[simp, instL_simps] theorem byteList_instL {ℓ' : Nat} (σ : Param ℓ → Level ℓ') (bs : List UInt8) :
    (byteList ηNat ηList ηUInt8 ηOfNat bs : Expr ζ ℓ n){σ} =
      byteList ηNat ηList ηUInt8 ηOfNat bs := by
  induction bs <;> simp_all! [funext_iff]

@[simp, map_simps] theorem byteList_map (pre : ζ ≤ ζ₂) (bs : List UInt8) :
    (byteList ηNat ηList ηUInt8 ηOfNat bs : Expr ζ ℓ n).map pre =
      byteList (ηNat.map pre) (ηList.map pre) (ηUInt8.map pre) (ηOfNat.map pre) bs := by
  induction bs <;> simp_all! [funext_iff]

@[simp, subst_simps] theorem byteArrayMk_subst {m : Nat} (σ : Subst ζ ℓ m n) (bs : Expr ζ ℓ m) :
    (byteArrayMk ηUInt8 ηArray ηByteArray bs).subst σ =
      byteArrayMk ηUInt8 ηArray ηByteArray (bs.subst σ) := by
  simp [byteArrayMk, funext_iff]

@[simp, instL_simps]
theorem byteArrayMk_instL {ℓ' : Nat} (σ : Param ℓ → Level ℓ') (bs : Expr ζ ℓ n) :
    (byteArrayMk ηUInt8 ηArray ηByteArray bs){σ} =
      byteArrayMk ηUInt8 ηArray ηByteArray bs{σ} := by
  simp [byteArrayMk, funext_iff]

@[simp, map_simps] theorem byteArrayMk_map (pre : ζ ≤ ζ₂) (bs : Expr ζ ℓ n) :
    (byteArrayMk ηUInt8 ηArray ηByteArray bs).map pre =
      byteArrayMk (ηUInt8.map pre) (ηArray.map pre) (ηByteArray.map pre) (bs.map pre) := by
  simp [byteArrayMk, funext_iff]

@[simp] theorem nat_wkClosed : (ℕ : Expr ζ ℓ 0).wkClosed = (ℕ : Expr ζ ℓ n) :=
  wkClosed_of_rename (f := fun _ => ℕ) (fun _ => by simp [funext_iff]) n

@[simp] theorem bool_wkClosed : (𝔹 : Expr ζ ℓ 0).wkClosed = (𝔹 : Expr ζ ℓ n) :=
  wkClosed_of_rename (f := fun _ => 𝔹) (fun _ => by simp [funext_iff]) n

@[simp] theorem boolLit_wkClosed (b : Bool) :
    (boolLit ηBool b : Expr ζ ℓ 0).wkClosed (n := n) = boolLit ηBool b :=
  wkClosed_of_rename (boolLit_rename · b) n

@[simp] theorem natLit_wkClosed (num : Nat) :
    (natLit ηNat num : Expr ζ ℓ 0).wkClosed (n := n) = natLit ηNat num :=
  wkClosed_of_rename (natLit_rename · num) n

end Expr

end Metalean
