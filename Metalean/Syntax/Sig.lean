/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Monotone.Defs
public import Metalean.Data.Fin

import Metalean.Meta.DeriveDecEq

@[expose] public section

namespace Metalean

inductive ConstKind where
  | «axiom»
  | «opaque»
  | «def»
deriving DecidableEq, Repr

/--
This is the "shape" of a constructor, consisting of only numeric data.
It tells you in what ways you can legally index into it
-/
structure CtorSig where
  nfields : Nat
  nposFields : Nat
deriving DecidableEq

abbrev CtorSig.Field (σ : CtorSig) := Fin σ.nfields ⊕ Fin σ.nposFields

def CtorSig.Field.index {σ : CtorSig} : σ.Field → Nat
  | .inl i => i.val
  | .inr j => σ.nfields + j.val

theorem CtorSig.Field.index_injective {σ : CtorSig} : Function.Injective (index (σ := σ)) := by
  intro f g
  cases f <;> cases g <;> simp [index, Fin.ext_iff] <;> omega

def CtorSig.field? (σ : CtorSig) (idx : Nat) : Option σ.Field :=
  if h : idx < σ.nfields then some (.inl ⟨idx, h⟩)
  else if h : idx - σ.nfields < σ.nposFields then some (.inr ⟨idx - σ.nfields, h⟩)
  else none

@[simp] theorem CtorSig.field?_index {σ : CtorSig} (f : σ.Field) :
    σ.field? f.index = some f := by
  cases f with
  | inl i => simp [field?, Field.index]
  | inr j => simp [field?, Field.index]

theorem CtorSig.index_of_field? {σ : CtorSig} {idx : Nat} {f : σ.Field}
    (h : σ.field? idx = some f) : f.index = idx := by
  simp only [field?] at h
  split at h
  · cases h
    rfl
  split at h
  · cases h
    simp only [Field.index]
    omega
  contradiction

/--
This is the "shape" of an inductive type, consisting of only numeric data.
It tells you in what ways you can legally index into it
-/
structure IndArity where
  nlevels : Nat
  nparams : Nat
  nnestables : Nat
  arity (i : Fin nnestables) : Nat
  nsorts : Nat
  nindices (s : Fin nsorts) : Nat
  nctors (s : Fin nsorts) : Nat
  ctors (s : Fin nsorts) (c : Fin (nctors s)) : CtorSig
  isImpredicative : Bool
  isK : Bool
  hasProjections : Vector Bool nsorts
  hasEta : Vector Bool nsorts
  hasLargeElim : Bool
deriving DecidableEq

inductive FieldSig : IndArity → Type where
  | const {ι : IndArity} : FieldSig ι
  | pi {ι : IndArity} (body : FieldSig ι) : FieldSig ι
  | leaf {ι : IndArity} (s : Fin ι.nsorts) : FieldSig ι
  | input {ι : IndArity} (i : Fin ι.nnestables) : FieldSig ι
  | nested {ι : IndArity} (κ : IndArity)
    (fields : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) →
      Fin (κ.ctors s c).nposFields → FieldSig κ)
    (t : Fin κ.nsorts) (args : Fin κ.nnestables → FieldSig ι) :
    FieldSig ι
deriving DecidableEq

structure IndSig extends IndArity where
  fields (s : Fin nsorts) (c : Fin (nctors s)) (j : Fin (ctors s c).nposFields) :
    FieldSig toIndArity
deriving DecidableEq

namespace Eq

@[reducible] def ctorSig : CtorSig where
  nfields := 0
  nposFields := 0

@[reducible] def sig : IndSig where
  nlevels := 1
  nparams := 2
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 1
  nctors _ := 1
  ctors _ _ := ctorSig
  isImpredicative := false
  isK := true
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := true
  fields _ _ := ![]

end Eq

/-- This is the "shape" of any constant-like head -/
inductive Sig where
  | const (kind : ConstKind) (nlevels : Nat)
  | inductive (ι : IndSig)
  /-- No information carried here because we already know what
  the quotient constants look like and thus how to index into them -/
  | init_quot
deriving DecidableEq

/-- Snoc list of signature shapes -/
inductive Sigs where
  | nil
  | snoc (ζ : Sigs) (sig : Sig)

namespace Sigs

def length : Sigs → Nat
  | .nil => 0
  | .snoc pre _ => pre.length + 1

inductive Prefix (ζ : Sigs) : Sigs → Prop
  | refl : Prefix ζ ζ
  | step {ζ' : Sigs} {sig : Sig} :
    Prefix ζ ζ' → Prefix ζ (.snoc ζ' sig)

private lemma Prefix.length_le {ζ₁ ζ₂ : Sigs} (pre : Prefix ζ₁ ζ₂) : ζ₁.length ≤ ζ₂.length := by
  induction pre with
  | refl => exact le_rfl
  | step _ ih => exact Nat.le_succ_of_le ih

instance : PartialOrder Sigs where
  le := Prefix
  le_refl _ := .refl
  le_trans _ _ _ pre₁ pre₂ := by
    induction pre₂ with
    | refl => exact pre₁
    | step _ ih => exact .step ih
  le_antisymm _ _ h₁ h₂ := by
    cases h₁ with
    | refl => rfl
    | step h => exact (Nat.not_succ_le_self _ (h₂.length_le.trans h.length_le)).elim

theorem length_mono : Monotone length :=
  fun _ _ h => Prefix.length_le h

inductive At (sig : Sig) : Sigs → Nat → Prop
  | here {ζ : Sigs} : At sig (.snoc ζ sig) ζ.length
  | there {ζ : Sigs} {sig₁ : Sig} {p : Nat} :
    At sig ζ p → At sig (.snoc ζ sig₁) p

theorem At.map {ζ₁ ζ₂ : Sigs} {sig : Sig} {p : Nat}
    (pre : ζ₁ ≤ ζ₂) (h : At sig ζ₁ p) : At sig ζ₂ p := by
  induction pre with
  | refl => exact h
  | step _ ih => exact .there ih

end Sigs

/--
A well scoped reference to something in the environment.
This is data. It's sort of similar to the literal string "Nat", which
says that you want a constant named Nat. Because this is indexed by the
shape of the thing you want, you already know what shape of thing you are looking for.
So the thing that you get is guaranteed to have that shape.
-/
structure Head (ζ : Sigs) (sig : Sig) where
  position : Nat
  valid : Sigs.At sig ζ position
deriving DecidableEq

namespace Head

def here {ζ : Sigs} {sig : Sig} : Head (.snoc ζ sig) sig :=
  ⟨ζ.length, .here⟩

def there {ζ : Sigs} {sig sig₁ : Sig} (η : Head ζ sig) : Head (.snoc ζ sig₁) sig :=
  ⟨η.position, .there η.valid⟩

def map {sig : Sig} {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ≤ ζ₂)
    (η : Head ζ₁ sig) : Head ζ₂ sig :=
  ⟨η.position, η.valid.map pre⟩

@[simp] theorem map_refl {ζ : Sigs} {sig : Sig} (η : Head ζ sig) :
    η.map le_rfl = η := rfl

@[simp] theorem map_map {ζ₁ ζ₂ ζ₃ : Sigs} {sig : Sig} (pre₁ : ζ₁ ≤ ζ₂)
    (pre₂ : ζ₂ ≤ ζ₃) (η : Head ζ₁ sig) :
    (η.map pre₁).map pre₂ = η.map (pre₁.trans pre₂) := rfl

end Head

end Metalean
