/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Quot
public import Metalean.Syntax.Substitution.Basic

import Metalean.Meta.DeriveDecEq

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs}
  {ℓ ℓ' n m : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

structure Field (ζ : Sigs) (ι : IndSig) (nfields : Nat) where
  type : Expr ζ ι.nlevels (ι.nparams + nfields)
  level : Level ι.nlevels
deriving DecidableEq

namespace Field

variable {nfields : Nat}

def map (pre : ζ₁ ≤ ζ₂) (fd : Field ζ₁ ι nfields) : Field ζ₂ ι nfields where
  type := fd.type.map pre
  level := fd.level

@[simp] theorem map_refl (fd : Field ζ ι nfields) : fd.map le_rfl = fd := by
  simp [map]

@[simp] theorem map_map (pre₁ : ζ₁ ≤ ζ₂) (pre₂ : ζ₂ ≤ ζ₃)
    (fd : Field ζ₁ ι nfields) :
    (fd.map pre₁).map pre₂ = fd.map (pre₁.trans pre₂) := by
  simp [map]

end Field

inductive PosField (ζ : Sigs) (ℓ : Nat) {α : IndArity} : Nat → FieldSig α → Type where
  | const {n : Nat} (type : Expr ζ ℓ n) (level : Level ℓ) :
    PosField ζ ℓ n (.const : FieldSig α)
  | pi {n : Nat} {d : FieldSig α} (dom : Expr ζ ℓ n) (level : Level ℓ)
    (body : PosField ζ ℓ (n + 1) d) :
    PosField ζ ℓ n (.pi d)
  | leaf {n : Nat} {t : Fin α.nsorts} (is : Subst ζ ℓ (α.nindices t) n) :
    PosField ζ ℓ n (.leaf t)
  | input {n : Nat} {i : Fin α.nnestables} (xs : Subst ζ ℓ (α.arity i) n) :
    PosField ζ ℓ n (.input i)
  | nested {n : Nat} {κ : IndArity} {fields} {t : Fin κ.nsorts}
    {ds : Fin κ.nnestables → FieldSig α} (η : Head ζ (.inductive ⟨κ, fields⟩))
    (ls : Fin κ.nlevels → Level ℓ) (ps : Subst ζ ℓ κ.nparams n)
    (args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i))
    (is : Subst ζ ℓ (κ.nindices t) n) :
    PosField ζ ℓ n (.nested κ fields t ds)
deriving DecidableEq

namespace PosField

variable {α : IndArity} {d : FieldSig α}

@[map_simps] def map (pre : ζ₁ ≤ ζ₂) {n : Nat} {d : FieldSig α} :
    PosField ζ₁ ℓ n d → PosField ζ₂ ℓ n d
  | .const t u => .const (t.map pre) u
  | .pi t u b => .pi (t.map pre) u (b.map pre)
  | .leaf is => .leaf (is.map pre)
  | .input xs => .input (xs.map pre)
  | .nested η ls ps args is =>
    .nested (η.map pre) ls (ps.map pre) (fun i => (args i).map pre) (is.map pre)

@[simp] theorem map_refl (fd : PosField ζ ℓ n d) :
    fd.map le_rfl = fd := by
  induction fd <;> simp [map, funext_iff, *]

@[simp] theorem map_map (pre₁ : ζ₁ ≤ ζ₂) (pre₂ : ζ₂ ≤ ζ₃)
    (fd : PosField ζ₁ ℓ n d) :
    (fd.map pre₁).map pre₂ = fd.map (pre₁.trans pre₂) := by
  induction fd <;> simp [map, funext_iff, *]

def instL (ls : Param ℓ → Level ℓ') {n : Nat} {d : FieldSig α} :
    PosField ζ ℓ n d → PosField ζ ℓ' n d
  | .const t u => .const t{ls} u{ls}
  | .pi t u b => .pi t{ls} u{ls} (b.instL ls)
  | .leaf is => .leaf is{ls}
  | .input xs => .input xs{ls}
  | .nested η us ps args is => .nested η us{ls} ps{ls} (fun i => (args i).instL ls) is{ls}

instance : InstLevel (Param ℓ → Level ℓ') (PosField ζ ℓ n d) (PosField ζ ℓ' n d) :=
  ⟨fun ls => instL ls⟩

@[instL_simps] theorem inst_eq (ls : Param ℓ → Level ℓ') (fd : PosField ζ ℓ n d) :
    fd{ls} = fd.instL ls := rfl

@[subst_simps] def subst {m n : Nat} {d : FieldSig α} (σ : Subst ζ ℓ m n) :
    PosField ζ ℓ m d → PosField ζ ℓ n d
  | .const t u => .const (t.subst σ) u
  | .pi t u b => .pi (t.subst σ) u (b.subst σ.lift)
  | .leaf is => .leaf (is.comp σ)
  | .input xs => .input (xs.comp σ)
  | .nested η ls ps args is =>
    .nested η ls (ps.comp σ) (fun i => (args i).subst (σ.liftN _)) (is.comp σ)

@[simp] theorem subst_id (fd : PosField ζ ℓ n d) : fd.subst Subst.id = fd := by
  induction fd <;> simp [subst, *]

@[simp] theorem subst_subst {p : Nat} (σ : Subst ζ ℓ m n) (τ : Subst ζ ℓ n p)
    (fd : PosField ζ ℓ m d) : (fd.subst σ).subst τ = fd.subst (σ.comp τ) := by
  induction fd generalizing n p <;> simp [subst, Subst.comp_assoc, *]

end PosField

/--
It's impossible for a positive field to be depended on.
So for all purposes we just assume that all positive fields come last, which is fine
since this is just weakened from what the user wrote.
That means we need some frontend translation.
-/
structure Ctor (ζ : Sigs) (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) where
  /-- Ordinary field -/
  ordinary (f : Fin (ι.ctors s c).nfields) : Field ζ ι f.val
  /-- Positive fields come last and get all the ordinary fields in the context. -/
  positive (f : Fin (ι.ctors s c).nposFields) :
    PosField ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields) (ι.fields s c f)
  /--
  The return type of the constructor has to choose a particular sort (within the
  mutual inductive block), and the indices for that sort. The parameters are fixed
  so there is nothing to choose.
  -/
  targetIndices : Fin (ι.nindices s) → Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
deriving DecidableEq

/-- This is a (possibly mutual) inductive block -/
structure Inductive (ζ : Sigs) (ι : IndSig) where
  params : Ctx ζ ι.nlevels 0 ι.nparams
  inputs (i : Fin ι.nnestables) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.arity i)
  inputLevels : Fin ι.nnestables → Level ι.nlevels
  indices (s : Fin ι.nsorts) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
  level : Level ι.nlevels
  ctors (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Ctor ζ ι s c
deriving DecidableEq

namespace Ctor

def map (pre : ζ₁ ≤ ζ₂) (ctor : Ctor ζ₁ ι s c) : Ctor ζ₂ ι s c where
  ordinary f := (ctor.ordinary f).map pre
  positive f := (ctor.positive f).map pre
  targetIndices i := (ctor.targetIndices i).map pre

@[simp] theorem map_refl (ctor : Ctor ζ ι s c) : ctor.map le_rfl = ctor := by
  simp [map]

@[simp] theorem map_map (pre₁ : ζ₁ ≤ ζ₂) (pre₂ : ζ₂ ≤ ζ₃)
    (ctor : Ctor ζ₁ ι s c) :
    (ctor.map pre₁).map pre₂ = ctor.map (pre₁.trans pre₂) := by
  simp [map]

abbrev ordinaryTeleAux (ctor : Ctor ζ ι s c) (count : Nat)
    (hcount : count ≤ (ι.ctors s c).nfields := by omega) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + count) :=
  Ctx.ofEntries fun f => (ctor.ordinary (f.castLE hcount)).type

abbrev ordinaryTele (ctor : Ctor ζ ι s c) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + (ι.ctors s c).nfields) :=
  ctor.ordinaryTeleAux (ι.ctors s c).nfields

@[simp] theorem ordinaryTeleAux_map (pre : ζ₁ ≤ ζ₂)
    (ctor : Ctor ζ₁ ι s c) (count : Nat)
    (hcount : count ≤ (ι.ctors s c).nfields) :
    (ctor.ordinaryTeleAux count hcount).map pre =
      (ctor.map pre).ordinaryTeleAux count hcount := by
  simp [ordinaryTeleAux, map, Field.map]

end Ctor

namespace Inductive

def map (pre : ζ₁ ≤ ζ₂) (I : Inductive ζ₁ ι) : Inductive ζ₂ ι where
  params := I.params.map pre
  inputs i := (I.inputs i).map pre
  inputLevels := I.inputLevels
  indices s := (I.indices s).map pre
  level := I.level
  ctors s c := (I.ctors s c).map pre

@[simp] theorem map_refl (I : Inductive ζ ι) : I.map le_rfl = I := by
  simp [map]

@[simp] theorem map_map (pre₁ : ζ₁ ≤ ζ₂) (pre₂ : ζ₂ ≤ ζ₃)
    (I : Inductive ζ₁ ι) :
    (I.map pre₁).map pre₂ = I.map (pre₁.trans pre₂) := by
  simp [map]

def argTele (I : Inductive ζ ι) (s : Fin ι.nsorts) :
    Ctx ζ ι.nlevels 0 (ι.nparams + ι.nindices s) :=
  I.params ++ I.indices s

variable
  (I : Inductive ζ₁ ι)
  (pre : ζ₁ ≤ ζ₂)
  (ls : Fin ι.nlevels → Level ℓ)
  (s : Fin ι.nsorts)
  (ps : Subst ζ₁ ℓ ι.nparams n)

def paramType (f : Fin ι.nparams) : Expr ζ₁ ℓ n :=
  (I.params.entry (Nat.zero_le f.val) f.isLt){ls}.subst
    fun previous : Fin f.val => ps (previous.castLE (by omega))

def inputType (i : Fin ι.nnestables) (xs : Subst ζ₁ ℓ (ι.arity i) n)
    (j : Fin (ι.arity i)) : Expr ζ₁ ℓ n :=
  ((I.inputs i).proj j){ls}.subst
    (Fin.append ps fun previous => xs (previous.castLE j.isLt.le))

def inputTele (i : Fin ι.nnestables) : Ctx ζ₁ ℓ n (n + ι.arity i) :=
  (I.inputs i){ls}.substN ps (ι.arity i)

@[simp] theorem inputType_map (i : Fin ι.nnestables) (xs : Subst ζ₁ ℓ (ι.arity i) n)
    (j : Fin (ι.arity i)) :
    (I.inputType ls ps i xs j).map pre =
      (I.map pre).inputType ls (ps.map pre) i (xs.map pre) j := by
  simp [inputType, map]

@[simp] theorem inputType_instL (i : Fin ι.nnestables) (xs : Subst ζ₁ ℓ (ι.arity i) n)
    (j : Fin (ι.arity i)) (ls' : Param ℓ → Level ℓ') :
    (I.inputType ls ps i xs j){ls'} =
      I.inputType ls{ls'} ps{ls'} i xs{ls'} j := by
  simp [inputType]
  rfl

@[simp] theorem inputType_subst (i : Fin ι.nnestables) (xs : Subst ζ₁ ℓ (ι.arity i) n)
    (j : Fin (ι.arity i)) (σ : Subst ζ₁ ℓ n m) :
    (I.inputType ls ps i xs j).subst σ =
      I.inputType ls (ps.comp σ) i (xs.comp σ) j := by
  simp [inputType]

@[simp, map_simps] theorem inputTele_map (i : Fin ι.nnestables) :
    (I.inputTele ls ps i).map pre = (I.map pre).inputTele ls (ps.map pre) i := by
  simp [inputTele, map]

@[simp, instL_simps] theorem inputTele_instL (i : Fin ι.nnestables) (ls' : Param ℓ → Level ℓ') :
    (I.inputTele ls ps i){ls'} = I.inputTele ls{ls'} ps{ls'} i := by
  simp [inputTele]
  rfl

@[simp] theorem inputTele_subst (i : Fin ι.nnestables) (σ : Subst ζ₁ ℓ n m) :
    (I.inputTele ls ps i).substN σ (ι.arity i) = I.inputTele ls (ps.comp σ) i := by
  simp [inputTele]

@[simp↓]
theorem inputTele_proj_subst (i : Fin ι.nnestables) (σ : Subst ζ₁ ℓ n m)
    (xs : Subst ζ₁ ℓ (ι.arity i) m) (j : Fin (ι.arity i)) :
    ((I.inputTele ls ps i).proj j).subst
        (Fin.append σ fun previous => xs (previous.castLE j.isLt.le)) =
      I.inputType ls (ps.comp σ) i xs j := by
  simp [inputTele, inputType]

theorem inputType_eq_get_subst (i : Fin ι.nnestables) (xs : Subst ζ₁ ℓ (ι.arity i) n)
    (j : Fin (ι.arity i)) :
    ((I.params ++ I.inputs i).get (j.natAdd ι.nparams)){ls}.subst (Fin.append ps xs) =
      I.inputType ls ps i xs j := by
  rw [Ctx.get_instL, Ctx.instL_append, Ctx.get_subst_append_right, Ctx.proj_instL, inputType]

def indexType
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) : Expr ζ₁ ℓ n :=
  ((I.indices s).proj f){ls}.subst
    (Fin.append ps fun previous => is (previous.castLE f.isLt.le))

@[simp, map_simps] theorem paramType_map
    (f : Fin ι.nparams) :
    (I.paramType ls ps f).map pre =
      (I.map pre).paramType ls
        (fun i => (ps i).map pre) f := by
  simp [paramType]
  rfl

@[simp, map_simps] theorem indexType_map
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) :
    (I.indexType ls s ps is f).map pre =
      (I.map pre).indexType ls s
        (fun i => (ps i).map pre)
        (fun i => (is i).map pre) f := by
  simp [indexType, map]

@[simp, instL_simps] theorem paramType_instL (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin ι.nparams) (ls' : Param ℓ → Level ℓ') :
    (I.paramType ls ps f){ls'} = I.paramType ls{ls'} ps{ls'} f := by
  simp [paramType]
  rfl

@[simp, instL_simps] theorem indexType_instL
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) (ls' : Param ℓ → Level ℓ') :
    (I.indexType ls s ps is f){ls'} =
      I.indexType ls{ls'} s ps{ls'} is{ls'} f := by
  simp [indexType]
  rfl

def indexTele (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    Ctx ζ₁ ℓ n (n + ι.nindices s) :=
  (I.indices s){ls}.substN ps (ι.nindices s)

@[simp] theorem indexTele_map (I : Inductive ζ₁ ι)
    (pre : ζ₁ ≤ ζ₂) (ls : Fin ι.nlevels → Level ℓ)
    (s : Fin ι.nsorts) (ps : Fin ι.nparams → Expr ζ₁ ℓ n) :
    (I.indexTele ls s ps).map pre =
      (I.map pre).indexTele ls s
        fun i => (ps i).map pre :=
  (Ctx.map_substN pre ps _ _).trans
    (congrArg (Ctx.substN _ _) ((I.indices s).map_instL pre ls))

@[simp] theorem indexTele_instL (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (ls' : Param ℓ → Level ℓ') :
    (I.indexTele ls s ps){ls'} = I.indexTele ls{ls'} s ps{ls'} := by
  simp [indexTele]
  rfl

/--
The field level is at most the block level, unless the block is impredicative at level zero.
-/
def LevelOK (l : Level ι.nlevels) : Prop :=
  I.level = .zero ∧ ι.isImpredicative ∨ l ≤ I.level

instance LevelOK.instDecidable (l : Level ι.nlevels) : Decidable (I.LevelOK l) := by
  unfold Inductive.LevelOK
  infer_instance

theorem LevelOK.inst_le {I : Inductive ζ ι} {u : Level ι.nlevels}
    {ls : Fin ι.nlevels → Level ℓ} (h : I.LevelOK u) (hz : I.level{ls} ≠ .zero) :
    u{ls} ≤ I.level{ls} := by
  rcases h with ⟨he, _⟩ | h
  · simp [he] at hz
  exact Level.inst_mono ls h

end Inductive

end Metalean
