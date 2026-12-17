/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Ctx
public import Metalean.Level.Quot.Order

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ ζ₃ : Sigs}
  {ℓ ℓ' n nfields arity : Nat} {ι : IndSig} {s target : Fin ι.nsorts}
  {csig : CtorSig ι.nsorts}

structure Field (ζ : Sigs) (ι : IndSig) (nfields : Nat) where
  type : Expr ζ ι.nlevels (ι.nparams + nfields)
  level : Level ι.nlevels
deriving DecidableEq

namespace Field

def map (pre : Sigs.Prefix ζ₁ ζ₂) (fd : Field ζ₁ ι nfields) : Field ζ₂ ι nfields where
  type := fd.type.map pre
  level := fd.level

@[simp] theorem map_refl (fd : Field ζ ι nfields) : fd.map .refl = fd := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃)
    (fd : Field ζ₁ ι nfields) :
    (fd.map pre₁).map pre₂ = fd.map (pre₁.trans pre₂) := by
  simp [map]

end Field

/--
Instead of saying that we have some type, and that the type looks like some pattern,
with no recursive call negatively, we take a more intrinsic approach.
Since we don't use free variables (we cannot even mention the inductive type),
we just assume it is there and state what indices we are supplying it with.
The parameters are fixed so there is nothign to supply.
Since recursive occurrences are allowed to have things to the left of arrows, we
also prescribe it a telescope of types.
-/
structure RecField (ζ : Sigs) (ι : IndSig) (nfields arity : Nat) (target : Fin ι.nsorts) where
  tele : Ctx ζ ι.nlevels (ι.nparams + nfields) (ι.nparams + nfields + arity)
  indices : Fin (ι.nindices target) → Expr ζ ι.nlevels (ι.nparams + nfields + arity)
deriving DecidableEq

namespace RecField

def map (pre : Sigs.Prefix ζ₁ ζ₂) (fd : RecField ζ₁ ι nfields arity target) :
    RecField ζ₂ ι nfields arity target where
  tele := fd.tele.map pre
  indices i := (fd.indices i).map pre

@[simp] theorem map_refl (fd : RecField ζ ι nfields arity target) :
    fd.map .refl = fd := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃)
    (fd : RecField ζ₁ ι nfields arity target) :
    (fd.map pre₁).map pre₂ = fd.map (pre₁.trans pre₂) := by
  simp [map]

end RecField

/--
It's impossible for a recursive field to be depended on.
So for all purposes we just assume that all recursive fields come last, which is fine
since this is just weakened from what the user wrote.
That means we need some frontend translation.
-/
structure Ctor (ζ : Sigs) (ι : IndSig) (s : Fin ι.nsorts) (csig : CtorSig ι.nsorts) where
  /-- Non-recursive field -/
  ordinary (f : Fin csig.nfields) : Field ζ ι f.val
  /-- Recursive fields come last and get all the non-recursive fields in the context. -/
  recursive (f : Fin csig.nrecFields) :
    RecField ζ ι csig.nfields (csig.recursiveArity f) (csig.recursiveTarget f)
  /--
  The return type of the constructor has to choose a particular sort (within the
  mutual inductive block), and the indices for that sort. The parameters are fixed
  so there is nothing to choose.
  -/
  targetIndices : Fin (ι.nindices s) → Expr ζ ι.nlevels (ι.nparams + csig.nfields)
deriving DecidableEq

/-- This is a (possibly mutual) inductive block -/
structure Inductive (ζ : Sigs) (ι : IndSig) where
  params : Ctx ζ ι.nlevels 0 ι.nparams
  indices (s : Fin ι.nsorts) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
  level : Level ι.nlevels
  ctors (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Ctor ζ ι s (ι.ctors s c)
deriving DecidableEq

namespace Ctor

def map (pre : Sigs.Prefix ζ₁ ζ₂) (ctor : Ctor ζ₁ ι s csig) : Ctor ζ₂ ι s csig where
  ordinary f := (ctor.ordinary f).map pre
  recursive f := (ctor.recursive f).map pre
  targetIndices i := (ctor.targetIndices i).map pre

@[simp] theorem map_refl (ctor : Ctor ζ ι s csig) : ctor.map .refl = ctor := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃)
    (ctor : Ctor ζ₁ ι s csig) :
    (ctor.map pre₁).map pre₂ = ctor.map (pre₁.trans pre₂) := by
  simp [map]

abbrev ordinaryTeleAux (ctor : Ctor ζ ι s csig) (count : Nat)
    (hcount : count ≤ csig.nfields) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + count) :=
  Ctx.ofEntries fun f => (ctor.ordinary (f.castLE hcount)).type

abbrev ordinaryTele (ctor : Ctor ζ ι s csig) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + csig.nfields) :=
  ctor.ordinaryTeleAux csig.nfields le_rfl

@[simp] theorem ordinaryTeleAux_map (pre : Sigs.Prefix ζ₁ ζ₂)
    (ctor : Ctor ζ₁ ι s csig) (count : Nat)
    (hcount : count ≤ csig.nfields) :
    (ctor.ordinaryTeleAux count hcount).map pre =
      (ctor.map pre).ordinaryTeleAux count hcount := by
  simp [ordinaryTeleAux, map, Field.map]

end Ctor

namespace Inductive

def map (pre : Sigs.Prefix ζ₁ ζ₂) (I : Inductive ζ₁ ι) : Inductive ζ₂ ι where
  params := I.params.map pre
  indices s := (I.indices s).map pre
  level := I.level
  ctors s c := (I.ctors s c).map pre

@[simp] theorem map_refl (I : Inductive ζ ι) : I.map .refl = I := by
  simp [map]

@[simp] theorem map_map (pre₁ : Sigs.Prefix ζ₁ ζ₂) (pre₂ : Sigs.Prefix ζ₂ ζ₃)
    (I : Inductive ζ₁ ι) :
    (I.map pre₁).map pre₂ = I.map (pre₁.trans pre₂) := by
  simp [map]

def argTele (I : Inductive ζ ι) (s : Fin ι.nsorts) :
    Ctx ζ ι.nlevels 0 (ι.nparams + ι.nindices s) :=
  I.params ++ I.indices s

variable
  (I : Inductive ζ₁ ι)
  (pre : Sigs.Prefix ζ₁ ζ₂)
  (ls : Fin ι.nlevels → Level ℓ)
  (s : Fin ι.nsorts)
  (ps : Fin ι.nparams → Expr ζ₁ ℓ n)

def paramType (f : Fin ι.nparams) : Expr ζ₁ ℓ n :=
  (I.params.entry (Nat.zero_le f.val) f.isLt){ls}.subst
    fun previous : Fin f.val => ps (previous.castLE (by omega))

def indexType
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) : Expr ζ₁ ℓ n :=
  ((I.indices s).proj f){ls}.subst
    (Fin.append ps fun previous => is (previous.castLE f.isLt.le))

@[simp] theorem paramType_map
    (f : Fin ι.nparams) :
    (I.paramType ls ps f).map pre =
      (I.map pre).paramType ls
        (fun i => (ps i).map pre) f := by
  simp [paramType]
  rfl

@[simp] theorem indexType_map
    (is : Fin (ι.nindices s) → Expr ζ₁ ℓ n)
    (f : Fin (ι.nindices s)) :
    (I.indexType ls s ps is f).map pre =
      (I.map pre).indexType ls s
        (fun i => (ps i).map pre)
        (fun i => (is i).map pre) f := by
  simp [indexType, map]

@[simp] theorem paramType_instL (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ₁ ℓ n)
    (f : Fin ι.nparams) (ls' : Param ℓ → Level ℓ') :
    (I.paramType ls ps f){ls'} = I.paramType ls{ls'} ps{ls'} f := by
  simp [paramType]
  rfl

@[simp] theorem indexType_instL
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
    (pre : Sigs.Prefix ζ₁ ζ₂) (ls : Fin ι.nlevels → Level ℓ)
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

end Inductive

namespace Inductive

variable {ι : IndSig} (I : Inductive ζ ι)

def LevelOK (l : Level ι.nlevels) : Prop :=
  I.level = .zero ∨ l ≤ I.level

instance LevelOK.instDecidable (l : Level ι.nlevels) : Decidable (I.LevelOK l) := by
  unfold Inductive.LevelOK
  infer_instance

end Inductive

end Metalean
