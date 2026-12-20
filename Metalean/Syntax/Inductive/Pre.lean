/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Env

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

inductive PreRecField (ζ : Sigs) (ℓ : Nat) {α : IndArity} : Nat → FieldSig α → Type where
  | const {n : Nat} (type : Expr ζ ℓ n) :
    PreRecField ζ ℓ n (.const : FieldSig α)
  | pi {n : Nat} {d : FieldSig α} (dom : Expr ζ ℓ n) (body : PreRecField ζ ℓ (n + 1) d) :
    PreRecField ζ ℓ n (.pi d)
  | leaf {n : Nat} {s : Fin α.nsorts} (is : Subst ζ ℓ (α.nindices s) n) :
    PreRecField ζ ℓ n (.leaf s)
  | input {n : Nat} {i : Fin α.nnestables} (xs : Subst ζ ℓ (α.arity i) n) :
    PreRecField ζ ℓ n (.input i)
  | nested {n : Nat} {κ : IndArity} {fields} {s : Fin κ.nsorts}
    {ds : Fin κ.nnestables → FieldSig α} (η : Head ζ (.inductive ⟨κ, fields⟩))
    (ls : Fin κ.nlevels → Level ℓ) (ps : Subst ζ ℓ κ.nparams n)
    (args : (i : Fin κ.nnestables) → PreRecField ζ ℓ (n + κ.arity i) (ds i))
    (is : Subst ζ ℓ (κ.nindices s) n) :
    PreRecField ζ ℓ n (.nested κ fields s ds)

def FieldSig.Levels {α : IndArity} (ℓ : Nat) : FieldSig α → Type
  | .const => Level ℓ
  | .pi d => Level ℓ × d.Levels ℓ
  | .leaf _ | .input _ => Unit
  | .nested κ _ _ ds => (i : Fin κ.nnestables) → (ds i).Levels ℓ

def PreRecField.withLevels {α : IndArity} {ℓ n : Nat} {d : FieldSig α} :
    PreRecField ζ ℓ n d → d.Levels ℓ → RecField ζ ℓ n d
  | .const t => fun u => .const t u
  | .pi t b => fun us => .pi t us.1 (b.withLevels us.2)
  | .leaf is => fun _ => .leaf is
  | .input xs => fun _ => .input xs
  | .nested η ls ps args is => fun us =>
    .nested η ls ps (fun i => (args i).withLevels (us i)) is

structure CtorLevels (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) where
  ordinary : Fin (ι.ctors s c).nfields → Level ι.nlevels
  recursive (j : Fin (ι.ctors s c).nrecFields) : (ι.fields s c j).Levels ι.nlevels

structure PreCtorDecl (ζ : Sigs) (ι : IndSig) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) where
  ordinary (f : Fin (ι.ctors s c).nfields) :
    Expr ζ ι.nlevels (ι.nparams + f.val)
  recursive (f : Fin (ι.ctors s c).nrecFields) :
    PreRecField ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields) (ι.fields s c f)
  targetIndices : Fin (ι.nindices s) →
    Expr ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)

structure PreInductive (ζ : Sigs) (ι : IndSig) where
  params : Ctx ζ ι.nlevels 0 ι.nparams
  inputs (i : Fin ι.nnestables) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.arity i)
  inputLevels : Fin ι.nnestables → Level ι.nlevels
  indices (s : Fin ι.nsorts) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s)
  level : Level ι.nlevels
  ctors (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    PreCtorDecl ζ ι s c

abbrev PreCtorDecl.ordinaryTeleAux (pre : PreCtorDecl ζ ι s c) (count : Nat)
    (hcount : count ≤ (ι.ctors s c).nfields := by omega) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + count) :=
  Ctx.ofEntries fun f => pre.ordinary (f.castLE hcount)

def PreCtorDecl.ordinaryTele (pre : PreCtorDecl ζ ι s c) :
    Ctx ζ ι.nlevels ι.nparams (ι.nparams + (ι.ctors s c).nfields) :=
  Ctx.ofEntries pre.ordinary

def PreCtorDecl.withLevels (pre : PreCtorDecl ζ ι s c)
    (levels : CtorLevels ι s c) : Ctor ζ ι s c where
  ordinary f := ⟨pre.ordinary f, levels.ordinary f⟩
  recursive j := (pre.recursive j).withLevels (levels.recursive j)
  targetIndices := pre.targetIndices

def PreInductive.withLevels (pre : PreInductive ζ ι)
    (levels : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → CtorLevels ι s c) :
    Inductive ζ ι where
  params := pre.params
  inputs := pre.inputs
  inputLevels := pre.inputLevels
  indices := pre.indices
  level := pre.level
  ctors s c := (pre.ctors s c).withLevels (levels s c)

end Metalean
