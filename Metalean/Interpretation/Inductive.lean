/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Destructors

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

abbrev Val (ζ : Sigs) (ℓ n m : Nat) := Fin m → V ζ ℓ n

abbrev Evaluation (ζ : Sigs) (ℓ n : Nat) :=
  ∀ m, Expr ζ ℓ m → Subst ζ ℓ m n → Val ζ ℓ n m →𝒄 V ζ ℓ n

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
  (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n)

def parameterNames (p : Fin ι.nparams) : Expr ζ ℓ n :=
  name E Γ ((E.get η).block.paramType ls ps p) (ps p)

def indexNames (is : Fin (ι.nindices s) → Expr ζ ℓ n) (i : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  name E Γ ((E.get η).block.indexType ls s ps is i) (is i)

def inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (r : Evaluation ζ ℓ n) (xs : Val ζ ℓ n ι.nparams) : V ζ ℓ n :=
  let qs := parameterNames E Γ η ls ps
  pack (.ind η s ls qs (indexNames E Γ η s ls ps is) fun c i ts =>
    .ofFun fun ys => r _ (((E.get η).block.ctors s c).ordinary i).type{ls}
      (Fin.append qs ts) (Fin.append xs ys))

@[simp] theorem head_inductiveCode (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (r : Evaluation ζ ℓ n) (xs : Val ζ ℓ n ι.nparams) :
    head (inductiveCode E Γ η s ls ps is r xs) = some (indName E Γ η s ls ps is) := by
  rw [inductiveCode, head_pack]
  rfl

variable (c : Fin (ι.nctors s)) (fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
  (gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)

def constructorValue (xs : Val ζ ℓ n (ι.ctors s c).nfields)
    (ys : Val ζ ℓ n (ι.ctors s c).nrecFields) : V ζ ℓ n :=
  let I := (E.get η).block
  let C := I.ctors s c
  if I.level{ls}.rel then
    pack (.ctor η s c ls (parameterNames E Γ η ls ps)
      (fun i => name E Γ (C.ordinaryFieldExpr ls ps fs i) (fs i))
      (fun i => name E Γ (C.recursiveFieldExpr η ls ps fs i) (gs i)) xs ys)
  else ⊥

end Metalean
