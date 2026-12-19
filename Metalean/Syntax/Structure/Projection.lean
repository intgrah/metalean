/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure

import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

namespace Projectible

variable (h : Projectible ι s c) (a : IndArgs ζ ℓ n ι) (σ : Subst ζ ℓ n m)

@[simp] theorem indices_subst :
    Subst.comp (h.indices : Subst ζ ℓ (ι.nindices s) n) σ = h.indices :=
  funext h.no_indices.elim

@[simp] theorem projType_subst (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    (h.projType E a f maj).subst σ = h.projType E (a.subst σ) f (maj.subst σ) := by
  rw [projType, Ctor.ordinaryFieldExpr_subst, projType]
  rfl

@[simp] theorem projRecursiveType_subst (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) :
    (h.projRecursiveType E a j maj).subst σ = h.projRecursiveType E (a.subst σ) j (maj.subst σ) := by
  rw [projRecursiveType, Ctor.recursiveFieldExpr_subst, projRecursiveType]
  rfl

@[simp] theorem projectionType_subst (f : (ι.ctors s c).Field) (maj : Expr ζ ℓ n) :
    (h.projectionType E a f maj).subst σ = h.projectionType E (a.subst σ) f (maj.subst σ) := by
  cases f <;> simp [projectionType]

@[simp] theorem rebuildTerm_subst (maj : Expr ζ ℓ n) :
    (h.rebuildTerm a maj).subst σ = h.rebuildTerm (a.subst σ) (maj.subst σ) := rfl

end Projectible

end Metalean
