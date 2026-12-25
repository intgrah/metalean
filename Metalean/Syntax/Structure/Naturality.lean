/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota.Naturality
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ ℓ' n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

namespace Projectible

variable (h : Projectible ι s c)

@[simp, map_simps] theorem indices_map (pre : ζ₁ ≤ ζ₂) :
    Subst.map pre (h.indices : Subst ζ₁ ℓ (ι.nindices s) n) = h.indices :=
  funext h.no_indices.elim

@[simp, instL_simps] theorem indices_instL (ls : Param ℓ → Level ℓ') :
    (h.indices : Subst ζ ℓ (ι.nindices s) n){ls} = h.indices :=
  funext h.no_indices.elim

@[simp] theorem projectionType_map (pre : E₁.Prefix E₂)
    (a : IndArgs ζ₁ ℓ n ι) (f : (ι.ctors s c).Field) (maj : Expr ζ₁ ℓ n) :
    (h.projectionType E₁ a f maj).map pre.sigs =
      h.projectionType E₂ (a.map pre.sigs) f (maj.map pre.sigs) := by
  cases f <;> simp [projectionType, projType, projPositiveType, Env.get_map pre, Inductive.map]

@[simp, instL_simps] theorem projectionType_instL (ls : Param ℓ → Level ℓ')
    (a : IndArgs ζ ℓ n ι) (f : (ι.ctors s c).Field) (maj : Expr ζ ℓ n) :
    (h.projectionType E a f maj){ls} = h.projectionType E a{ls} f maj{ls} := by
  cases f <;> simp [projectionType, projType, projPositiveType, InstLevel.inst_tuple] <;> rfl

@[simp, map_simps] theorem rebuildTerm_map (pre : ζ₁ ≤ ζ₂)
    (a : IndArgs ζ₁ ℓ n ι) (maj : Expr ζ₁ ℓ n) :
    (h.rebuildTerm a maj).map pre = h.rebuildTerm (a.map pre) (maj.map pre) := rfl

@[simp, instL_simps] theorem rebuildTerm_instL (ls : Param ℓ → Level ℓ')
    (a : IndArgs ζ ℓ n ι) (maj : Expr ζ ℓ n) :
    (h.rebuildTerm a maj){ls} = h.rebuildTerm a{ls} maj{ls} := rfl

end Projectible

end Metalean
