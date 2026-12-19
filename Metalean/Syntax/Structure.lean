/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Inductive.LargeElimination

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

structure Projectible (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  ctor_unique : ∀ d, d = c
  no_indices : IsEmpty (Fin (ι.nindices s))
  enabled : ι.hasProjections[s]

structure IsStructure (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop
    extends Projectible ι s c where
  no_recursive : ∀ j, (ι.fields s c j).Nonrecursive
  eta : ι.hasEta[s]

instance : Decidable (Projectible ι s c) :=
  decidable_of_iff
    ((∀ d : Fin (ι.nctors s), d = c) ∧ (∀ _ : Fin (ι.nindices s), False) ∧ ι.hasProjections.get s)
    ⟨fun ⟨hc, hi, hp⟩ => ⟨hc, ⟨hi⟩, hp⟩, fun h => ⟨h.ctor_unique, h.no_indices.elim, h.enabled⟩⟩

instance : Decidable (IsStructure ι s c) :=
  decidable_of_iff
    (Projectible ι s c ∧ (∀ j, (ι.fields s c j).Nonrecursive) ∧ ι.hasEta.get s)
    ⟨fun ⟨hp, hf, he⟩ => ⟨hp, hf, he⟩, fun h => ⟨h.toProjectible, h.no_recursive, h.eta⟩⟩

namespace Projectible

variable (h : Projectible ι s c) (E : Env ζ) (a : IndArgs ζ ℓ n ι)

def indices {α : Sort _} : Fin (ι.nindices s) → α :=
  h.no_indices.elim

def projType (_ : Projectible ι s c) (E : Env ζ) (a : IndArgs ζ ℓ n ι)
    (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params (fun j => .proj j.val maj) f

def projRecursiveType (_ : Projectible ι s c) (E : Env ζ) (a : IndArgs ζ ℓ n ι)
    (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  ((E.get a.head).block.ctors s c).recursiveFieldExpr a (fun f => .proj f.val maj) j

def projectionType : (ι.ctors s c).Field → Expr ζ ℓ n → Expr ζ ℓ n :=
  Sum.elim (h.projType E a) (h.projRecursiveType E a)

def rebuildTerm (_ : Projectible ι s c) (a : IndArgs ζ ℓ n ι) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  a.ctor s c (fun f => .proj f.val maj) (fun j => .proj ((ι.ctors s c).nfields + j.val) maj)

end Projectible

end Metalean
