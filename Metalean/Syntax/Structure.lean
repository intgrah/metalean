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

instance : Decidable (Projectible ι s c) :=
  decidable_of_iff
    ((∀ d : Fin (ι.nctors s), d = c) ∧ ∀ _ : Fin (ι.nindices s), False)
    ⟨fun ⟨hc, hi⟩ => ⟨hc, ⟨hi⟩⟩, fun h => ⟨h.ctor_unique, h.no_indices.elim⟩⟩

structure Inductive.Projection (I : Inductive ζ ι) (E : Env ζ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop extends Projectible ι s c where
  largeElim : I.LargeElim E

structure Inductive.IsStructure (I : Inductive ζ ι) (E : Env ζ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop extends I.Projection E s c where
  sort_unique : ∀ t, t = s
  no_recursive : ∀ j, (ι.fields s c j).Nonrecursive

instance {I : Inductive ζ ι} {E : Env ζ} : Decidable (I.Projection E s c) :=
  decidable_of_iff (Projectible ι s c ∧ I.LargeElim E)
    ⟨fun ⟨hp, he⟩ => ⟨hp, he⟩, fun h => ⟨h.toProjectible, h.largeElim⟩⟩

instance {I : Inductive ζ ι} {E : Env ζ} : Decidable (I.IsStructure E s c) :=
  decidable_of_iff
    (I.Projection E s c ∧ (∀ t, t = s) ∧ ∀ j, (ι.fields s c j).Nonrecursive)
    ⟨fun ⟨hp, hs, hf⟩ => ⟨hp, hs, hf⟩, fun h => ⟨h.toProjection, h.sort_unique, h.no_recursive⟩⟩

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
