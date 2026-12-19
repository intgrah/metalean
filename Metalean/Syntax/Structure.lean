/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Inductive.LargeElimination

@[expose] public section

namespace Metalean.Inductive

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

structure IsStructure (I : Inductive ζ ι) (E : Env ζ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  sort_unique : ∀ s', s' = s
  ctor_unique : ∀ c', c' = c
  no_indices : IsEmpty (Fin (ι.nindices s))
  no_recursive : ∀ j, (ι.fields s c j).Nonrecursive
  largeElim : I.LargeElim E

namespace IsStructure

instance instDecidable (I : Inductive ζ ι) (E : Env ζ) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) : Decidable (I.IsStructure E s c) :=
  decidable_of_iff
    ((∀ other : Fin ι.nsorts, other = s) ∧ (∀ other : Fin (ι.nctors s), other = c) ∧
      (∀ _ : Fin (ι.nindices s), False) ∧ (∀ j, (ι.fields s c j).Nonrecursive) ∧
      I.LargeElim E)
    ⟨fun ⟨hs, hc, hi, hf, hl⟩ => ⟨hs, hc, ⟨hi⟩, hf, hl⟩,
      fun h => ⟨h.sort_unique, h.ctor_unique, h.no_indices.elim, h.no_recursive, h.largeElim⟩⟩

variable {I : Inductive ζ ι}

theorem map {I : Inductive ζ₁ ι} (h : I.IsStructure E₁ s c) (pre : E₁.Prefix E₂) :
    (I.map pre.sigs).IsStructure E₂ s c where
  sort_unique := h.sort_unique
  ctor_unique := h.ctor_unique
  no_indices := h.no_indices
  no_recursive := h.no_recursive
  largeElim := (I.largeElim_map pre).mpr h.largeElim

variable (h : I.IsStructure E s c) (a : IndArgs ζ ℓ n ι)

def indices {α : Sort _} : Fin (ι.nindices s) → α :=
  h.no_indices.elim

def projectionCases (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields))
    (t : Fin ι.nsorts) (d : Fin (ι.nctors t)) : Expr ζ ℓ n := by
  obtain rfl := h.sort_unique t
  obtain rfl := h.ctor_unique d
  let ctor := I.ctors t d
  let Δ := ctor.ordinaryFieldTele a.levels a.params
  let b := a.subst (Subst.wkN (ι.ctors t d).nfields)
  let Θ := Lifting.tele fun j =>
    (((ctor.recursive j){a.levels}).subst (a.params.liftN _)).skip E b
  exact (Δ ++ Θ).lam x

def projection (u : Level ℓ) (type : Expr ζ ℓ (n + 1))
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    Eliminator ζ ℓ n ι where
  args := a
  predLevels := I.inputLevels{a.levels}
  predicates i := (a.inputs i).wk
  sections i := .var (Fin.last (n + ι.arity i))
  level := u
  motive _ := .lam (a.ind s h.indices) type
  minor := h.projectionCases a x
  choices _ _ _ := .skip

def projTerm {n : Nat} (h : I.IsStructure E s c) (a : IndArgs ζ ℓ n ι)
    (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  let ctor := I.ctors s c
  let b := a.subst Subst.wk
  let type := ctor.fieldType b.levels b.params f fun i =>
    h.projTerm b (i.castLT (i.isLt.trans f.isLt)) (.var (Fin.last n))
  let F := h.projection a (ctor.ordinary f).level{a.levels} type ((ι.ctors s c).caseOrdinary f)
  F.apply s h.indices maj
termination_by f.val

def projType (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (I.ctors s c).ordinaryFieldExpr a.levels a.params (fun j => h.projTerm a j maj) f

def projRecursiveType (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (I.ctors s c).recursiveFieldExpr a (fun f => h.projTerm a f maj) j

def projRecursive (j : Fin (ι.ctors s c).nrecFields) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  let type := h.projRecursiveType (a.subst Subst.wk) j (.var (Fin.last n))
  let u := ((I.ctors s c).recursive j).level E I Level.param
  let F := h.projection a u{a.levels} type ((ι.ctors s c).caseRecursive j)
  F.apply s h.indices maj

def rebuildTerm (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  a.ctor s c (fun f => h.projTerm a f maj) (fun j => h.projRecursive a j maj)

theorem projTerm_eq_recr (f : Fin (ι.ctors s c).nfields) (maj : Expr ζ ℓ n) :
    h.projTerm a f maj =
      (h.projection a ((I.ctors s c).ordinary f).level{a.levels}
        (h.projType (a.subst Subst.wk) f (.var (Fin.last n)))
        ((ι.ctors s c).caseOrdinary f)).apply s h.indices maj := by
  rw [projTerm]
  rfl

end IsStructure

end Metalean.Inductive
