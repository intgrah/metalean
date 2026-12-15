/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Expr
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace Metalean.Expr

variable {ζ : Sigs} {ℓ n m : Nat}

def zetaHeight {n : Nat} (ρ : Var n → Nat) : Expr ζ ℓ n → Nat
  | .var v => ρ v
  | .sort _ | .const .. => 0
  | .ind _ _ _ ps is =>
    1 + Finset.univ.sup (fun i => zetaHeight ρ (ps i)) +
      Finset.univ.sup (fun i => zetaHeight ρ (is i))
  | .ctor _ _ _ _ ps fs gs =>
    1 + Finset.univ.sup (fun i => zetaHeight ρ (ps i)) +
      Finset.univ.sup (fun i => zetaHeight ρ (fs i)) +
      Finset.univ.sup (fun i => zetaHeight ρ (gs i))
  | .recr _ _ _ _ ps ms cs is a =>
    1 + Finset.univ.sup (fun i => zetaHeight ρ (ps i)) +
      Finset.univ.sup (fun i => zetaHeight ρ (ms i)) +
      Finset.univ.sup (fun s => Finset.univ.sup (fun c => zetaHeight ρ (cs s c))) +
      Finset.univ.sup (fun i => zetaHeight ρ (is i)) + zetaHeight ρ a
  | .quot _ _ α r => 1 + zetaHeight ρ α + zetaHeight ρ r
  | .quotMk _ _ α r a => 1 + zetaHeight ρ α + zetaHeight ρ r + zetaHeight ρ a
  | .quotLift _ _ _ α r β f h a =>
    1 + zetaHeight ρ α + zetaHeight ρ r + zetaHeight ρ β +
      zetaHeight ρ f + zetaHeight ρ h + zetaHeight ρ a
  | .quotInd _ _ α r β f a =>
    1 + zetaHeight ρ α + zetaHeight ρ r + zetaHeight ρ β + zetaHeight ρ f + zetaHeight ρ a
  | .app f a => 1 + zetaHeight ρ f + zetaHeight ρ a
  | .lam t b | .forallE t b => 1 + zetaHeight ρ t + zetaHeight (Fin.snoc ρ 0) b
  | .letE t v b =>
    1 + zetaHeight ρ t + zetaHeight ρ v + zetaHeight (Fin.snoc ρ (zetaHeight ρ v)) b

private theorem zetaHeight_rename (ρ : Var n → Nat) (r : Ren m n) (e : Expr ζ ℓ m) :
    (e.rename r).zetaHeight ρ = e.zetaHeight (fun i => ρ (r i)) := by
  have lift {m n : Nat} (ρ : Var n → Nat) (r : Ren m n) (k : Nat) :
      (fun i => Fin.snoc (α := fun _ => Nat) ρ k (r.lift i)) =
        Fin.snoc (fun i => ρ (r i)) k := by
    funext i
    cases i using Fin.lastCases <;> simp
  induction e generalizing n <;> simp [zetaHeight, *]

theorem zetaHeight_subst (ρ : Var n → Nat) (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) :
    (e.subst σ).zetaHeight ρ = e.zetaHeight (fun i => (σ i).zetaHeight ρ) := by
  have lift {m n : Nat} (ρ : Var n → Nat) (σ : Subst ζ ℓ m n) (k : Nat) :
      (fun i => (σ.lift i).zetaHeight (Fin.snoc ρ k)) =
        Fin.snoc (fun i => (σ i).zetaHeight ρ) k := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [zetaHeight]
    | cast i =>
      simp only [Subst.lift_castSucc, wk, wkFrom, zetaHeight_rename, Fin.snoc_castSucc]
      congr 1
      funext j
      simp [Ren.wkFrom]
  induction e generalizing n <;> simp [zetaHeight, *]

theorem zetaHeight_inst (ρ : Var n → Nat) (b : Expr ζ ℓ (n + 1)) (v : Expr ζ ℓ n) :
    (b.inst v).zetaHeight ρ = b.zetaHeight (Fin.snoc ρ (v.zetaHeight ρ)) := by
  rw [inst, zetaHeight_subst]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp [Subst.id, zetaHeight]

end Metalean.Expr
