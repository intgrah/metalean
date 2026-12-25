/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Metalean.Syntax.Expr

@[expose] public section

namespace Metalean

open Expr

variable {ζ : Sigs} {ℓ n m : Nat}

def Expr.liftHeight (ρ : Var n → Nat) : (k : Nat) → (Var (n + k) → Nat)
  | 0 => ρ
  | k + 1 => Fin.snoc (liftHeight ρ k) 0

mutual

def Expr.zetaHeight {n : Nat} (ρ : Var n → Nat) : Expr ζ ℓ n → Nat
  | .var v => ρ v
  | .sort _ | .const .. => 0
  | .ind (ι := ι) _ _ _ ps as is =>
    1 + Finset.univ.sup (fun i => Expr.zetaHeight ρ (ps i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight (liftHeight ρ (ι.arity i)) (as i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight ρ (is i))
  | .ctor (ι := ι) _ _ _ _ ps as fs gs =>
    1 + Finset.univ.sup (fun i => Expr.zetaHeight ρ (ps i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight (liftHeight ρ (ι.arity i)) (as i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight ρ (fs i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight ρ (gs i))
  | .proj _ a => 1 + Expr.zetaHeight ρ a
  | .recr (ι := ι) _ _ _ ps as _ preds sections b is a =>
    1 + Finset.univ.sup (fun i => Expr.zetaHeight ρ (ps i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight (liftHeight ρ (ι.arity i)) (as i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight (Fin.snoc (liftHeight ρ (ι.arity i)) 0) (preds i)) +
      Finset.univ.sup (fun i => Expr.zetaHeight (Fin.snoc (liftHeight ρ (ι.arity i)) 0)
        (sections i)) +
      b.zetaHeight ρ +
      Finset.univ.sup (fun i => Expr.zetaHeight ρ (is i)) + Expr.zetaHeight ρ a
  | .quot _ _ α r => 1 + Expr.zetaHeight ρ α + Expr.zetaHeight ρ r
  | .quotMk _ _ α r a => 1 + Expr.zetaHeight ρ α + Expr.zetaHeight ρ r + Expr.zetaHeight ρ a
  | .quotLift _ _ _ α r β f h a =>
    1 + Expr.zetaHeight ρ α + Expr.zetaHeight ρ r + Expr.zetaHeight ρ β +
      Expr.zetaHeight ρ f + Expr.zetaHeight ρ h + Expr.zetaHeight ρ a
  | .quotInd _ _ α r β f a =>
    1 + Expr.zetaHeight ρ α + Expr.zetaHeight ρ r + Expr.zetaHeight ρ β +
      Expr.zetaHeight ρ f + Expr.zetaHeight ρ a
  | .app f a => 1 + Expr.zetaHeight ρ f + Expr.zetaHeight ρ a
  | .lam t b | .forallE t b => 1 + Expr.zetaHeight ρ t + Expr.zetaHeight (Fin.snoc ρ 0) b
  | .letE t v b =>
    1 + Expr.zetaHeight ρ t + Expr.zetaHeight ρ v + Expr.zetaHeight
      (Fin.snoc ρ (Expr.zetaHeight ρ v)) b

def FieldElim.zetaHeight {n : Nat} (ρ : Var n → Nat) {α : IndArity} {d : FieldSig α} :
    FieldElim ζ ℓ n d → Nat
  | .skip | .leaf | .input => 0
  | .pi q => 1 + FieldElim.zetaHeight (Fin.snoc ρ 0) q
  | .nested (κ := κ) b es =>
    1 + b.zetaHeight ρ +
      Finset.univ.sup (fun i => FieldElim.zetaHeight (liftHeight ρ (κ.arity i)) (es i))

def BlockElim.zetaHeight {n : Nat} {ι : IndSig} (ρ : Var n → Nat) : BlockElim ζ ℓ n ι → Nat
  | ⟨_, ms, cs, qs⟩ =>
    1 + Finset.univ.sup (fun t => Expr.zetaHeight ρ (ms t)) +
      Finset.univ.sup (fun t => Finset.univ.sup fun c => Expr.zetaHeight ρ (cs t c)) +
      Finset.univ.sup (fun t => Finset.univ.sup fun c => Finset.univ.sup fun j =>
        FieldElim.zetaHeight (liftHeight ρ (ι.ctors t c).nfields) (qs t c j))

end

namespace Expr

@[simp] theorem liftHeight_zero (k : Nat) :
    liftHeight (fun _ : Var n => 0) k = (fun _ => 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftHeight, ih]
    exact Fin.snoc_init_self (fun _ => (0 : Nat))

private theorem snocHeight_rename (ρ : Var n → Nat) (r : Ren m n) (k : Nat) :
    (fun i => Fin.snoc (α := fun _ => Nat) ρ k (r.lift i)) =
      Fin.snoc (fun i => ρ (r i)) k := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem liftHeight_rename (ρ : Var n → Nat) (r : Ren m n) (k : Nat) :
    (fun i => liftHeight ρ k (r.liftN k i)) = liftHeight (fun i => ρ (r i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [liftHeight, Ren.liftN]
    rw [← ih]
    exact snocHeight_rename (liftHeight ρ k) (r.liftN k) 0

private theorem zetaHeight_rename (ρ : Var n → Nat) (r : Ren m n) (e : Expr ζ ℓ m) :
    (e.rename r).zetaHeight ρ = e.zetaHeight (fun i => ρ (r i)) := by
  induction e using Expr.rec
    (motive_3 := fun m _ b => ∀ {n} (ρ : Var n → Nat) (r : Ren m n),
      (b.rename r).zetaHeight ρ = b.zetaHeight (fun i => ρ (r i)))
    (motive_2 := fun m _ _ q =>
      ∀ {n} (ρ : Var n → Nat) (r : Ren m n),
        (q.rename r).zetaHeight ρ = q.zetaHeight (fun i => ρ (r i))) generalizing n <;>
    simp [zetaHeight, FieldElim.zetaHeight, BlockElim.zetaHeight, snocHeight_rename,
      liftHeight_rename, *]

private theorem snocHeight_subst (ρ : Var n → Nat) (σ : Subst ζ ℓ m n) (k : Nat) :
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

private theorem liftHeight_subst (ρ : Var n → Nat) (σ : Subst ζ ℓ m n) (k : Nat) :
    (fun i => (σ.liftN k i).zetaHeight (liftHeight ρ k)) =
      liftHeight (fun i => (σ i).zetaHeight ρ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [liftHeight, Subst.liftN]
    rw [← ih]
    exact snocHeight_subst (liftHeight ρ k) (σ.liftN k) 0

theorem zetaHeight_subst (ρ : Var n → Nat) (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) :
    (e.subst σ).zetaHeight ρ = e.zetaHeight (fun i => (σ i).zetaHeight ρ) := by
  induction e using Expr.rec
    (motive_3 := fun m _ b => ∀ {n} (ρ : Var n → Nat) (σ : Subst ζ ℓ m n),
      (b.subst σ).zetaHeight ρ = b.zetaHeight (fun i => (σ i).zetaHeight ρ))
    (motive_2 := fun m _ _ q =>
      ∀ {n} (ρ : Var n → Nat) (σ : Subst ζ ℓ m n),
        (q.subst σ).zetaHeight ρ = q.zetaHeight (fun i => (σ i).zetaHeight ρ)) generalizing n <;>
    simp [zetaHeight, FieldElim.zetaHeight, BlockElim.zetaHeight, snocHeight_subst,
      liftHeight_subst, *]

theorem zetaHeight_inst (ρ : Var n → Nat) (b : Expr ζ ℓ (n + 1)) (v : Expr ζ ℓ n) :
    (b.inst v).zetaHeight ρ = b.zetaHeight (Fin.snoc ρ (v.zetaHeight ρ)) := by
  rw [inst, zetaHeight_subst]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp [Subst.id, zetaHeight]

end Expr

end Metalean
