/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Intrinsic.Conversion
public import Metalean.NormalForm.Evaluation

@[expose] public section

namespace Metalean.Checker.NbE

variable {ζ : Sigs} {ℓ n m : Nat}

inductive Value (ζ : Sigs) (ℓ : Nat) : Nat → Type where
  | term {n : Nat} (e : Expr ζ ℓ n) : Value ζ ℓ n
  | susp {n m : Nat} (σ : Subst ζ ℓ m n) (e : Expr ζ ℓ m) : Value ζ ℓ n
  | body {n m : Nat} (σ : Subst ζ ℓ m n) (b : Expr ζ ℓ (m + 1)) : Value ζ ℓ (n + 1)
  | pi {n : Nat} (A : Expr ζ ℓ n) (B : Value ζ ℓ (n + 1)) : Value ζ ℓ n

namespace Value

def denote {n : Nat} : Value ζ ℓ n → Expr ζ ℓ n
  | .term e => e
  | .susp σ e => e.subst σ
  | .body σ b => b.subst σ.lift
  | .pi A B => .forallE A B.denote

def subst {n m : Nat} (σ : Subst ζ ℓ m n) : Value ζ ℓ m → Value ζ ℓ n
  | .term e => .susp σ e
  | .susp ρ e => .susp (ρ.comp σ) e
  | .body ρ b => .susp (ρ.lift.comp σ) b
  | .pi A B => .pi (A.subst σ) (B.subst σ.lift)

theorem denote_subst (σ : Subst ζ ℓ m n) (v : Value ζ ℓ m) :
    (v.subst σ).denote = v.denote.subst σ := by
  induction v generalizing n with
  | pi _ _ ih => simp [subst, denote, ih]
  | _ => simp [subst, denote]

def push (σ : Subst ζ ℓ m n) (a : Thunk (Expr ζ ℓ n)) : Subst ζ ℓ (m + 1) n :=
  fun i => if h : i.val < m then σ ⟨i.val, h⟩ else a.get

theorem push_eq (σ : Subst ζ ℓ m n) (a : Thunk (Expr ζ ℓ n)) :
    push σ a = σ.extend a.get := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [push]
  | cast => simp [push]

def applyBody (a : Thunk (Expr ζ ℓ n)) : Value ζ ℓ (n + 1) → Value ζ ℓ n
  | .body σ b => .susp (push σ a) b
  | v => v.subst (push .id a)

theorem denote_applyBody (a : Thunk (Expr ζ ℓ n)) (v : Value ζ ℓ (n + 1)) :
    (v.applyBody a).denote = v.denote.inst a.get := by
  cases v with
  | body => simp [applyBody, denote, push_eq]
  | _ => simp [applyBody, denote_subst, push_eq, Expr.inst]

def inst (B : Value ζ ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m) : Value ζ ℓ n :=
  B.applyBody ⟨fun _ => a.subst σ⟩

end Value

end Metalean.Checker.NbE
