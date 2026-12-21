/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.NbE.Value
public import Metalean.Checker.NbE.Total

@[expose] public section

namespace Metalean.Checker.NbE

open Shared Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}

inductive Result (ζ : Sigs) (ℓ n : Nat) where
  | pi (A : Expr ζ ℓ n) (B : Value ζ ℓ (n + 1))
  | residual (t : Expr ζ ℓ n)

noncomputable def Result.denote : Result ζ ℓ n → Expr ζ ℓ n
  | .pi A B => .forallE A B.denote
  | .residual t => t

abbrev Stack (ζ : Sigs) (ℓ n : Nat) := List (Thunk (Expr ζ ℓ n))

def applyStack (e : Expr ζ ℓ n) (args : Stack ζ ℓ n) : Expr ζ ℓ n :=
  e.appList (args.map Thunk.get)

abbrev Evaluation (E : Env ζ) (t : Expr ζ ℓ n) :=
  {r : Result ζ ℓ n // Acceleration.Step E t r.denote}

def resume {x y : Expr ζ ℓ n} (h : Acceleration.Step E x y) (r : Evaluation E y) :
    Evaluation E x :=
  ⟨r.val, h.trans r.property⟩

def done (t : Expr ζ ℓ n) : Evaluation E t :=
  ⟨.residual t, ⟨fun _ h => h⟩⟩

def eval (hE : EnvWF E) {m : Nat} (σ : Subst ζ ℓ m n) :
    (e : Expr ζ ℓ m) → (args : Stack ζ ℓ n) → Evaluation E (applyStack (e.subst σ) args)
  | .forallE A B, [] => ⟨.pi (A.subst σ) (.body σ B), ⟨fun _ h => h⟩⟩
  | .app f a, args => eval hE σ f (⟨fun _ => a.subst σ⟩ :: args)
  | .lam _ b, a :: args =>
    resume (by
      rw [Value.push_eq, ← Expr.inst_subst_lift]
      exact .red hE (spineRed E _ (.single .beta))) (eval hE (Value.push σ a) b args)
  | .letE _ v b, args =>
    resume (by
      rw [Value.push_eq, ← Expr.inst_subst_lift]
      exact .red hE (spineRed E _ (.single .zeta)))
      (eval hE (Value.push σ ⟨fun _ => v.subst σ⟩) b args)
  | t, args => done (applyStack (t.subst σ) args)
termination_by structural e => e

def evaluate (hE : EnvWF E) : (v : Value ζ ℓ n) → Evaluation E v.denote
  | .term (.forallE A B) => ⟨.pi A (.term B), ⟨fun _ h => h⟩⟩
  | .term t => done t
  | .susp σ t => eval hE σ t []
  | .body σ b => eval hE σ.lift b []
  | .pi A B => ⟨.pi A B, ⟨fun _ h => h⟩⟩

variable {Γ : Ctx ζ ℓ 0 n}

inductive View (ζ : Sigs) (ℓ n : Nat) where
  | pi (A : Expr ζ ℓ n) (B : Value ζ ℓ (n + 1))
  | atom (t : Expr ζ ℓ n) (h : ∀ A B, t ≠ .forallE A B)

def View.denote : View ζ ℓ n → Expr ζ ℓ n
  | .pi A B => .forallE A B.denote
  | .atom t _ => t

abbrev Forced (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) :=
  {w : View ζ ℓ n //
    (E[Γ] ⊢ t ≡ w.denote typ) ∧ E[Γ] ⊢ w.denote whnf}

def view (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (hw : E[Γ] ⊢ t whnf) : Forced E Γ t := by
  cases t
  case forallE A B => exact ⟨.pi A (.term B), ht.typeEq, hw⟩
  all_goals exact ⟨.atom _ (by intros _ _ h; cases h), ht.typeEq, hw⟩

def finish (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (t : Expr ζ ℓ n) → E[Γ] ⊢ t typ → Forced E Γ t
  | .forallE A B => fun ht => ⟨.pi A (.term B), ht.typeEq, .pi⟩
  | .sort _ => fun ht => ⟨.atom _ (by intros _ _ h; cases h), ht.typeEq, .sort⟩
  | .ind .. => fun ht => ⟨.atom _ (by intros _ _ h; cases h), ht.typeEq, .ind⟩
  | .quot .. => fun ht => ⟨.atom _ (by intros _ _ h; cases h), ht.typeEq, .quot⟩
  | t => fun ht =>
    let ⟨T, he, hT⟩ := head hE hΓ t ht
    let ⟨w, h, hw⟩ := view T he.right hT
    ⟨w, he.trans h, hw⟩

def force (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (v : Value ζ ℓ n) (ht : E[Γ] ⊢ v.denote typ) :
    Forced E Γ v.denote := by
  let ⟨r, h⟩ := evaluate hE v
  have he : E[Γ] ⊢ v.denote ≡ r.denote typ := ht.elim fun _ ht => .ofDefEq (h.eq hΓ ht)
  cases r with
  | pi A B => exact ⟨.pi A B, he, .pi⟩
  | residual t =>
    let ⟨w, h, hw⟩ := finish hE hΓ t he.right
    exact ⟨w, he.trans h, hw⟩

end Metalean.Checker.NbE
