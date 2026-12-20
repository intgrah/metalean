/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Init.Data.Erased
public import Metalean.Checker.Acceleration.Intrinsic.Conversion
public import Metalean.NormalForm.Evaluation

@[expose] public section

namespace Metalean.Checker.Shared

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

inductive View (ζ : Sigs) (V : Nat → Nat → Type) (ℓ n : Nat) where
  | pi (A : Expr ζ ℓ n) (B : V ℓ (n + 1))
  | atom (t : Expr ζ ℓ n) (h : ∀ A B, t ≠ .forallE A B)

noncomputable def View.denote {V : Nat → Nat → Type} (d : V ℓ (n + 1) → Expr ζ ℓ (n + 1)) :
    View ζ V ℓ n → Expr ζ ℓ n
  | .pi A B => .forallE A (d B)
  | .atom t _ => t

class Engine (E : Env ζ) where
  V : Nat → Nat → Type
  meaning : Erased (∀ {ℓ n : Nat}, V ℓ n → Expr ζ ℓ n)
  realize {ℓ n : Nat} (v : V ℓ n) : {t // t = meaning.out v}
  term {ℓ n : Nat} (t : Expr ζ ℓ n) : V ℓ n
  closed {ℓ n : Nat} (t : Expr ζ ℓ 0) : V ℓ n
  pi {ℓ n : Nat} (A : Expr ζ ℓ n) (B : V ℓ (n + 1)) : V ℓ n
  inst {ℓ n m : Nat} (B : V ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m) : V ℓ n
  term_eq : ∀ {ℓ n} (t : Expr ζ ℓ n), meaning.out (term t) = t
  closed_eq : ∀ {ℓ n} (t : Expr ζ ℓ 0), meaning.out (closed (n := n) t) = t.wkClosed
  pi_eq : ∀ {ℓ n} (A : Expr ζ ℓ n) (B : V ℓ (n + 1)),
    meaning.out (pi A B) = .forallE A (meaning.out B)
  inst_eq : ∀ {ℓ n m} (B : V ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m),
    meaning.out (inst B σ a) = (meaning.out B).inst (a.subst σ)
  force {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (v : V ℓ n) (ht : E[Γ] ⊢ meaning.out v typ) :
    {w : View ζ V ℓ n // (E[Γ] ⊢ meaning.out v ≡ w.denote meaning.out typ) ∧
      E[Γ] ⊢ w.denote meaning.out whnf}
  equal {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (v : V ℓ n) (t : Expr ζ ℓ n) (hv : E[Γ] ⊢ meaning.out v typ) (ht : E[Γ] ⊢ t typ) :
    Decidable (E[Γ] ⊢ meaning.out v ≡ t typ)
  defeq {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (t x y : Expr ζ ℓ n) (hx : E[Γ] ⊢ x : t) (hy : E[Γ] ⊢ y : t) :
    Decidable (E[Γ] ⊢ x ≡ y : t)

variable [k : Engine E] {e t : Expr ζ ℓ n}

abbrev Inferred (E : Env ζ) [k : Engine E] (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) :=
  DecidableExists fun v : k.V ℓ n => E[Γ] ⊢ e : k.meaning.out v

theorem represented (h : E[Γ] ⊢ e : t) : ∃ v, E[Γ] ⊢ e : k.meaning.out v :=
  ⟨k.term t, by rw [k.term_eq]; exact h⟩

def inferred (t : Expr ζ ℓ n) (h : E[Γ] ⊢ e : t) : Inferred E Γ e :=
  .isTrue (k.term t) (by rw [k.term_eq]; exact h)

def inferOf {p : Prop} (inv : ∀ {t}, E[Γ] ⊢ e : t → p)
    (f : p → {t // E[Γ] ⊢ e : t}) : Decidable p → Inferred E Γ e
  | .isFalse hn => .isFalse fun ⟨_, h⟩ => hn (inv h)
  | .isTrue h => inferred (f h).val (f h).property

end Metalean.Checker.Shared
