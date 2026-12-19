/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Quot.Relevance
public import Metalean.Normalisation.Coherence
public import Metalean.Normalisation.Renaming
public import Metalean.Typing.Env.Defs

import Metalean.Injectivity.Inversion
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a b A B : Expr ζ ℓ n}

set_option hygiene false in
scoped notation:65 E "[" Γ "]" " ⊢ " a:66 " ↠ " b:66 => Heads E Γ a b

judgement Heads (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a whnf
  ──────────────────── refl {a : Expr ζ ℓ n}
  E[Γ] ⊢ a ↠ a

  E[Γ] ⊢ a ↝ b
  E[Γ] ⊢ a ≡ b : A
  E[Γ] ⊢ b ↠ c
  ──────────────────── step {a b c A}
  E[Γ] ⊢ a ↠ c

namespace Heads

theorem reduct (h : E[Γ] ⊢ a ↠ b) :
    Relation.ReflTransGen (Step E Γ) a b ∧ E[Γ] ⊢ b whnf := by
  induction h with
  | refl hw => exact ⟨.refl, hw⟩
  | step hs _ _ ih => exact ⟨.head hs ih.1, ih.2⟩

theorem map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ↠ b) :
    E[Δ] ⊢ a.subst σ ↠ b.subst σ := by
  induction h with
  | refl hw => exact .refl (hw.map hσ)
  | step hs he _ ih => exact .step (hs.map hσ) (he.substitution hσ.typed) ih

theorem here (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ a ↠ b : A := by
  induction h with
  | refl hw => exact .refl hw ha
  | step hs he _ ih =>
    have he := he.retype hE hΓ ha
    exact .step hs he (ih he.right)

theorem target (h : E[Γ] ⊢ a ↠ b) : E[Γ] ⊢ b ↠ b :=
  .refl h.reduct.2

theorem unique (h₁ : E[Γ] ⊢ a ↠ A) (h₂ : E[Γ] ⊢ a ↠ B) : A = B :=
  reduct_unique h₁.reduct.1 h₁.reduct.2 h₂.reduct.1 h₂.reduct.2

end Heads

abbrev Candidates (ζ : Sigs) (ℓ n : Nat) := Expr ζ ℓ n → Prop

end

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

structure Terms (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    (P : Candidates ζ ℓ n) (a : Expr ζ ℓ n) : Prop where
  typed : E[Γ] ⊢ a : A
  rel : P a

abbrev Domain (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :=
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → Candidates ζ ℓ m

abbrev Codomain (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :=
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
    Embedding E Γ Δ σ → Expr ζ ℓ m → Candidates ζ ℓ m

structure FunctionTerms (P : Domain E Γ) (Q : Codomain E Γ) (f : Expr ζ ℓ n) : Prop where
  head : ∃ f₀, E[Γ] ⊢ f ↠ f₀
  app : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    {a}, P hσ a → Q hσ a (.app (f.subst σ) a)

judgement NeutralTerms (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Candidates ζ ℓ n where

  E[Γ] ⊢ a ↠ b
  E[Γ] ⊢ b ⇓ₙₑ z : A
  ──────────────────── intro {a b A} {z : Form E ℓ n .neutral}
  NeutralTerms E Γ a

judgement QuotTerms (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot)
    (u : Level ℓ) (α r : Form E ℓ n .normal) (P : Candidates ζ ℓ n) : Candidates ζ ℓ n where

  NeutralTerms E Γ a
  ──────────────────── neutral {a}
  QuotTerms E Γ η u α r P a

  E[Γ] ⊢ a ↠ .quotMk η u α₀ r₀ b
  E[Γ] ⊢ α₀ ⇓ α : .sort u
  E[Γ] ⊢ r₀ ⇓ r : Quot.relType α₀
  E[Γ] ⊢ b ⇓ b' : α₀
  P b
  ──────────────────── mk {a α₀ r₀ b} {b' : Form E ℓ n .normal}
  QuotTerms E Γ η u α r P a

end Metalean.Normalisation
