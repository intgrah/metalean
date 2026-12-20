/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Reduction

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Frontend.Intrinsic

open Relation

variable {ζ : Sigs}

abbrev HeadStep (E : Env ζ) :=
  ∀ {ℓ n : Nat}, (e : Expr ζ ℓ n) → Option {e' // E ⊢ e ⤳* e'}

variable {E : Env ζ} (headStep : HeadStep E) {ℓ : Nat}

inductive Evaluates {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Prop where
  | done {e} :
    headStep e = none →
    Evaluates e e
  | step {e₁ e₂ e₃} (h : E ⊢ e₁ ⤳* e₂) :
    headStep e₁ = some ⟨e₂, h⟩ →
    Evaluates e₂ e₃ →
    Evaluates e₁ e₃

def whnfCore {n : Nat} (e₁ : Expr ζ ℓ n) :
    Option {e₂ : Expr ζ ℓ n // Evaluates headStep e₁ e₂} :=
  match h : headStep e₁ with
  | none => some ⟨e₁, .done h⟩
  | some e₂ => do
    let e₃ ← whnfCore e₂.val
    pure ⟨e₃.val, .step e₂.property h e₃.property⟩
partial_fixpoint

namespace Evaluates

variable {headStep} {n : Nat} {e₁ e₂ e₃ : Expr ζ ℓ n}

theorem red (h : Evaluates headStep e₁ e₂) : E ⊢ e₁ ⤳* e₂ := by
  induction h with
  | done => exact .refl
  | step h _ _ ih => exact h.trans ih

theorem normal (h : Evaluates headStep e₁ e₂) : headStep e₂ = none := by
  induction h with
  | done h => exact h
  | step _ _ _ ih => exact ih

theorem complete (h : Evaluates headStep e₁ e₂) : whnfCore headStep e₁ = some ⟨e₂, h⟩ := by
  induction h with
  | done he =>
    rw [whnfCore]
    split
    · rfl
    · rename_i h
      cases he.symm.trans h
  | step _ he _ ih =>
    rw [whnfCore]
    split
    · rename_i h
      cases he.symm.trans h
    · rename_i e h
      obtain rfl := Option.some.inj (h.symm.trans he)
      simp [ih]

theorem unique (h₁ : Evaluates headStep e₁ e₂) (h₂ : Evaluates headStep e₁ e₃) : e₂ = e₃ :=
  congrArg Subtype.val (Option.some.inj (h₁.complete.symm.trans h₂.complete))

end Evaluates

end Metalean.Checker.Frontend.Intrinsic
