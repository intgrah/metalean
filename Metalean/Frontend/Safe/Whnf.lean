/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Safe.Reduce

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Frontend.Safe

open Relation
open Checker.Safe (headStep)

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

inductive Evaluates {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Prop where
  | done {e} :
    headStep E e = none →
    Evaluates e e
  | step {e₁ e₂ e₃} (h : E ⊢ e₁ ⤳* e₂) :
    headStep E e₁ = some ⟨e₂, h⟩ →
    Evaluates e₂ e₃ →
    Evaluates e₁ e₃

def whnfCore {n : Nat} (e₁ : Expr ζ ℓ n) :
    Option {e₂ : Expr ζ ℓ n // Evaluates E e₁ e₂} :=
  match h : headStep E e₁ with
  | none => some ⟨e₁, .done h⟩
  | some e₂ => do
    let e₃ ← whnfCore e₂.val
    pure ⟨e₃.val, .step e₂.property h e₃.property⟩
partial_fixpoint

namespace Evaluates

variable {E} {n : Nat} {e₁ e₂ e₃ : Expr ζ ℓ n}

theorem red (h : Evaluates E e₁ e₂) : E ⊢ e₁ ⤳* e₂ := by
  induction h with
  | done => exact .refl
  | step h _ _ ih => exact h.trans ih

theorem normal (h : Evaluates E e₁ e₂) : headStep E e₂ = none := by
  induction h with
  | done h => exact h
  | step _ _ _ ih => exact ih

theorem complete (h : Evaluates E e₁ e₂) : whnfCore E e₁ = some ⟨e₂, h⟩ := by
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

theorem unique (h₁ : Evaluates E e₁ e₂) (h₂ : Evaluates E e₁ e₃) : e₂ = e₃ :=
  congrArg Subtype.val (Option.some.inj (h₁.complete.symm.trans h₂.complete))

end Evaluates

end Metalean.Frontend.Safe
