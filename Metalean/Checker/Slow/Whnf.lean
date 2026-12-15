/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.DecEq
public import Metalean.Typing.Context
public import Metalean.Control
public import Metalean.Syntax.Reduction
import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Slow

open Relation

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

def iotaStep {n : Nat} {ι : IndSig} (η₁ : Head ζ (.inductive ι)) (s₁ : Fin ι.nsorts)
    (ls₁ : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (ps₁ : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
    (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s₁) → Expr ζ ℓ n) :
    (maj : Expr ζ ℓ n) →
    Except Failure {e : Expr ζ ℓ n // E ⊢ .recr η₁ s₁ ls₁ l ps₁ ms mins is maj ⤳ e}
  | .ctor η₂ s₂ _ ls₂ ps₂ _ _ => do
    let ⟨rfl, rfl⟩ ← η₂.indDecEq? η₁
    let ⟨rfl⟩ ← guardProofOr (s₂ = s₁) (.reject .notDefEq)
    let _ ← guardProofOr ((E.get η₂).block.level{ls₁} ≠ .zero ∨
      ls₁ = ls₂ ∧ ∀ p, ((ps₁ p).decEq? (ps₂ p)).isOk = true) (.reject .notDefEq)
    pure ⟨_, .iota⟩
  | _ => throw (.reject .notDefEq)

def quotIotaStep {n : Nat} (η : Head ζ .quot) (l₁ l₂ : Level ℓ)
    (α r β f h : Expr ζ ℓ n) : (a : Expr ζ ℓ n) →
    Except Failure {e : Expr ζ ℓ n // E ⊢ .quotLift η l₁ l₂ α r β f h a ⤳ e}
  | .quotMk η' _ _ _ _ => do
    let ⟨rfl⟩ ← guardProofOr (η' = η) (.reject .notDefEq)
    pure ⟨_, .quotIota⟩
  | _ => throw (.reject .notDefEq)

def betaStep {n : Nat} (a : Expr ζ ℓ n) :
    (f : Expr ζ ℓ n) → Option {e : Expr ζ ℓ n // E ⊢ .app f a ⤳ e}
  | .lam _ _ => some ⟨_, .beta⟩
  | _ => none

def headStep {n : Nat} :
    (e₁ : Expr ζ ℓ n) → Option {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳ e₂}
  | .app f a =>
    betaStep E a f <|> (headStep f).map fun ⟨_, h⟩ => ⟨_, .frame (K := .app a) h⟩
  | .const (kind := .def) _ _ => some ⟨_, .delta⟩
  | .recr η s ls l ps ms mins is maj =>
    if l = .zero then none
    else (iotaStep E η s ls l ps ms mins is maj).toOption <|>
      if (E.get η).block.level{ls} = .zero then none
      else (headStep maj).map fun ⟨_, h⟩ =>
        ⟨_, .frame (K := .recr η s ls l ps ms mins is) h⟩
  | .letE _ _ _ => some ⟨_, .zeta⟩
  | .quotLift η l₁ l₂ α r β f h a =>
    (quotIotaStep E η l₁ l₂ α r β f h a).toOption <|>
      (headStep a).map fun ⟨_, ha⟩ => ⟨_, .frame (K := .quotLift η l₁ l₂ α r β f h) ha⟩
  | _ => none

inductive Evaluates {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Prop where
  | done {e} :
    headStep E e = none →
    Evaluates e e
  | step {e₁ e₂ e₃} (h : E ⊢ e₁ ⤳ e₂) :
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
  | step h _ _ ih => exact .head h ih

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

end Metalean.Checker.Slow
