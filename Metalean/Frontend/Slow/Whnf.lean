/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Guard
public import Metalean.Syntax.Reduction

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Frontend.Slow

open Relation

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

def iotaStep {n : Nat} {ι : IndSig} (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) :
    (maj : Expr ζ ℓ n) → Option {e : Expr ζ ℓ n // E ⊢ F.apply s is maj ⤳ e}
  | .ctor (ι := κ) η t _ ls ps as _ _ => do
    let ⟨rfl⟩ ← guardProof (ι = κ)
    let ⟨rfl⟩ ← guardProof (F.args.head = η)
    let ⟨rfl⟩ ← guardProof (s = t)
    guard ((E.get F.args.head).block.level{F.args.levels} ≠ .zero ∨ F.args = ⟨F.args.head, ls, ps, as⟩)
    pure ⟨_, .iota⟩
  | _ => none

def projStep {n : Nat} (idx : Nat) :
    (maj : Expr ζ ℓ n) → Option {e : Expr ζ ℓ n // E ⊢ .proj idx maj ⤳ e}
  | .ctor (ι := ι) _ s c _ _ _ _ _ =>
    match h : (ι.ctors s c).field? idx with
    | some f => by
      obtain rfl := CtorSig.index_of_field? h
      exact some ⟨_, .proj⟩
    | none => none
  | _ => none

def quotIotaStep {n : Nat} (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ)
    (α r β f h : Expr ζ ℓ n) : (a : Expr ζ ℓ n) →
    Option {e : Expr ζ ℓ n // E ⊢ .quotLift η l₁ l₂ α r β f h a ⤳ e}
  | .quotMk η' _ _ _ _ => do
    let ⟨rfl⟩ ← guardProof (η' = η)
    pure ⟨_, .quotIota⟩
  | _ => none

def betaStep {n : Nat} (a : Expr ζ ℓ n) :
    (f : Expr ζ ℓ n) → Option {e : Expr ζ ℓ n // E ⊢ .app f a ⤳ e}
  | .lam _ _ => some ⟨_, .beta⟩
  | _ => none

def headStep {n : Nat} :
    (e₁ : Expr ζ ℓ n) → Option {e₂ : Expr ζ ℓ n // E ⊢ e₁ ⤳ e₂}
  | .app f a =>
    betaStep E a f <|> (headStep f).map fun ⟨_, h⟩ => ⟨_, .frame (K := .app a) h⟩
  | .const (kind := .def) _ _ => some ⟨_, .delta⟩
  | .proj idx maj =>
    projStep E idx maj <|> (headStep maj).map fun ⟨_, h⟩ => ⟨_, .frame (K := .proj idx) h⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, mins, qs⟩ is maj =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, mins, qs⟩
    if u = .zero then none
    else iotaStep E F s is maj <|>
      if (E.get η).block.level{ls} = .zero then none
      else (headStep maj).map fun ⟨_, h⟩ =>
        ⟨_, .frame (K := .recr F s is) h⟩
  | .letE _ _ _ => some ⟨_, .zeta⟩
  | .quotLift η l₁ l₂ α r β f h a =>
    quotIotaStep E η l₁ l₂ α r β f h a <|>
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

end Metalean.Frontend.Slow
