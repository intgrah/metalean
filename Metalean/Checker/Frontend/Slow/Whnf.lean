/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Guard
public import Metalean.Checker.Frontend.Intrinsic.Whnf

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Frontend.Slow

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

def iotaStep {n : Nat} {ι : IndSig} (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) :
    (maj : Expr ζ ℓ n) → Option {e : Expr ζ ℓ n // E ⊢ F.apply s is maj ⤳ e}
  | .ctor (ι := κ) η t _ ls ps as _ _ => do
    let ⟨rfl⟩ ← guardProof (ι = κ)
    let ⟨rfl⟩ ← guardProof (F.args.head = η)
    let ⟨rfl⟩ ← guardProof (s = t)
    guard ((E.get F.args.head).block.level{F.args.levels} ≠ .zero ∨ F.args =
      ⟨F.args.head, ls, ps, as⟩)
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

def projectionStep : Intrinsic.HeadStep E :=
  fun e => (headStep E e).map fun ⟨e', h⟩ => ⟨e', .single h⟩

end Metalean.Checker.Frontend.Slow
