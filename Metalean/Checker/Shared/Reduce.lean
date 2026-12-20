/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Guard
public import Metalean.Level.Quot.Relevance
public import Metalean.Syntax.Reduction

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ : Sigs} (E : Env ζ) {ℓ : Nat}

local instance (u : Level ℓ) : Decidable (u = .zero) :=
  decidable_of_iff _ (Level.eval_eq_zero_iff (ν := fun _ => 1) (fun _ => Nat.one_ne_zero) u)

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

theorem spineRed {n : Nat} {x y : Expr ζ ℓ n} (args : List (Expr ζ ℓ n)) (h : E ⊢ x ⤳* y) :
    E ⊢ x.appList args ⤳* y.appList args := by
  induction args generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (WHRedS.frame (.app a) h)

def consume {n m : Nat} (σ : Subst ζ ℓ m n) :
    (e : Expr ζ ℓ m) → ∀ args, {y // E ⊢ (e.subst σ).appList args ⤳* y}
  | .lam t b => fun
    | [] => ⟨_, .refl⟩
    | a :: args =>
      let ⟨y, h⟩ := consume (σ.extend a) b args
      ⟨y, by
        rw [← Expr.inst_subst_lift] at h
        exact (spineRed E args (.single .beta)).trans h⟩
  | .letE t v b => fun args =>
    let ⟨y, h⟩ := consume (σ.extend (v.subst σ)) b args
    ⟨y, by
      rw [← Expr.inst_subst_lift] at h
      exact (spineRed E args (.single .zeta)).trans h⟩
  | e => fun _ => ⟨_, .refl⟩

def betaStep {n : Nat} (t : Expr ζ ℓ n) (b : Expr ζ ℓ (n + 1)) :
    (args : List (Expr ζ ℓ n)) → Option {y // E ⊢ (.lam t b : Expr ζ ℓ n).appList args ⤳* y}
  | [] => none
  | a :: args =>
    let ⟨y, h⟩ := consume E (Subst.id.extend a) b args
    some ⟨y, (spineRed E args (.single .beta)).trans h⟩

def spineStep {n : Nat} (args : List (Expr ζ ℓ n)) :
    (e : Expr ζ ℓ n) → Option {y // E ⊢ e.appList args ⤳* y}
  | .app f a => spineStep (a :: args) f
  | .lam t b => betaStep E t b args
  | .const (kind := .def) η ls =>
    let d := E.find η
    let ⟨y, h⟩ := consume E Fin.elim0 ((d.2.1.defValue.map d.2.2){ls} : Expr ζ ℓ 0) args
    some ⟨y, by
      rw [Expr.subst_closed, ← Entry.defValue_map] at h
      exact (spineRed E args (.single .delta)).trans h⟩
  | .proj idx maj =>
    ((projStep E idx maj).map fun ⟨_, h⟩ => ⟨_, spineRed E args (.single h)⟩) <|>
      (spineStep [] maj).map fun ⟨_, h⟩ => ⟨_, spineRed E args (WHRedS.frame (.proj idx) h)⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, mins, qs⟩ is maj =>
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, mins, qs⟩
    if u = .zero then none
    else ((iotaStep E F s is maj).map fun ⟨_, h⟩ => ⟨_, spineRed E args (.single h)⟩) <|>
      if (E.find η).2.1.block.level{ls} = .zero then none
      else (spineStep [] maj).map fun ⟨_, h⟩ =>
        ⟨_, spineRed E args (WHRedS.frame (.recr F s is) h)⟩
  | .letE _ v b =>
    let ⟨y, h⟩ := consume E (Subst.id.extend v) b args
    some ⟨y, (spineRed E args (.single .zeta)).trans h⟩
  | .quotLift η l₁ l₂ α r β f h a =>
    ((quotIotaStep E η l₁ l₂ α r β f h a).map fun ⟨_, ha⟩ => ⟨_, spineRed E args (.single ha)⟩) <|>
      (spineStep [] a).map fun ⟨_, ha⟩ =>
        ⟨_, spineRed E args (WHRedS.frame (.quotLift η l₁ l₂ α r β f h) ha)⟩
  | _ => none

def headStep {n : Nat} (x : Expr ζ ℓ n) : Option {y // E ⊢ x ⤳* y} :=
  spineStep E [] x

end Metalean.Checker.Shared
