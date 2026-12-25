/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Model.Basic
public import Metalean.Syntax.Structure.Naturality
public import Metalean.Typing.Map
public import Metalean.Typing.Inductive.Choice

@[expose] public section

namespace Metalean

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ : Nat} (pre : Env.Prefix E₀ E)

def Interpretation.comap
    (R : ∀ {n}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    Interpretation E₀ ℓ where
  termEq Γ a b A := R (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs)
  choiceEq {_} Γ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ :=
    E[Γ.map pre.sigs] ⊢[R]
      [F₁.map pre.sigs; fd₁.map pre.sigs] q₁.map pre.sigs ≡
      [F₂.map pre.sigs; fd₂.map pre.sigs] q₂.map pre.sigs

scoped macro "map_rule " pre:ident ", " model:ident : tactic =>
  `(tactic|
    (simp -failIfUnchanged only [Interpretation.holds, Interpretation.holdsChoice, ↓ $model,
      ↓ Interpretation.comap] at *
     map_judgement $pre))

end Metalean
