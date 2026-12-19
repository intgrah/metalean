/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Eq
public import Metalean.Typing.Defs

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Quot

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

variable {α α' : Expr ζ ℓ n} {u : Level ℓ}

theorem relType_congr :
    E[Γ] ⊢ α ≡ α' : .sort u →
    E[Γ] ⊢ relType α ≡ relType α' : .sort (.imax u (.imax u .one)) := by
  intro hα
  typing

variable {η : Head ζ .init_quot} {l : Level ℓ} {α r β f : Expr ζ ℓ n}

theorem minorType_congr {α' r' β' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort l →
    E[Γ] ⊢ r ≡ r' : relType α →
    E[Γ] ⊢ β ≡ β' : motiveType η l α r →
    E[Γ] ⊢ minorType η l α r β ≡ minorType η l α' r' β' : .prop := by
  intro hα hr hβ
  typing

theorem compatType_congr {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block) {u l : Level ℓ} {α r β f α' r' β' f' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort u →
    E[Γ] ⊢ r ≡ r' : relType α →
    E[Γ] ⊢ β ≡ β' : .sort l →
    E[Γ] ⊢ f ≡ f' : .forallE α β.wk →
    E[Γ] ⊢ compatType ηeq l α r β f ≡ compatType ηeq l α' r' β' f' : .prop := by
  intro hα hr hβ hf
  typing

end Metalean.Quot
