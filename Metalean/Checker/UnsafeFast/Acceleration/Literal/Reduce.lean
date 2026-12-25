/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Bool
public import Metalean.Checker.UnsafeFast.Acceleration.Reduce
public import Metalean.Checker.UnsafeFast.Acceleration.Nat.Reduce

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable (F : FEnv) (ℓ : Nat) (G : FCtx)

def reduceLiteral (accel : Accel F) (normalize : Acceleration.RewriteM (CheckM F ℓ)
    (RedSpec F ℓ G)) :
    (fe₁ : FExpr) → CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂})
  | .app f a => (accel.reduce F ℓ G normalize (.app f a)).run
  | .const pos ls => (accel.reduce F ℓ G normalize (.const pos ls)).run
  | e => reduceSucc F ℓ G normalize e

def compareLiterals :
    (fe₁ fe₂ : FExpr) → CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂)))
  | .natLit p₁ num₁, .natLit p₂ num₂ => do
    if h : p₁ = p₂ ∧ num₁ = num₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    failure
  | .strLit P₁ str₁, .strLit P₂ str₂ => do
    if h : P₁ = P₂ ∧ str₁ = str₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    failure
  | .byteArrayLit P₁ bs₁, .byteArrayLit P₂ bs₂ => do
    if h : P₁ = P₂ ∧ bs₁ = bs₂ then return some ⟨h.1 ▸ h.2 ▸ DefEqSpec.refl _⟩
    failure
  | _, _ => pure none

end Metalean.Checker.UnsafeFast
