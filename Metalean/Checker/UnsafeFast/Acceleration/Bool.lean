/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Operations

@[expose] public section

namespace Metalean.Checker.UnsafeFast

instance : Literal Bool where
  sig := Bool.sig
  type := FExpr.bool
  encode := FExpr.boolLit
  decode p e :=
    if h : e = FExpr.boolLit p true then some ⟨true, h⟩
    else if h : e = FExpr.boolLit p false then some ⟨false, h⟩
    else none

variable (F : FEnv)

def isBoolTrue : FExpr → Bool
  | .ctor b 0 1 #[] #[] #[] #[] #[] =>
    match F[b]? with
    | some (.inductive ι _) => decide (ι = Bool.sig)
    | _ => false
  | _ => false

def isDefEqTrue (ℓ : Nat) (G : FCtx)
    (normalize : Acceleration.RewriteM (CheckM F ℓ) (RedSpec F ℓ G)) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  if fe₁.fvarRange == 0 && isBoolTrue F fe₂ then
    let ⟨fe₃, hr⟩ ← normalize fe₁
    if heq : fe₃ = fe₂ then
      return some ⟨DefEqSpec.ofRedSpec hr (RedSpec.refl fe₂) (heq ▸ DefEqSpec.refl fe₃)⟩
  return none

end Metalean.Checker.UnsafeFast
