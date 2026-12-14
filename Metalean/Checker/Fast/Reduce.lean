/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Operations
public import Metalean.Checker.Fast.CheckLevel

@[expose] public section

namespace Metalean.Checker.Fast

open Frontend (Failure)

/-- 128 MiB -/
def natMaxSize : Nat := 128 * 1024 * 1024

def natScalarBound : Nat := 2 ^ 63

def natSizeInBytes (num : Nat) : Nat :=
  if num < natScalarBound then 8 else (num.log2 + 64) / 64 * 8

def bounded (num : Nat) : Except Failure Unit :=
  if natSizeInBytes num > natMaxSize then throw (.reject .natSize) else pure ()

def Hints.compare : Export.Hints → Export.Hints → Ordering
  | .regular h₁, .regular h₂ => if h₁ = h₂ then .eq else if h₁ > h₂ then .lt else .gt
  | .opaque, .opaque | .abbrev, .abbrev => .eq
  | .opaque, _ => .gt
  | _, .opaque => .lt
  | .abbrev, _ => .lt
  | _, .abbrev => .gt

variable (F : FEnv) (ℓ : Nat) (hints : PArray Export.Hints)

def isBoolTrue : FExpr → Bool
  | .ctor b 0 1 #[] #[] #[] #[] =>
    match F[b]? with
    | some (.inductive ι _) => decide (ι = Bool.sig)
    | _ => false
  | _ => false

def powBounded (base exponent : Nat) : Except Failure Unit :=
  if exponent ≥ 2 ^ 32 then throw (.reject .natSize)
  else if base > 1 && exponent ≠ 0 && natSizeInBytes base > natMaxSize / exponent then
    throw (.reject .natSize)
  else pure ()

def shiftLeftBounded (base shift : Nat) : Except Failure Unit :=
  if base ≠ 0 && shift > 8 * natMaxSize then throw (.reject .natSize)
  else bounded (base <<< shift)

variable (G : FCtx) (normalize : (e : FExpr) → CheckM F ℓ { r : FExpr // RedSpec F ℓ G e r })

def reduceArgs (f : FExpr) (inputs : List LiteralInput) :
    (args : List FExpr) →
    CheckM F ℓ (Option { xs : List FExpr // RedSpec F ℓ G (.appList f args) (.appList f xs) })
  | [] => pure (some ⟨[], RedSpec.refl _⟩)
  | a :: args => do
    let accept :: rest := inputs | return none
    let ⟨b, hb⟩ ← normalize a
    let some ⟨x, hx⟩ := accept F ℓ G b | return none
    let some ⟨xs, hxs⟩ ← reduceArgs (.app f x) rest args | return none
    return some ⟨x :: xs, ((RedSpec.arg (hb.trans hx)).appList args).trans hxs⟩

def Accel.reduce (accel : Accel F) (fe : FExpr) :
    CheckM F ℓ (Option { r : FExpr // RedSpec F ℓ G fe r }) := do
  match hhead : fe.appHead with
  | .const pos #[] =>
    let some ⟨op, hop⟩ := accel.entries[pos]?.attach | return none
    let args := (FExpr.spineAux [] fe).2
    unless op.inputs.length == args.length do return none
    let some ⟨xs, hxs⟩ ← reduceArgs F ℓ G normalize (.const pos #[]) op.inputs args | return none
    match hr : op.run xs with
    | .error err => throw err
    | .ok none => return none
    | .ok (some r) =>
      have hfe : FExpr.appList (.const pos #[]) args = fe := by
        rw [← hhead]
        exact fe.appList_appHead []
      return some ⟨r, hfe ▸ hxs.trans ((accel.sound pos op hop).reduce hr)⟩
  | _ => return none

def isNat (pos : Nat) : Bool :=
  match F[pos]? with
  | some (.inductive ι _) => decide (ι = Nat.sig)
  | _ => false

def succForm (G : FCtx) : (fe₁ : FExpr) → Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}
  | .natLit nat (num + 1) =>
    let ⟨fe₂, h⟩ := litToCtor F G.size (.natLit nat (num + 1))
    some ⟨fe₂, RedSpec.ofRed h⟩
  | .ctor pos 0 1 ls ps fds recFds =>
    if isNat F pos ∧ recFds.size = 1 then
      some ⟨.ctor pos 0 1 ls ps fds recFds, RedSpec.refl _⟩
    else none
  | _ => none

def isDelta : FExpr → Option (Nat × Export.Hints)
  | .const pos ls =>
    match F[pos]? with
    | some (.def nlevels _ _) => if ls.size = nlevels then some (pos, hints[pos]?.getD .opaque) else none
    | _ => none
  | .app f _ => isDelta f
  | _ => none

end Metalean.Checker.Fast
