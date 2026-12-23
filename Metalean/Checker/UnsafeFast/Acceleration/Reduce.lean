/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Extension

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable (F : FEnv) (ℓ : Nat)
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

def Accel.reduce (accel : Accel F) : Reduction F ℓ G := fun fe => do
  let pos ← match fe.appHead with
    | .const pos _ | .proj pos .. => pure pos
    | _ => failure
  let some run := accel.lookup pos | failure
  run ℓ G normalize fe

def applyOp {α : Type} [s : Acceleration.Signature Literal α] {f : α}
    (ps : s.Layout Nat) (pos : Nat) (inputs : List LiteralInput) (check : s.Guard)
    (h : OpSpec F f ps pos) :
    Reduction F ℓ G := fun fe => do
  match hhead : fe.appHead with
  | .const p #[] =>
    let .isTrue hp := decEq p pos | failure
    let args := (FExpr.spineAux [] fe).2
    guard (inputs.length == args.length)
    let ⟨xs, hxs⟩ ← OptionT.mk (reduceArgs F ℓ G normalize (.const pos #[]) inputs args)
    match hr : s.run encoding ps check (fun _ => f) xs with
    | none => OptionT.mk failure
    | some none => failure
    | some (some r) =>
      have hfe : FExpr.appList (.const pos #[]) args = fe := by
        rw [← hp, ← hhead]
        exact fe.appList_appHead []
      return ⟨r, hfe ▸ hxs.trans (.ofFEq fun {_ _} hF hE =>
        Acceleration.Signature.run_sound (f := fun _ => f) (check := check) (args := xs)
          (Q := fun e r => ∃ t, FEq _ e r t) (fun _ _ _ _ h => ⟨_, h⟩) (h.eq hF hE) hr)⟩
  | _ => failure

def Accel.register {F : FEnv} {α : Type} [s : Acceleration.Signature Literal α] {f : α}
    (accel : Accel F) (op : Op F f) (check : s.Guard := s.unrestricted) : Accel F :=
  let inputs := s.inputs (fun c => c.canonical) op.layout
  accel.insert op.pos {
    Valid F := OpSpec F f op.layout op.pos
    push _ fe h := ((⟨op.layout, op.pos, h⟩ : Op _ f).push fe).spec
    run F h ℓ G normalize := applyOp F ℓ G normalize op.layout op.pos inputs check h
  } op.spec

end Metalean.Checker.UnsafeFast
