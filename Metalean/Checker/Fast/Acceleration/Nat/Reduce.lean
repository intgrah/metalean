/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Operations
public import Metalean.Checker.Acceleration.Nat.Limit

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Fast

def natMaxSize : Nat := 128 * 1024 * 1024

variable {F : FEnv} {ℓ : Nat}

theorem RedSpec.zeroLit {G : FCtx} {p : Nat} {I : FInductive Nat.sig}
    (hfe : F[p]? = some (.inductive Nat.sig I)) :
    RedSpec F ℓ G (FExpr.zero p) (.natLit p 0) := by
  intro ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  rw [hd.unique (.zero hη)] at he ⊢
  exact ⟨_, .natLit hη, he⟩

def natLitExt (F : FEnv) (ℓ : Nat) (G : FCtx) : (fe₁ : FExpr) →
    Option ((nat num : Nat) × PLift (RedSpec F ℓ G fe₁ (.natLit nat num)))
  | .natLit nat num => some ⟨nat, num, ⟨RedSpec.refl _⟩⟩
  | .ctor pos s c ls ps as fds posFds =>
    if hzero : FExpr.ctor pos s c ls ps as fds posFds = FExpr.zero pos then
      match hfe : F[pos]? with
      | some (.inductive ι _) =>
        if hι : ι = Nat.sig then
          some ⟨pos, 0, ⟨by subst hι; rw [hzero]; exact RedSpec.zeroLit hfe⟩⟩
        else none
      | _ => none
    else none
  | _ => none

instance : Literal Nat where
  sig := Nat.sig
  type := FExpr.nat
  encode := FExpr.natLit
  decode p
    | .natLit q n => if h : q = p then some ⟨n, by subst q; rfl⟩ else none
    | _ => none
  canonical p F ℓ G e := do
    let ⟨q, n, ⟨h⟩⟩ ← natLitExt F ℓ G e
    guard (p == q)
    return ⟨.natLit q n, h⟩

theorem RedSpec.succLit {G : FCtx} {p : Nat} {I : FInductive Nat.sig}
    (hfe : F[p]? = some (.inductive Nat.sig I)) (num : Nat) :
    RedSpec F ℓ G (FExpr.succ p (.natLit p num)) (.natLit p (num + 1)) := by
  intro ζ E n Γ e₁ t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  rw [hd.unique (.succLit hη)] at he ⊢
  exact ⟨_, .natLit hη, he⟩

theorem RedSpec.succArg {G : FCtx} {p : Nat} {I : FInductive Nat.sig} {x y : FExpr}
    (hfe : F[p]? = some (.inductive Nat.sig I)) :
    RedSpec F ℓ G x y →
    RedSpec F ℓ G (FExpr.succ p x) (FExpr.succ p y) := by
  intro h ζ E n Γ e t hS hd he
  have ⟨ηNat, hη, _⟩ := hS.env.inductive hfe
  unfold FExpr.succ at hd
  cases hd with
  | @ctor _ _ _ _ _ ι η s c _ ls _ _ _ _ as ps fs rs hls hps has hfs hrs
      hη' hs hc hl hp ha hu hf hr =>
    cases hη.symm.trans hη'
    obtain rfl : s = 0 := Fin.ext hs
    obtain rfl : c = 1 := Fin.ext hc
    let a : IndArgs ζ ℓ n Nat.sig := ⟨ηNat, (⟦ls ·⟧), ps, as⟩
    have ⟨_, _, _, hposFds⟩ := Defeq.ctor_typed (a := a) (s := 0) (c := 1) hS.wf hS.ctxWF he
    have ⟨b, hb, hh⟩ := h hS (hr 0) (hposFds 0)
    have heq : E[Γ] ⊢ a.ctor 0 1 fs rs ≡ a.ctor 0 1 fs ![b] : a.ind 0 ![] := by typing
    have hd' : FExpr.Denotes E 0 (FExpr.succ p y) (a.ctor 0 1 fs ![b]) :=
      .ctor hls hps has hfs hrs hη hs hc hl hp ha hu hf (fun ⟨0, _⟩ => hb)
    exact ⟨_, hd', Defeq.retype hS.wf hS.ctxWF heq he⟩

variable (F ℓ)

def isNat (pos : Nat) : Bool :=
  match F[pos]? with
  | some (.inductive ι _) => decide (ι = Nat.sig)
  | _ => false

def succForm (G : FCtx) : (fe₁ : FExpr) → Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂}
  | .natLit nat (num + 1) =>
    let ⟨fe₂, h⟩ := litToCtor F G.size (.natLit nat (num + 1))
    some ⟨fe₂, RedSpec.ofRed h⟩
  | .ctor pos 0 1 ls ps as fds posFds =>
    if isNat F pos ∧ posFds.size = 1 then
      some ⟨.ctor pos 0 1 ls ps as fds posFds, RedSpec.refl _⟩
    else none
  | _ => none

def reduceSucc (G : FCtx) (normalize : Acceleration.RewriteM (CheckM F ℓ) (RedSpec F ℓ G)) :
    (fe₁ : FExpr) → CheckM F ℓ (Option {fe₂ : FExpr // RedSpec F ℓ G fe₁ fe₂})
  | .ctor pos s c ls ps as fds posFds => do
    let some z := (posFds[0]? : Option FExpr) | return none
    match hfe : F[pos]?,
        hsucc : FExpr.ctor pos s c ls ps as fds posFds == FExpr.succ pos z with
    | some (.inductive ι _), true =>
      if hι : ι = Nat.sig then
        let ⟨z₂, hz₂⟩ ← normalize z
        let some ⟨nat, num, ⟨hz₃⟩⟩ := natLitExt F ℓ G z₂ | return none
        if hp : nat = pos then
          Acceleration.Nat.Limit.check natMaxSize (num + 1)
          return some ⟨.natLit pos (num + 1), by
            subst hι hp
            rw [eq_of_beq hsucc]
            exact RedSpec.trans ((RedSpec.trans hz₂ hz₃).succArg hfe)
              (RedSpec.succLit hfe num)⟩
        else return none
      else return none
    | _, _ => return none
  | _ => return none

def isDefEqOffset (G : FCtx)
    (compare : (a b : FExpr) → CheckM F ℓ (PLift (DefEqSpec F ℓ G a b))) (fe₁ fe₂ : FExpr) :
    CheckM F ℓ (Option (PLift (DefEqSpec F ℓ G fe₁ fe₂))) := do
  match natLitExt F ℓ G fe₁, natLitExt F ℓ G fe₂ with
  | some ⟨nat₁, num₁, ⟨h₁⟩⟩, some ⟨nat₂, num₂, ⟨h₂⟩⟩ =>
    if h : nat₁ = nat₂ ∧ num₁ = num₂ then
      return some ⟨DefEqSpec.ofRedSpec h₁ h₂ (h.1 ▸ h.2 ▸ DefEqSpec.refl (.natLit nat₁ num₁))⟩
    failure
  | _, _ => pure ()
  match succForm F ℓ G fe₁, succForm F ℓ G fe₂ with
  | some ⟨fe₃, h₃⟩, some ⟨fe₄, h₄⟩ =>
    let ⟨h⟩ ← compare fe₃ fe₄
    return some ⟨h.ofRedSpec h₃ h₄⟩
  | _, _ => return none

end Metalean.Checker.Fast
