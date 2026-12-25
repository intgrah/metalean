/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Operations

import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable {F : FEnv}

theorem FEnv.Denotes.pushInv {F F₀ : FEnv} {fe : FEntry} {ζ : Sigs} {E : Env ζ}
    (h : FEnv.Denotes F E) (heq : F = F₀.push fe) :
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (_ : Env.Prefix E₀ E), FEnv.Denotes F₀ E₀ := by
  induction h with
  | nil => exact absurd (congrArg PArray.size heq) (by simp)
  | @snoc F₁ ζ₁ E₁ fe₁ entry h₁ _ _ =>
    have hfes : F₁ = F₀ := (PArray.push_inj heq).1
    exact ⟨ζ₁, E₁, .step .refl, hfes ▸ h₁⟩

theorem FEnv.lt_size_of_getElem? {F : FEnv} {pos : Nat} {fe : FEntry} (h : F[pos]? = some fe) :
    pos < F.size :=
  PArray.lt_size_of_getElem? h

theorem FEnv.getElem?_push_of_getElem? {F : FEnv} {pos : Nat} {fe fe₀ : FEntry}
    (h : F[pos]? = some fe₀) :
    (F.push fe)[pos]? = some fe₀ := by
  simp [PArray.getElem?_push, Nat.ne_of_lt (FEnv.lt_size_of_getElem? h), h]

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {α : Type}

theorem FEq.map {a b t : FExpr} (pre : Env.Prefix E₁ E₂) :
    FEq E₁ a b t →
    FEq E₂ a b t
  | ⟨ha, hb, ht, d⟩ => ⟨ha.map pre, hb.map pre, ht.map pre, d.map pre⟩

theorem Valid.push {s : Acceleration.Signature Literal α} {ps : s.Layout Nat} (fe : FEntry)
    (h : Valid F s ps) : Valid (F.push fe) s ps := by
  induction h with
  | result h =>
    have ⟨_, hi⟩ := h
    exact .result ⟨_, FEnv.getElem?_push_of_getElem? hi⟩
  | arg h _ ih =>
    have ⟨_, hi⟩ := h
    exact .arg ⟨_, FEnv.getElem?_push_of_getElem? hi⟩ ih

def Op.push [Acceleration.Signature Literal α] {f : α} (op : Op F f) (fe : FEntry) :
    Op (F.push fe) f where
  layout := op.layout
  pos := op.pos
  spec := {
    valid := op.spec.valid.push fe
    opDef := by
      have ⟨_, _, h⟩ := op.spec.opDef
      exact ⟨_, _, FEnv.getElem?_push_of_getElem? h⟩
    eq := by
      intro ζ E hF hE
      have ⟨_, _, pre, h₀⟩ := hF.pushInv rfl
      refine (op.spec.eq h₀ (EnvWF.comap pre hE)).map id (fun _ _ => rfl) ?_
      exact fun _ _ _ _ h => FEq.map pre h }

end Metalean.Checker.UnsafeFast
