/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Operations
import Metalean.Typing.Map
import Metalean.Typing.Context

@[expose] public section

namespace Metalean.Checker.Fast

open CategoryTheory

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

theorem FEq.map {a b t : FExpr} (pre : E₁.as ⟶ E₂.as) (h : FEq E₁ a b t) :
    FEq E₂ a b t where
  noProjLeft := h.noProjLeft
  noProjRight := h.noProjRight
  noProjType := h.noProjType
  defeq {ℓ n} Γ := by
    have ⟨_, _, _, ha, hb, ht, d⟩ := h.defeq (ℓ := ℓ) .nil
    exact ⟨_, _, _, (ha.map pre).wkClosed n, (hb.map pre).wkClosed n, (ht.map pre).wkClosed n,
      (d.map pre).wkClosed⟩

theorem Signature.Valid.push {s : Signature α} {ps : s.Layout} (fe : FEntry)
    (h : s.Valid F ps) : s.Valid (F.push fe) ps := by
  induction h with
  | result h =>
    have ⟨_, hi⟩ := h
    exact .result ⟨_, FEnv.getElem?_push_of_getElem? hi⟩
  | arg h _ ih =>
    have ⟨_, hi⟩ := h
    exact .arg ⟨_, FEnv.getElem?_push_of_getElem? hi⟩ ih

theorem Signature.Simulates.map {s : Signature α} {ps : s.Layout} {e : FExpr} {f : α}
    (pre : Env.Prefix E₁ E₂) (h : s.Simulates E₁ ps e f) : s.Simulates E₂ ps e f := by
  induction s generalizing e with
  | result => exact FEq.map pre h
  | arg _ _ ih => exact fun x => ih (h x)

def Op.push [Represented α] {f : α} (op : Op F f) (fe : FEntry) : Op (F.push fe) f where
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
      exact (op.spec.eq h₀ (EnvWF.comap pre hE)).map pre }

def Accel.push (accel : Accel F) (fe : FEntry) : Accel (F.push fe) where
  entries := accel.entries
  sound := by
    intro pos op ho args r hr ζ E hF hE
    have ⟨_, _, pre, h₀⟩ := hF.pushInv rfl
    have ⟨t, h⟩ := accel.sound pos op ho args r hr h₀ (EnvWF.comap pre hE)
    exact ⟨t, h.map pre⟩

end Metalean.Checker.Fast
