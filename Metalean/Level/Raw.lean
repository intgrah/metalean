/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Inst
public import Metalean.Level.Nat

@[expose] public section

namespace Metalean

abbrev Param ℓ := Fin ℓ

instance {ℓ : Nat} (p : Param ℓ → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  inferInstanceAs (Decidable (∀ x : Fin ℓ, p x))

inductive RawLevel (ℓ : Nat) where
  | zero
  | succ (l : RawLevel ℓ)
  | max (l₁ l₂ : RawLevel ℓ)
  | imax (l₁ l₂ : RawLevel ℓ)
  | param (p : Param ℓ)
deriving DecidableEq, Hashable

namespace RawLevel

variable {ℓ ℓ₁ ℓ₂ : Nat}

def one : RawLevel ℓ := succ zero

variable (ν : Param ℓ → Nat) in
def eval : RawLevel ℓ → Nat
  | zero => 0
  | succ u => u.eval + 1
  | max u₁ u₂ => Nat.max u₁.eval u₂.eval
  | imax u₁ u₂ => Nat.imax u₁.eval u₂.eval
  | param p => ν p

@[simp] theorem eval_zero (ν : Param ℓ → Nat) : eval ν zero = 0 := rfl

@[simp] theorem eval_succ (ν : Param ℓ → Nat) (l : RawLevel ℓ) :
    eval ν l.succ = eval ν l + 1 := rfl

@[simp] theorem eval_max (ν : Param ℓ → Nat) (l₁ l₂ : RawLevel ℓ) :
    eval ν (l₁.max l₂) = Nat.max (eval ν l₁) (eval ν l₂) := rfl

@[simp] theorem eval_imax (ν : Param ℓ → Nat) (l₁ l₂ : RawLevel ℓ) :
    eval ν (l₁.imax l₂) = Nat.imax (eval ν l₁) (eval ν l₂) := rfl

@[simp] theorem eval_param (ν : Param ℓ → Nat) (p : Param ℓ) : eval ν (param p) = ν p := rfl

variable (ls : Param ℓ → RawLevel ℓ₁) in
def inst : RawLevel ℓ → RawLevel ℓ₁
  | zero => zero
  | succ u => succ u.inst
  | max u₁ u₂ => max u₁.inst u₂.inst
  | imax u₁ u₂ => imax u₁.inst u₂.inst
  | param p => ls p

instance : InstLevel (Param ℓ → RawLevel ℓ₁) (RawLevel ℓ) (RawLevel ℓ₁) := ⟨inst⟩

@[simp] theorem inst_param (ls : Param ℓ → RawLevel ℓ₁) (p : Param ℓ) : (param p){ls} = ls p := rfl

@[simp] theorem inst_id (l : RawLevel ℓ) : l{(param : Param ℓ → RawLevel ℓ)} = l := by
  induction l <;> simp_all [InstLevel.inst, inst]

variable {l₁ l₂ l₃ l₄ : RawLevel ℓ}

/-- `l₁ ≈ l₂` means that the levels agree under every assignment of natural numbers. -/
protected def Equiv (l₁ l₂ : RawLevel ℓ) : Prop := l₁.eval = l₂.eval

instance : HasEquiv (RawLevel ℓ) := ⟨RawLevel.Equiv⟩

theorem Equiv.eval (h : l₁ ≈ l₂) (ν : Param ℓ → Nat) : l₁.eval ν = l₂.eval ν :=
  congrFun h ν

theorem Equiv.of_eval (h : ∀ ν, l₁.eval ν = l₂.eval ν) : l₁ ≈ l₂ := funext h

@[refl] theorem Equiv.refl (l : RawLevel ℓ) : l ≈ l := rfl

theorem Equiv.symm (h : l₁ ≈ l₂) : l₂ ≈ l₁ := Eq.symm h

theorem Equiv.trans {l₃ : RawLevel ℓ} (h : l₁ ≈ l₂) (h' : l₂ ≈ l₃) : l₁ ≈ l₃ :=
  Eq.trans h h'

instance : Trans (α := RawLevel ℓ) (· ≈ ·) (· ≈ ·) (· ≈ ·) := ⟨Equiv.trans⟩

theorem Equiv.succ (h : l₁ ≈ l₂) : l₁.succ ≈ l₂.succ :=
  Equiv.of_eval fun ν => congrArg (· + 1) (h.eval ν)

theorem Equiv.max (h₁ : l₁ ≈ l₂) (h₂ : l₃ ≈ l₄) : l₁.max l₃ ≈ l₂.max l₄ :=
  Equiv.of_eval fun ν => by simp [h₁.eval ν, h₂.eval ν]

theorem Equiv.imax (h₁ : l₁ ≈ l₂) (h₂ : l₃ ≈ l₄) : l₁.imax l₃ ≈ l₂.imax l₄ :=
  Equiv.of_eval fun ν => by simp [h₁.eval ν, h₂.eval ν]

instance setoid (ℓ : Nat) : Setoid (RawLevel ℓ) where
  r := (· ≈ ·)
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

instance : Preorder (RawLevel ℓ) where
  le l₁ l₂ := ∀ ν, l₁.eval ν ≤ l₂.eval ν
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h h' ν := Nat.le_trans (h ν) (h' ν)

theorem Equiv.le (h : l₁ ≈ l₂) : l₁ ≤ l₂ := fun ν => Nat.le_of_eq (h.eval ν)

theorem Equiv.ge (h : l₁ ≈ l₂) : l₁ ≥ l₂ := h.symm.le

theorem le_antisymm (h : l₁ ≤ l₂) (h' : l₂ ≤ l₁) : l₁ ≈ l₂ :=
  Equiv.of_eval fun ν => Nat.le_antisymm (h ν) (h' ν)

theorem equiv_iff_le_le : l₁ ≈ l₂ ↔ l₁ ≤ l₂ ∧ l₂ ≤ l₁ :=
  ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

end RawLevel

end Metalean
