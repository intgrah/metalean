/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Decide

@[expose] public section

namespace Metalean

abbrev Level (ℓ : Nat) := Quotient (RawLevel.setoid ℓ)

namespace Level

variable {ℓ ℓ₁ ℓ₂ : Nat}

instance : DecidableEq (Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    decidable_of_iff (a ≈ b) ⟨Quotient.sound, Quotient.exact⟩

def zero : Level ℓ := ⟦.zero⟧
def param (p : Param ℓ) : Level ℓ := ⟦.param p⟧
def succ (u : Level ℓ) : Level ℓ :=
  Quotient.liftOn u (⟦.succ ·⟧)
    fun _ _ h => Quotient.sound h.succ

def max (u v : Level ℓ) : Level ℓ :=
  Quotient.liftOn₂ u v (⟦.max · ·⟧)
    fun _ _ _ _ ha hb => Quotient.sound (ha.max hb)

def imax (u v : Level ℓ) : Level ℓ :=
  Quotient.liftOn₂ u v (⟦.imax · ·⟧)
    fun _ _ _ _ ha hb => Quotient.sound (ha.imax hb)

def one : Level ℓ := succ zero

def eval (ν : Param ℓ → Nat) (u : Level ℓ) : Nat :=
  Quotient.liftOn u (·.eval ν) fun _ _ h => h.eval ν

@[ext] theorem ext {u v : Level ℓ} (h : ∀ ν, eval ν u = eval ν v) : u = v := by
  rcases u
  rcases v
  exact Quotient.sound (RawLevel.Equiv.of_eval h)

@[simp] theorem eval_zero (ν : Param ℓ → Nat) : eval ν zero = 0 := rfl
@[simp] theorem eval_param (ν : Param ℓ → Nat) (p : Param ℓ) : eval ν (param p) = ν p := rfl

@[simp] theorem eval_succ (ν : Param ℓ → Nat) (u : Level ℓ) :
    eval ν u.succ = eval ν u + 1 := by
  obtain ⟨u⟩ := u
  rfl

@[simp] theorem eval_max (ν : Param ℓ → Nat) (u v : Level ℓ) :
    eval ν (u.max v) = Nat.max (eval ν u) (eval ν v) := by
  rcases u
  rcases v
  rfl

@[simp] theorem eval_imax (ν : Param ℓ → Nat) (u v : Level ℓ) :
    eval ν (u.imax v) = Nat.imax (eval ν u) (eval ν v) := by
  rcases u
  rcases v
  rfl

@[simp] theorem eval_one (ν : Param ℓ → Nat) : eval ν (one : Level ℓ) = 1 := rfl

@[simp] theorem succ_ne_zero (u : Level ℓ) : u.succ ≠ zero :=
  fun h => by simpa using congrArg (eval fun _ => 0) h

theorem imax_zero (u : Level ℓ) : u.imax zero = zero :=
  ext <| by simp

def instRaw (σ : Param ℓ → Level ℓ₁) : RawLevel ℓ → Level ℓ₁
  | .zero => zero
  | .param p => σ p
  | .succ u => (instRaw σ u).succ
  | .max u v => (instRaw σ u).max (instRaw σ v)
  | .imax u v => (instRaw σ u).imax (instRaw σ v)

private theorem eval_instRaw (σ : Param ℓ → Level ℓ₁) (ν : Param ℓ₁ → Nat)
    (u : RawLevel ℓ) :
    eval ν (instRaw σ u) = u.eval fun p => eval ν (σ p) := by
  induction u <;> simp! [*]

def inst (σ : Param ℓ → Level ℓ₁) (u : Level ℓ) : Level ℓ₁ :=
  u.liftOn (instRaw σ) fun a b h => ext fun ν => by
    rw [eval_instRaw, eval_instRaw]
    exact h.eval _

instance : InstLevel (Param ℓ → Level ℓ₁) (Level ℓ) (Level ℓ₁) := ⟨inst⟩

theorem mk_inst (σ : Param ℓ → RawLevel ℓ₁) (l : RawLevel ℓ) :
    ⟦l{σ}⟧ = (⟦l⟧ : Level ℓ){fun p : Param ℓ => (⟦σ p⟧ : Level ℓ₁)} := by
  induction l with
  | zero | param => rfl
  | succ _ ih => exact congrArg succ ih
  | max _ _ ih₁ ih₂ => exact congrArg₂ max ih₁ ih₂
  | imax _ _ ih₁ ih₂ => exact congrArg₂ imax ih₁ ih₂

@[simp, instL_simps] theorem inst_zero (σ : Param ℓ → Level ℓ₁) : (zero : Level ℓ){σ} = zero := rfl
@[simp, instL_simps]
theorem inst_param (σ : Param ℓ → Level ℓ₁) (p : Param ℓ) : (param p){σ} = σ p := rfl

@[simp] theorem inst_param_tuple (σ : Param ℓ → Level ℓ₁) :
    (param : Param ℓ → Level ℓ){σ} = σ := by
  funext p
  simp

@[simp, instL_simps] theorem inst_succ (σ : Param ℓ → Level ℓ₁) (u : Level ℓ) :
    u.succ{σ} = u{σ}.succ := by
  rcases u
  rfl

@[simp, instL_simps] theorem inst_max (σ : Param ℓ → Level ℓ₁) (u v : Level ℓ) :
    (u.max v){σ} = u{σ}.max v{σ} := by
  rcases u
  rcases v
  rfl

@[simp, instL_simps] theorem inst_one (σ : Param ℓ → Level ℓ₁) :
    (one : Level ℓ){σ} = one := rfl

@[simp, instL_simps] theorem inst_imax (σ : Param ℓ → Level ℓ₁) (u v : Level ℓ) :
    (u.imax v){σ} = u{σ}.imax v{σ} := by
  rcases u
  rcases v
  rfl

theorem eval_inst (σ : Param ℓ → Level ℓ₁) (ν : Param ℓ₁ → Nat) (u : Level ℓ) :
    eval ν u{σ} = eval (eval ν ∘ σ) u := by
  rcases u with ⟨u⟩
  exact eval_instRaw σ ν u

@[simp] theorem inst_id (u : Level ℓ) : u{(param : Param ℓ → Level ℓ)} = u := by
  ext ν
  simp [eval_inst, Function.comp_def]

@[simp, instL_simps]
theorem inst_inst (σ₁ : Param ℓ → Level ℓ₁) (σ₂ : Param ℓ₁ → Level ℓ₂) (u : Level ℓ) :
    u{σ₁}{σ₂} = u{fun p => (σ₁ p){σ₂}} := by
  ext ν
  simp [eval_inst, Function.comp_def]

@[simp] def rel (u : Level ℓ) : Bool := decide (u ≠ zero)

theorem max_one_ne_zero (u : Level ℓ) : Level.max .one u ≠ .zero := by
  intro h
  have he := congrArg (eval fun _ => 1) h
  simp at he

theorem imax_eq_zero_iff (u v : Level ℓ) : u.imax v = zero ↔ v = zero := by
  constructor
  · intro h
    exact ext fun ν => by simpa using congrArg (eval ν) h
  · intro rfl
    exact ext <| by simp

theorem eval_eq_zero_iff {ν : Param ℓ → Nat} (hν : ∀ p, ν p ≠ 0) (u : Level ℓ) :
    u.eval ν = 0 ↔ u = zero := by
  refine ⟨?_, fun h => by simp [h]⟩
  obtain ⟨u⟩ := u
  change u.eval ν = 0 → (⟦u⟧ : Level ℓ) = zero
  induction u with
  | zero => exact fun _ => rfl
  | succ => simp
  | param p => exact fun h => (hν p h).elim
  | max u v ihu ihv =>
    intro h
    have ⟨hu, hv⟩ := Nat.max_eq_zero_iff.mp h
    change Level.max ⟦u⟧ ⟦v⟧ = zero
    exact ext fun μ => by simp [ihu hu, ihv hv]
  | imax u v _ ihv =>
    intro h
    exact (imax_eq_zero_iff ⟦u⟧ ⟦v⟧).mpr (ihv (Nat.imax_eq_zero_iff.mp h))

@[simp] theorem rel_imax (u v : Level ℓ) : (u.imax v).rel = v.rel := by
  simp [imax_eq_zero_iff]

variable {l₁ l₂ : Level ℓ}

instance : SemilatticeSup (Level ℓ) where
  le l₁ l₂ := ∀ ν, l₁.eval ν ≤ l₂.eval ν
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h h' ν := Nat.le_trans (h ν) (h' ν)
  le_antisymm _ _ h h' := Level.ext fun ν => Nat.le_antisymm (h ν) (h' ν)
  sup := Level.max
  le_sup_left _ _ ν := by simp
  le_sup_right _ _ ν := by simp
  sup_le _ _ _ h h' ν := by simpa using Nat.max_le.mpr ⟨h ν, h' ν⟩

theorem inst_mono {k : Nat} (σ : Param ℓ → Level k) (h : l₁ ≤ l₂) : l₁{σ} ≤ l₂{σ} := by
  intro ν
  rw [eval_inst, eval_inst]
  exact h _

theorem imax_le_right_of_eq_zero (h : l₂ = zero) : l₁.imax l₂ ≤ l₂ :=
  fun ν => by simp [h]

theorem eval_le_of_imax_le {ν : Param ℓ → Nat} (h : l₁.imax l₂ ≤ l₂) (hl₂ : l₂.eval ν ≠ 0) :
    l₁.eval ν ≤ l₂.eval ν :=
  Nat.le_of_imax_le (by simpa using h ν) hl₂

theorem le_imax_iff : l₁ ≤ l₁.imax l₂ ↔ ∀ ν, l₂.eval ν = 0 → l₁.eval ν = 0 := by
  refine forall_congr' fun ν => ?_
  by_cases h : l₂.eval ν = 0 <;> simp [Nat.imax, h]

instance : DecidableLE (Level ℓ) := fun u v =>
  Quotient.recOnSubsingleton₂ u v fun a b =>
    decidable_of_iff (a ≤ b) Iff.rfl

end Level

theorem inst_eq_zero_of_le {k ℓ : Nat} {u v : Level k} (h : u ≤ v)
    (ls : Param k → Level ℓ) (hz : v{ls} = .zero) : u{ls} = .zero :=
  le_antisymm ((Level.inst_mono ls h).trans_eq hz) (fun _ => Nat.zero_le _)

end Metalean
