/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Fin
public import Metalean.Syntax.Substitution.Basic

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ ζ₀ : Sigs} {ℓ ℓ₀ n m : Nat}

inductive Source (ζ : Sigs) (ℓ : Nat) : Sigs → Nat → Type where
  | localType : Source ζ ℓ ζ ℓ
  | constant {ζ₀ : Sigs} {ℓ₀ : Nat} (pre : Sigs.Prefix ζ₀ ζ) (ls : Param ℓ₀ → Level ℓ) :
    Source ζ ℓ ζ₀ ℓ₀

namespace Source

def instantiate : Source ζ ℓ ζ₀ ℓ₀ → Expr ζ₀ ℓ₀ n → Expr ζ ℓ n
  | .localType => id
  | .constant pre ls => fun t => (t.map pre){ls}

def head {sig : Sig} : Source ζ ℓ ζ₀ ℓ₀ → Head ζ₀ sig → Head ζ sig
  | .localType => id
  | .constant pre _ => fun η => η.map pre

def levels : Source ζ ℓ ζ₀ ℓ₀ → (Fin m → Level ℓ₀) → Fin m → Level ℓ
  | .localType => id
  | .constant _ ls => fun us => us{ls}

def levelArgs : (s : Source ζ ℓ ζ₀ ℓ₀) → (us : Fin m → Level ℓ₀) → {vs // vs = s.levels us}
  | .localType => fun us => ⟨us, rfl⟩
  | .constant _ ls => fun us =>
    let xs := Vector.ofFn fun i => (us i){ls}
    ⟨fun i => xs[i], by funext i; simp [xs, levels]⟩

def slots {α : Type} (f : Fin m → α) : {g : Fin m → α // g = f} :=
  if h : m = 0 then by subst m; exact ⟨nofun, Subsingleton.elim _ _⟩
  else
    let xs := Thunk.mk fun _ => Vector.ofFn fun i => (⟨fun _ => f i⟩ : Thunk α)
    ⟨fun i => xs.get[i].get, by funext i; simp [xs, Thunk.get]⟩

def arguments {k : Nat} {α : Fin k → Type} {f : ∀ i, α i}
    (g : ∀ i, {e // e = f i}) : {h : ∀ i, α i // h = f} :=
  if h : k = 0 then by subst k; exact ⟨nofun, Subsingleton.elim _ _⟩
  else
    let xs := Fin.tabulate fun i => (⟨fun _ => (g i).val⟩ : Thunk (α i))
    ⟨fun i => (xs.val i).get, by
      rw [xs.property]
      exact funext fun i => (g i).property⟩

inductive Lifted (ζ : Sigs) (ℓ : Nat) : Nat → Nat → Type where
  | mk {m n : Nat} (σ : Subst ζ ℓ m n) (k : Nat)
    (values : {τ // τ = σ.liftN k}) : Lifted ζ ℓ (m + k) (n + k)

def Lifted.values (σ : Subst ζ ℓ m n) (k : Nat) : {τ // τ = σ.liftN (k + 1)} :=
  let xs := slots fun i => (σ i).rename (Ren.wkN (k + 1))
  ⟨Fin.append xs.val (fun i => .var (i.natAdd _)), by
    rw [xs.property]
    funext i
    cases i using Fin.addCases <;> simp [Expr.wkN_eq_rename]⟩

def Lifted.lift : Lifted ζ ℓ m n → Lifted ζ ℓ (m + 1) (n + 1)
  | ⟨σ, k, _⟩ => .mk σ (k + 1) (values σ k)

def Lifted.subst : Lifted ζ ℓ m n → Subst ζ ℓ m n
  | ⟨_, _, v⟩ => v.val

theorem Lifted.subst_lift (ρ : Lifted ζ ℓ m n) : ρ.lift.subst = ρ.subst.lift := by
  cases ρ with
  | mk σ k v =>
    change (values σ k).val = v.val.lift
    rw [v.property]
    exact (values σ k).property

def Lifted.liftN (ρ : Lifted ζ ℓ m n) : (k : Nat) → Lifted ζ ℓ (m + k) (n + k)
  | 0 => ρ
  | k + 1 => (ρ.liftN k).lift

theorem Lifted.subst_liftN (ρ : Lifted ζ ℓ m n) (k : Nat) :
    (ρ.liftN k).subst = ρ.subst.liftN k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [liftN, subst_lift, ih, Subst.liftN]

def run (s : Source ζ ℓ ζ₀ ℓ₀) {m n : Nat} (ρ : Lifted ζ ℓ m n) :
    (e : Expr ζ₀ ℓ₀ m) → {t // t = (s.instantiate e).subst ρ.subst}
  | .var i => ⟨ρ.subst i, by cases s <;> rfl⟩
  | .const η us =>
    let ⟨vs, hv⟩ := s.levelArgs us
    ⟨.const (s.head η) vs, by rw [hv]; cases s <;> rfl⟩
  | .ind η t us ps as is =>
    let ⟨vs, hv⟩ := s.levelArgs us
    let ⟨ps', hp⟩ := arguments fun i => run s ρ (ps i)
    let ⟨is', hi⟩ := arguments fun i => run s ρ (is i)
    let ⟨as', ha⟩ := arguments fun i => run s (ρ.liftN _) (as i)
    ⟨.ind (s.head η) t vs ps' as' is', by
      rw [hv, hp, ha, hi]
      simp only [Lifted.subst_liftN]
      cases s <;> rfl⟩
  | .ctor η t c us ps as fs rs =>
    let ⟨vs, hv⟩ := s.levelArgs us
    let ⟨ps', hp⟩ := arguments fun i => run s ρ (ps i)
    let ⟨fs', hf⟩ := arguments fun i => run s ρ (fs i)
    let ⟨rs', hr⟩ := arguments fun i => run s ρ (rs i)
    let ⟨as', ha⟩ := arguments fun i => run s (ρ.liftN _) (as i)
    ⟨.ctor (s.head η) t c vs ps' as' fs' rs', by
      rw [hv, hp, ha, hf, hr]
      simp only [Lifted.subst_liftN]
      cases s <;> rfl⟩
  | .app f a =>
    let ⟨g, hf⟩ := run s ρ f
    let ⟨b, ha⟩ := run s ρ a
    ⟨g.app b, by rw [hf, ha]; cases s <;> rfl⟩
  | .proj i e =>
    let ⟨v, he⟩ := run s ρ e
    ⟨v.proj i, by rw [he]; cases s <;> rfl⟩
  | .lam A b =>
    let ⟨T, hA⟩ := run s ρ A
    let ⟨v, hb⟩ := run s ρ.lift b
    ⟨.lam T v, by rw [hA, hb, ρ.subst_lift]; cases s <;> rfl⟩
  | .forallE A B =>
    let ⟨T, hA⟩ := run s ρ A
    let ⟨U, hB⟩ := run s ρ.lift B
    ⟨.forallE T U, by rw [hA, hB, ρ.subst_lift]; cases s <;> rfl⟩
  | .letE A a b =>
    let ⟨T, hA⟩ := run s ρ A
    let ⟨v, ha⟩ := run s ρ a
    let ⟨w, hb⟩ := run s ρ.lift b
    ⟨.letE T v w, by rw [hA, ha, hb, ρ.subst_lift]; cases s <;> rfl⟩
  | e => ⟨(s.instantiate e).subst ρ.subst, rfl⟩

def apply (s : Source ζ ℓ ζ₀ ℓ₀) (σ : Subst ζ ℓ m n) (e : Expr ζ₀ ℓ₀ m) :=
  (s.instantiate e).subst σ

def applyImpl (s : Source ζ ℓ ζ₀ ℓ₀) (σ : Subst ζ ℓ m n) (e : Expr ζ₀ ℓ₀ m) :=
  (s.run (.mk σ 0 ⟨σ, rfl⟩) e).val

@[csimp] theorem apply_eq_applyImpl : @apply = @applyImpl := by
  funext ζ ζ₀ ℓ ℓ₀ n m s σ e
  exact (s.run (.mk σ 0 ⟨σ, rfl⟩) e).property.symm

end Source

end Metalean.Checker.Shared
