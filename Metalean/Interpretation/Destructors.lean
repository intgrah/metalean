/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Domain.Value
public import Metalean.Level.Quot.Relevance
public import Metalean.Typing.Names

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

abbrev Body (ζ : Sigs) (ℓ n : Nat) := Expr ζ ℓ n → V ζ ℓ n →𝒄 V ζ ℓ n

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {X : Type} [OmegaCompletePartialOrder X]

def Layer.head : Layer ζ ℓ n X → Option (Expr ζ ℓ n)
  | .sort u => some (.sort u)
  | .pi A B _ _ => some (.forallE A B)
  | .ind η s ls ps is _ => some (.ind η s ls ps is)
  | .quot η u α r => some (.quot η u α r)
  | _ => none

def head (a : V ζ ℓ n) := (unpack a).head

def Layer.apply : Layer ζ ℓ n (V ζ ℓ n) → Body ζ ℓ n
  | .lam _ f => f
  | _ => ⊥

def app (f : V ζ ℓ n) : Body ζ ℓ n := (unpack f).apply

def pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (d : V ζ ℓ n) (f : Body ζ ℓ n) : V ζ ℓ n :=
  pack (.pi A B d f)

open scoped Classical in
def lam (A : Expr ζ ℓ n) (f : Body ζ ℓ n) : V ζ ℓ n :=
  if f = ⊥ then ⊥ else pack (.lam A f)

@[simp] theorem app_lam (A : Expr ζ ℓ n) (f : Body ζ ℓ n) : app (lam A f) = f := by
  unfold lam
  split
  · subst f
    rw [app, unpack_bot]
    rfl
  · simp [app, Layer.apply]

@[simp] theorem lam_bot (A : Expr ζ ℓ n) : lam A ⊥ = ⊥ := by simp [lam]

@[simp] theorem head_pack (x : Layer ζ ℓ n (V ζ ℓ n)) : head (pack x) = x.head := by
  simp [head]

@[simp] theorem head_pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (d : V ζ ℓ n)
    (f : Body ζ ℓ n) : head (pi A B d f) = some (.forallE A B) := by
  simp [pi, Layer.head]

@[fun_prop] theorem ωScottContinuous_pi (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1))
    {d : X → V ζ ℓ n} {f : X → Body ζ ℓ n} (hd : ωScottContinuous d) (hf : ωScottContinuous f) :
    ωScottContinuous fun x => pi A B (d x) (f x) := by fun_prop [pi]

@[fun_prop] theorem ωScottContinuous_lam (A : Expr ζ ℓ n) :
    ωScottContinuous (lam A) := by
  apply ωScottContinuous.strict (f := fun f => pack (.lam A f))
  fun_prop

@[fun_prop] theorem ωScottContinuous_app :
    ωScottContinuous (app (ζ := ζ) (ℓ := ℓ) (n := n)) := by
  refine ωScottContinuous.comp (g := Layer.apply) ?_ (by fun_prop)
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [Layer.apply, Function.uncurry]

open scoped Classical in
def bind (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (f : Body ζ ℓ n) (t : Expr ζ ℓ n) :
    V ζ ℓ n →𝒄 V ζ ℓ n :=
  if E[Γ] ⊢ t : A then f (name E Γ A t) else ⊥

theorem bind_typed {A t : Expr ζ ℓ n} (f : Body ζ ℓ n) (h : E[Γ] ⊢ t : A) :
    bind E Γ A f t = f (name E Γ A t) := ite_eq_left h

theorem bind_ext {A : Expr ζ ℓ n} {f g : Body ζ ℓ n}
    (h : ∀ t, E[Γ] ⊢ t : A → name E Γ A t = t → ∀ x, f t x = g t x) :
    bind E Γ A f = bind E Γ A g := by
  ext t x : 2
  unfold bind
  split
  · rename_i ht
    exact h _ (eq_name ht).right (name_eq (IsType.typeEq ht.regular) (eq_name ht)).symm x
  · rfl

@[fun_prop] theorem ωScottContinuous_bind (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    {f : X → Body ζ ℓ n} (hf : ∀ u d, ωScottContinuous fun x => f x u d) :
    ωScottContinuous fun x => bind E Γ A (f x) := by
  apply ωScottContinuous.of_apply₂
  intro t
  unfold bind
  split <;> fun_prop

end Metalean
