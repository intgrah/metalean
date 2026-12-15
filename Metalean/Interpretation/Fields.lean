/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Prop

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

abbrev Projection (ζ : Sigs) (ℓ n : Nat) :=
  Expr ζ ℓ n → V ζ ℓ n × V ζ ℓ n →𝒄 V ζ ℓ n

variable {ζ : Sigs} {ℓ n k : Nat} {X : Type} [OmegaCompletePartialOrder X]

def Layer.field (i : Fin k) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne z => p z
  | .ctor _ _ _ _ _ _ _ xs _ => if h : i.val < _ then xs ⟨i.val, h⟩ else ⊥
  | _ => ⊥

def field (v : V ζ ℓ n) (i : Fin k) : V ζ ℓ n := (unpack v).field i ⊥

@[simp] theorem Layer.field_ne (z : Layer.Spine ζ ℓ n) (i : Fin k)
    (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    Layer.field i p (.ne z) = p z := rfl

@[simp] theorem Layer.field_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fs gs) (xs : Fin (ι.ctors s c).nfields → V ζ ℓ n) (ys) (i : Fin (ι.ctors s c).nfields)
    (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    Layer.field i p (.ctor η s c ls ps fs gs xs ys) = xs i := by
  simp [Layer.field, i.isLt]

@[simp] theorem field_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fs gs) (xs : Fin (ι.ctors s c).nfields → V ζ ℓ n) (ys) (i : Fin (ι.ctors s c).nfields) :
    field (pack (.ctor η s c ls ps fs gs xs ys)) i = xs i := by
  simp [field]

@[fun_prop] theorem Layer.ωScottContinuous_field (i : Fin k) (p : Layer.Spine ζ ℓ n → V ζ ℓ n) :
    ωScottContinuous (Layer.field i p) := by
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
  all_goals simp only [Layer.field]
  all_goals try split
  all_goals fun_prop

@[fun_prop] theorem ωScottContinuous_field {v : X → V ζ ℓ n} (i : Fin k) (h : ωScottContinuous v) :
    ωScottContinuous fun x => field (v x) i := by
  fun_prop [field]

def projectField (r : Projection ζ ℓ n) (ts : Fin k → Expr ζ ℓ n)
    (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (xs : Fin k → V ζ ℓ n) (i : Fin k) : V ζ ℓ n :=
  let prev := fun j : Fin i.val => projectField r ts c xs (j.castLE i.isLt.le)
  r (ts i) (c i prev, xs i)
termination_by i.val

@[fun_prop] theorem ωScottContinuous_projectField {r : X → Projection ζ ℓ n}
    (ts : Fin k → Expr ζ ℓ n) {c : X → (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n}
    {xs : X → Fin k → V ζ ℓ n} (i : Fin k)
    (hr : ωScottContinuous r) (hc : ωScottContinuous c) (hx : ωScottContinuous xs) :
    ωScottContinuous fun w => projectField (r w) ts (c w) (xs w) i := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
    simp only [projectField.eq_1 (i := i)]
    have h (j : Fin i.val) := ih (j.castLE i.isLt.le) j.isLt
    fun_prop

theorem projectField_eq_self_iff (r : Projection ζ ℓ n)
    (ts : Fin k → Expr ζ ℓ n) (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (xs : Fin k → V ζ ℓ n) :
    projectField r ts c xs = xs ↔
      ∀ i, r (ts i) (c i (fun j => xs (j.castLE i.isLt.le)), xs i) = xs i := by
  constructor
  · intro h i
    have e := congrFun h i
    rw [projectField, h] at e
    exact e
  intro h
  funext i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have e := funext fun j : Fin i.val => ih (j.castLE i.isLt.le) j.isLt
    rw [projectField, e, h]

theorem projectField_idempotent (r : Projection ζ ℓ n)
    (h : ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
    (ts : Fin k → Expr ζ ℓ n) (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (xs : Fin k → V ζ ℓ n) :
    projectField r ts c (projectField r ts c xs) = projectField r ts c xs := by
  apply (projectField_eq_self_iff ..).mpr
  intro i
  rw [projectField.eq_1 r ts c xs i, h]

end Metalean
