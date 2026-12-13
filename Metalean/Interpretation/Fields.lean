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

def Layer.field (i : Fin k) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ctor _ _ _ _ _ _ _ xs _ => if h : i.val < _ then xs ⟨i.val, h⟩ else ⊥
  | _ => ⊥

def field (v : V ζ ℓ n) (i : Fin k) : V ζ ℓ n := (unpack v).field i

@[simp] theorem field_ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (fs gs) (xs : Fin (ι.ctors s c).nfields → V ζ ℓ n) (ys) (i : Fin (ι.ctors s c).nfields) :
    field (pack (.ctor η s c ls ps fs gs xs ys)) i = xs i := by
  simp [field, Layer.field, i.isLt]

@[fun_prop] theorem ωScottContinuous_field {v : X → V ζ ℓ n} (i : Fin k) (h : ωScottContinuous v) :
    ωScottContinuous fun x => field (v x) i := by
  refine ωScottContinuous.comp (g := Layer.field i) (f := fun x => unpack (v x)) ?_ (by fun_prop)
  apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
  all_goals simp only [Layer.field]
  all_goals try split
  all_goals fun_prop

def projectField (r : Projection ζ ℓ n) (ts : Fin k → Expr ζ ℓ n)
    (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n) (x : V ζ ℓ n) (i : Fin k) : V ζ ℓ n :=
  let prev := fun j : Fin i.val => projectField r ts c x (j.castLE i.isLt.le)
  r (ts i) (c i prev, field x i)
termination_by i.val

@[fun_prop] theorem ωScottContinuous_projectField {r : X → Projection ζ ℓ n}
    (ts : Fin k → Expr ζ ℓ n) {c : X → (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n}
    {x : X → V ζ ℓ n} (i : Fin k)
    (hr : ωScottContinuous r) (hc : ωScottContinuous c) (hx : ωScottContinuous x) :
    ωScottContinuous fun w => projectField (r w) ts (c w) (x w) i := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
    simp only [projectField.eq_1 (i := i)]
    have h (j : Fin i.val) := ih (j.castLE i.isLt.le) j.isLt
    fun_prop

theorem projectField_idempotent (r : Projection ζ ℓ n)
    (h : ∀ s c x, r s (c, r s (c, x)) = r s (c, x))
    (ts : Fin k → Expr ζ ℓ n) (c : (i : Fin k) → (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n)
    (x y : V ζ ℓ n) (hy : ∀ i, field y i = projectField r ts c x i) (i : Fin k) :
    projectField r ts c y i = projectField r ts c x i := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have e := funext fun j : Fin i.val => ih (j.castLE i.isLt.le) j.isLt
    rw [projectField, e, hy, projectField.eq_1 r ts c x i, h]

end Metalean
