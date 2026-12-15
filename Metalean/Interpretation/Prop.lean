/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Destructors

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat}

def restrict (E : Env ζ) (r : V ζ ℓ n →𝒄 V ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .ne z | .propNe z => pack (.propNe z)
  | .pi A B d f => pi A B d fun t => r.comp (f t)
  | .ind η s ls ps is g =>
    if (E.get η).block.level{ls}.rel then ⊥ else pack (.ind η s ls ps is g)
  | .quot η u α p => if u.rel then ⊥ else pack (.quot η u α p)
  | _ => ⊥

def propStep (E : Env ζ) : (V ζ ℓ n →𝒄 V ζ ℓ n) →𝒄 V ζ ℓ n →𝒄 V ζ ℓ n :=
  .ofFun (fun r => .ofFun (fun v => restrict E r (unpack v)) (by
    refine ωScottContinuous.comp (g := restrict E r) ?_ (by fun_prop)
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros
    all_goals simp only [restrict]
    all_goals try split
    all_goals fun_prop)) (by
      apply ContinuousHom.ωScottContinuous_of_apply₂
      intro v
      simp only [ContinuousHom.ofFun_apply]
      cases unpack v <;> fun_prop [restrict])

def decodeProp (E : Env ζ) : V ζ ℓ n →𝒄 V ζ ℓ n := ContinuousHom.leastFix (propStep E)

theorem decodeProp_unfold (E : Env ζ) (v : V ζ ℓ n) :
    decodeProp E v = restrict E (decodeProp E) (unpack v) :=
  congrArg (fun r : V ζ ℓ n →𝒄 V ζ ℓ n => r v) (ContinuousHom.leastFix_eq (propStep E))

@[simp] theorem decodeProp_ne (E : Env ζ) (z : Layer.Spine ζ ℓ n) :
    decodeProp E (pack (.ne z)) = pack (.propNe z) := by
  rw [decodeProp_unfold, unpack_pack]
  rfl

@[simp] theorem decodeProp_pi (E : Env ζ) (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1))
    (d : V ζ ℓ n) (f : Body ζ ℓ n) :
    decodeProp E (pi A B d f) = pi A B d (fun t => (decodeProp E).comp (f t)) := by
  rw [decodeProp_unfold]
  simp [pi, restrict]

@[simp] theorem decodeProp_bot (E : Env ζ) : decodeProp E (⊥ : V ζ ℓ n) = ⊥ := by
  rw [decodeProp_unfold, unpack_bot]
  rfl

@[simp] theorem decodeProp_idempotent (E : Env ζ) (v : V ζ ℓ n) :
    decodeProp E (decodeProp E v) = decodeProp E v := by
  revert v
  apply ContinuousHom.leastFix_induction (propStep E)
    (P := fun r => ∀ v, r (r v) = r v)
  · exact fun _ => rfl
  · intro r ih v
    simp only [propStep, ContinuousHom.ofFun_apply]
    cases unpack v with
    | pi A B d f =>
      simp only [restrict, pi, unpack_pack]
      apply congrArg (fun g => pack (.pi A B d g))
      ext t x : 2
      exact ih _
    | ind η s ls ps is g =>
      by_cases h : (E.get η).block.level{ls} = .zero <;> simp [restrict, h]
    | quot η u α p =>
      by_cases h : u = .zero <;> simp [restrict, h]
    | _ => simp [restrict]
  · intro c ih v
    exact ContinuousHom.eq_ωSup (f := .ofFun fun r : V ζ ℓ n →𝒄 V ζ ℓ n => r (r v))
      (g := .ofFun fun r => r v) c fun i => ih i v

end Metalean
