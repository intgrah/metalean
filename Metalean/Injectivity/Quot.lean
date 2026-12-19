/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Reflector

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat} {X : Type} [OmegaCompletePartialOrder X]

def liftSpine (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .init_quot) (u v : Level ℓ)
    (α r β f h : Expr ζ ℓ n) : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n :=
  Layer.Spine.quotLift η u v (name E Γ (.sort u) α) (name E Γ (Quot.relType α) r)
    (name E Γ (.sort v) β) (name E Γ (.forallE α β.wk) f)
    (name E Γ (Quot.compatType (E.get η).eqHead v α r β f) h)

def liftAt (k : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n) (f : V ζ ℓ n) :
    Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .quotMk t x => app f t x
  | .ne z => pack (.ne (k z))
  | _ => ⊥

@[fun_prop] theorem ωScottContinuous_liftAt {f : X → V ζ ℓ n} {a : X → Layer ζ ℓ n (V ζ ℓ n)}
    (k : Layer.Spine ζ ℓ n → Layer.Spine ζ ℓ n)
    (hf : ωScottContinuous f) (ha : ωScottContinuous a) :
    ωScottContinuous fun x => liftAt k (f x) (a x) := by
  refine (ωScottContinuous.fromProd (f := fun p : V ζ ℓ n × Layer ζ ℓ n (V ζ ℓ n) =>
    liftAt k p.1 p.2) ?_ ?_).comp (Prod.ωScottContinuous.prodMk hf ha)
  · intro v
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [liftAt]
  · intro v
    cases v <;> fun_prop [liftAt]

end Metalean
