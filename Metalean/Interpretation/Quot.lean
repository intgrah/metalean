/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Reflector

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat} {X : Type} [OmegaCompletePartialOrder X]
  (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

def quotMk (u : Level ℓ) (α a : Expr ζ ℓ n) (x : V ζ ℓ n) : V ζ ℓ n :=
  if u.rel then pack (.quotMk (name E Γ α a) x) else ⊥

def liftAt (f : V ζ ℓ n) : Layer ζ ℓ n (V ζ ℓ n) → V ζ ℓ n
  | .quotMk t x => app f t x
  | _ => ⊥

@[fun_prop] theorem ωScottContinuous_liftAt {f : X → V ζ ℓ n} {a : X → Layer ζ ℓ n (V ζ ℓ n)}
    (hf : ωScottContinuous f) (ha : ωScottContinuous a) :
    ωScottContinuous fun x => liftAt (f x) (a x) := by
  refine (ωScottContinuous.fromProd (f := fun p : V ζ ℓ n × Layer ζ ℓ n (V ζ ℓ n) =>
    liftAt p.1 p.2) ?_ ?_).comp (Prod.ωScottContinuous.prodMk hf ha)
  · intro v
    apply Layer.ωScottContinuous_of_cases _ rfl <;> intros <;> fun_prop [liftAt]
  · intro v
    cases v <;> fun_prop [liftAt]

def quotLift (u : Level ℓ) (α s : Expr ζ ℓ n) (b f a : V ζ ℓ n) : V ζ ℓ n :=
  let v := if u.rel then liftAt f (unpack a) else
    let t := Classical.epsilon fun t => E[Γ] ⊢ t : α
    app f t ⊥
  project E Γ s (b, v)

@[fun_prop] theorem ωScottContinuous_quotMk (u : Level ℓ) (α a : Expr ζ ℓ n)
    {x : X → V ζ ℓ n} (hx : ωScottContinuous x) :
    ωScottContinuous fun w => quotMk E Γ u α a (x w) := by
  unfold quotMk
  split <;> fun_prop

@[fun_prop] theorem ωScottContinuous_quotLift (u : Level ℓ) (α s : Expr ζ ℓ n)
    {b f a : X → V ζ ℓ n} (hb : ωScottContinuous b)
    (hf : ωScottContinuous f) (ha : ωScottContinuous a) :
    ωScottContinuous fun w => quotLift E Γ u α s (b w) (f w) (a w) := by
  simp only [quotLift]
  split <;> fun_prop

end Metalean
