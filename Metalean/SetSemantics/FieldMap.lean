/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Field

public section

universe u

namespace Metalean

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
  {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {γ : Slots.{u} n}
  {ε₁ : SemEnv.{u} ζ₁ ℓ} {ε₂ : SemEnv.{u} ζ₂ ℓ}
  {as : ι.Inputs.{u}} {X : ι.Key.{u} → Set ZFSet.{u}}
  {hs : ι.Sections.{u}} {r : ι.Key.{u} → ZFSet.{u} → ZFSet.{u}}

theorem PosField.values_map (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    (fd : PosField ζ₁ ℓ n d) :
    (fd.map pre).values ε₂ ν X as γ = fd.values ε₁ ν X as γ := by
  induction fd <;> simp [PosField.map, PosField.values, Expr.denote_map pre hmap, *]

theorem PosField.hyp_map (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    (fd : PosField ζ₁ ℓ n d) (q : SemChoice d) :
    (fd.map pre).hyp ε₂ ν r hs γ q = fd.hyp ε₁ ν r hs γ q := by
  fun_induction PosField.hyp ε₁ ν r hs γ fd q <;>
    simp [PosField.map, PosField.hyp, Expr.denote_map pre hmap, *]

@[simp] theorem PosField.values_subst (fd : PosField ζ ℓ m d) (σ : Subst ζ ℓ m n) :
    (fd.subst σ).values ε ν X as γ = fd.values ε ν X as (ε[ν; γ]⟦σ ·⟧) := by
  induction fd generalizing n <;>
    simp [PosField.subst, PosField.values, Expr.denote_substLift, Expr.denote_substLiftN, *]

@[simp] theorem PosField.hyp_subst (fd : PosField ζ ℓ m d) (σ : Subst ζ ℓ m n)
    (q : SemChoice d) :
    (fd.subst σ).hyp ε ν r hs γ q = fd.hyp ε ν r hs (ε[ν; γ]⟦σ ·⟧) q := by
  induction fd generalizing n with
  | _ => cases q <;>
    simp [PosField.subst, PosField.hyp, Expr.denote_substLift, Expr.denote_substLiftN, *]

end Metalean
