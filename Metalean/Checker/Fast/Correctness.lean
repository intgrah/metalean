/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.Validity
public import Metalean.Checker.Fast.Declaration.Environment

import Metalean.Checker.Fast.Acceleration.Reduction.Number
import Metalean.Checker.Fast.Typing.Checking
import Metalean.Checker.Fast.Typing.Sort
import Metalean.Checker.Fast.Conversion.Cache
import Metalean.Checker.Fast.Reduction.Normalization
import Metalean.Checker.Fast.Conversion
import Metalean.Checker.Fast.Reduction
import Metalean.Checker.Fast.Typing.Inference

public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ}

open Lean.Order

private theorem FEnv.Valid.correct (h : F.Valid D E) (ℓ : Nat) :
    Normalizes F D E (whnf F ℓ) ∧ CheckSpec F D E (checkAgainst F ℓ) ∧
    SortSpec F D E (@inferSortedLevel F ℓ) ∧
    ∀ i j mode, Compares F D E i j mode (@isDefEq F ℓ i j mode) := by
  have hE := h.wf.env
  refine (fun h => ?_) (number.mutual_fixpoint_induct F ℓ
    (ReadsNumber F D E) (Normalizes F D E) (Normalizes F D E)
    (fun f => ∀ i, InferSpec F D E #[] i false (f i))
    (fun f => ∀ i c, InferSpec F D E #[] i c (f i c))
    (CheckSpec F D E)
    (fun f => ∀ i j m, Compares F D E i j m (f i j m))
    (fun f => ∀ i j m b, Compares F D E i j m (f i j m b))
    (Detects F D E ExprId.IsUnitLike) (Detects F D E ExprId.IsProp)
    (SortSpec F D E)
    (fun f => ∀ G i c, InferSpec F D E G i c (f G i c))
    ?number ?normal ?core ?only ?infer ?checks ?eq ?eqCore ?unitLike ?prop ?sort ?inferOpen
    (fun _ _ _ _ hr hw => natValue_spec h.wf h.inductives h.naturals h.accelerates hw hr)
    (fun _ _ _ _ _ _ hr hw hc => whnf_spec hE hw hc (unfoldDefinition_spec h hw hr))
    (fun _ _ _ _ _ _ _ _ hw hc hi he => whnfCore_spec hE hc (stepCore_spec h hw he hi))
    (fun _ _ hi i => hi i false)
    (fun _ _ _ _ _ _ _ _ hw hc hs hi => infer_spec (visit_spec h hw hc hi hs))
    (fun _ _ _ _ _ _ _ _ _ _ hw hc he hs hi => checkAgainst_spec hE hw hc hi hs he)
    (fun _ _ hc => isDefEq_spec hE hc)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hw hn hi he hc hu hp =>
      isDefEqCore_spec h.wf h.inductives h.naturals h.offsets h.recursors h.fields
        hr hw hn hi he hc hp hu (unfoldDefinition_spec h hw hr) ℓ)
    (fun _ _ _ _ _ _ hw hu hp => isUnitLike_spec hE hw (unitLikeCore_spec h.wf h.fields hp hu))
    (fun _ _ hs => isProp_spec hs)
    (fun _ _ _ _ hw hi => inferSortedLevel_spec hE hi hw)
    (fun _ _ _ _ _ _ _ _ _ _ hw hf hc hs hi => inferOpen_spec (visit_spec h hw hc hi hs) hf))
  · have ⟨_, hw, _, _, _, hc, he, _, _, _, hs, _⟩ := h
    exact ⟨hw, hc, hs, he⟩
  case number | normal | core | only | unitLike | prop =>
    exact admissible_pi_apply _ fun _ => CheckM.Spec.admissible
  case infer | sort =>
    exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ => CheckM.Spec.admissible
  case checks | eq | inferOpen =>
    exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
      admissible_pi_apply _ fun _ => CheckM.Spec.admissible
  case eqCore =>
    exact admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ =>
      admissible_pi_apply _ fun _ => admissible_pi_apply _ fun _ => CheckM.Spec.admissible

theorem FEnv.Valid.inference (h : F.Valid D E) : Inference F D E (Caches.Valid F D E) :=
  .of_specs h.wf.env (fun ℓ => have ⟨_, _, hs, _⟩ := h.correct ℓ; hs)
    (fun ℓ => have ⟨_, hc, _⟩ := h.correct ℓ; hc)

theorem FEnv.Valid.conversion (h : F.Valid D E) : Conversion F D E (Caches.Valid F D E) :=
  .of_specs h.wf.env (fun ℓ => (h.correct ℓ).1)
    (fun ℓ => have ⟨_, _, _, he⟩ := h.correct ℓ; he)

end Metalean.Checker.Fast
