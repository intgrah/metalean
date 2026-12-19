/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Abstraction
public import Metalean.Injectivity.Interpret
public import Metalean.Injectivity.Minor
public import Metalean.Injectivity.Recursive

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

open Inductive OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

theorem PreservesElimination.caseRhs
    (h : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let χ := ι.ctors s c
    let G₁ := F₁.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nrecFields))
    let G₂ := F₂.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nrecFields))
    Approximates E Δ r (Γ ++ ((E.get F₁.args.head).block.ctors s c).fieldTele F₁.args)
      (G₁.iotaRhs E s c χ.fieldOrdinary χ.fieldRecursive)
      (G₂.iotaRhs E s c χ.fieldOrdinary χ.fieldRecursive) := by
  intro χ G₁ G₂
  let C := (E.get F₁.args.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let W₁ := F₁.subst (Subst.wkN χ.nfields)
  let Φ := C.recursiveFieldTele W₁.args (Expr.boundVars m χ.nfields 0)
  have hp₀ p := (hF.params p).eq.left
  have ha₀ i := (hF.inputs i).eq.left
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  have hΓ₁ := (hC.ordinaryFieldTele hp₀).appendCtxWF hΓ
  have hΓ₂ := (hC.fieldTele hE hΓ hp₀ ha₀).appendCtxWF hΓ
  have hfields := Judgment.boundFields (a := F₁.args) (Δ := Δ) s c hE hΓ hp₀ ha₀
  dsimp only at hfields
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ hfields
  have ⟨hf, hx⟩ := hfields
  have hv := (hF.wkN hE hΓ Ξ).wkN hE hΓ₁ Φ
  have hrhs := Approximates.iotaRhs hstep he hE hΓ₂
    (fun p => (hv.params p).eq.left) (hv.minors s c) hf hx (h.field hstep he hE hΓ₂ j hv s c)
  rw [Ctor.fieldTele, ← Tele.append_assoc]
  simpa using hrhs

theorem PreservesElimination.caseBody
    (h : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Approximates E Δ r Γ (caseBody E F₁ s c) (caseBody E F₂ s c) :=
  Approximates.fieldLam hstep he hE j hΓ hF.head hF.levels hF.params hF.inputs
    (h.caseRhs hstep he hE hΓ j hF s c)

theorem preservesElimination (hE : EnvWF E) (Δ : Ctx ζ ℓ 0 n) :
    PreservesElimination E Δ (fun _ => eval E Δ) := by
  apply ContinuousHom.leastFix_induction_le (evalStep E Δ) (P := PreservesElimination E Δ)
  · exact fun _ _ _ _ _ => ⟨fun _ _ _ _ _ => ⟨bot_le, bot_le⟩⟩
  · intro r hstep he hrec m Γ ι s F₁ F₂ is₁ is₂ maj₁ maj₂ hΓ hB hF hi hx
    have ⟨hη, hl, hp, ha, _, _, _, _, hu, hr, hm, hc, hq⟩ := hF
    have hd := Approximates.motiveResult (F₁ := F₁) (F₂ := F₂) hstep he hE hΓ
      (fun i => (hp i).eq.left) (fun i => (ha i).eq.left) (hm s) hi hx
    exact Approximates.recr_step hE hΓ hη hl (fun i => (hp i).eq) hF.liftings
      hu (fun s => (hm s).eq) (fun s c => (hc s c).eq) (fun s c i => (hq s c i).eq)
      hr (fun i => (hi i).eq) hx.eq hd
      (PreservesElimination.caseBody hrec hstep he hE hΓ hB (hF.mono hstep) s) (hx.approximates he)
  · intro c ih m Γ ι s F₁ F₂ is₁ is₂ maj₁ maj₂ hΓ hB hF hi hx
    constructor
    intro k ψ σ ρ τ xs w
    have h i := (ih i hΓ hB (hF.mono (le_ωSup c i)) hi hx).le ψ σ ρ w
    simp only [Pi.ωSup_apply, ContinuousHom.ωSup_def, ContinuousHom.ωSup_apply, ωSup_le_iff]
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem Judgment.recr (hE : EnvWF E) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ (fun _ => eval E Δ) Γ F₁ F₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i))
    (hx : Judgment E Δ Γ maj₁ maj₂ (F₁.args.ind s is₁)) :
    Judgment E Δ Γ (F₁.apply s is₁ maj₁) (F₂.apply s is₂ maj₂)
      (motiveResult (F₁.motive s) is₁ maj₁) := by
  have ⟨hη, hl, hp, ha, hv, hP, hh, _, hu, hr, hm, hc, hq⟩ := hF
  exact ⟨.recr hη hl (fun i => (hp i).eq) (fun i => (ha i).eq) hv hP hh hu hr
      (fun s => (hm s).eq) (fun s c => (hc s c).eq) (fun s c i => (hq s c i).eq)
      (fun i => (hi i).eq) hx.eq,
    fun w => (preservesElimination hE Δ w.left.source j hF hi hx).agrees w,
    fun {σ ρ} _ => by
      rw [eval_eq E Δ (F₁.apply s is₁ maj₁) σ ρ]
      simp only [Eliminator.apply_subst, Inductive.motiveResult_subst]
      exact project_idempotent ..⟩

end Metalean
