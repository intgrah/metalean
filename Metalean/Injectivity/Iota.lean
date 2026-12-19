/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Case
public import Metalean.Injectivity.Computation
public import Metalean.Injectivity.Erased

import Metalean.Syntax.Substitution
import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ m ι}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields m} {gs : Subst ζ ℓ (ι.ctors s c).nrecFields m}
  {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {us : Subst ζ ℓ (ι.ctors s c).nrecFields n}
  {F : Eliminator ζ ℓ m ι}

theorem TeleJudgment.approximates_lam {k : Nat} {Ξ : Ctx ζ ℓ m (m + k)}
    {b : Expr ζ ℓ (m + k)} (h : TeleJudgment E Δ Γ Ξ)
    (hb : Approximates E Δ (fun _ => eval E Δ) (Γ ++ Ξ) b b) :
    Approximates E Δ (fun _ => eval E Δ) Γ (Ξ.lam b) (Ξ.lam b) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ A ih =>
    have .snoc h ⟨_, hA⟩ := h
    exact ih h (.lambda (le_of_eq (OmegaCompletePartialOrder.ContinuousHom.leastFix_eq (evalStep E Δ)))
      le_rfl hA hb)

variable (hE : EnvWF E) (j : Block E Δ (E.get F.args.head).block)
    (hF : EliminatorJudgment E Δ (fun _ => eval E Δ) Γ F F)
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f)
      (((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f))
    (hg : ∀ j, Judgment E Δ Γ (gs j) (gs j)
      (((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j))

include hE j hF hf hg

theorem apps_caseBody
    (w : Admissible E Δ Γ σ ρ)
    (ef : ∀ f, E[Δ] ⊢ (fs f).subst σ ≡ ts f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels (F.args.params.comp σ) (fs.comp σ) f)
    (eg : ∀ j, E[Δ] ⊢ (gs j).subst σ ≡ us j :
      ((E.get F.args.head).block.ctors s c).recursiveFieldExpr (F.args.subst σ) (fs.comp σ) j) :
    apps (apps (eval E Δ (caseBody E F s c) σ ρ) ts (fun i => eval E Δ (fs i) σ ρ))
      us (fun i => eval E Δ (gs i) σ ρ) = eval E Δ (F.iotaRhs E s c fs gs) σ ρ := by
  let χ := ι.ctors s c
  let C := (E.get F.args.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele F.args.levels F.args.params
  let Φ := C.recursiveFieldTele (F.args.subst (Subst.wkN χ.nfields)) (Expr.boundVars m χ.nfields 0)
  let G := F.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nrecFields))
  let b := G.iotaRhs E s c χ.fieldOrdinary χ.fieldRecursive
  let ψ : Subst ζ ℓ (m + χ.nfields + χ.nrecFields) m := Fin.append (Fin.append Subst.id fs) gs
  have ⟨hΞ, hΦ⟩ := j.fieldTele hE w.source hF.params hF.inputs s c
  have ⟨v, u⟩ := Related.fields w hf hg ef eg hΞ hΦ
  have hstep : (fun _ => eval E Δ) ≤ evalStep E Δ (fun _ => eval E Δ) :=
    le_of_eq (OmegaCompletePartialOrder.ContinuousHom.leastFix_eq (evalStep E Δ))
  have hb := PreservesElimination.caseRhs (preservesElimination hE Δ) hstep le_rfl hE w.source j hF s c
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hb
  have e : caseBody E F s c = Ξ.lam (Φ.lam b) := by
    simp [caseBody, Ξ, Φ, b, G, C, χ, Ctor.fieldTele, Ctx.lam, Tele.foldr_append]
  rw [e, hΞ.apps_lam (hΦ.approximates_lam hb).agrees v, hΦ.apps_lam hb.agrees u.right, ← hb.agrees u]
  have hψ : b.subst ψ = F.iotaRhs E s c fs gs := by
    have hfs : Subst.comp (χ.fieldOrdinary (n := m)) ψ = fs := by
      funext i
      simp [Subst.comp, ψ, CtorSig.fieldOrdinary, Expr.boundVars, χ]
    have hgs : Subst.comp (χ.fieldRecursive (n := m)) ψ = gs := by
      funext i
      simp [Subst.comp, ψ, CtorSig.fieldRecursive, Expr.boundVars, χ]
    simp only [b, Eliminator.iotaRhs_subst, hfs, hgs]
    simp [G, ψ, χ, Subst.comp_assoc]
  rw [← hψ, eval_subst]
  simp [b, G, χ, ψ, Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]

theorem Judgment.iota
    (hal : (E.get F.args.head).block.LargeElim E)
    (ht : Judgment E Δ Γ (F.iotaType E s c fs gs) (F.iotaType E s c fs gs) (.sort F.level))
    (hl : Judgment E Δ Γ (F.iotaLhs E s c fs gs) (F.iotaLhs E s c fs gs) (F.iotaType E s c fs gs))
    (hr : Judgment E Δ Γ (F.iotaRhs E s c fs gs) (F.iotaRhs E s c fs gs) (F.iotaType E s c fs gs)) :
    Judgment E Δ Γ (F.iotaLhs E s c fs gs) (F.iotaRhs E s c fs gs) (F.iotaType E s c fs gs) := by
  have ⟨_, _, hp, ha, _, hP, hh, _, _, _, hm, hc, hq⟩ := hF
  have e := Defeq.iota (F := F) hal (fun p => (hp p).eq) (fun i => (ha i).eq)
    hP hh (fun s => (hm s).eq) (fun s c => (hc s c).eq)
    (fun s c j => (hq s c j).eq) (fun f => (hf f).eq) (fun f => (hg f).eq) ht.eq hl.eq hr.eq
  apply ofRight e hr
  intro σ ρ w
  let a := F.args.subst σ
  let is := (F.targetIndices E s c fs).comp σ
  let y := a.ctor s c (fs.comp σ) (gs.comp σ)
  let t := name E Δ (a.ind s is) y
  let G := canonical E Δ (F.subst σ)
  let cases := fun d => eval E Δ (caseBody E F s d) σ ρ
  let xs := fun i => eval E Δ (fs i) σ ρ
  let ys := fun i => eval E Δ (gs i) σ ρ
  have hy : E[Δ] ⊢ y : a.ind s is := by
    have h := w.refl.sub (Defeq.ctor_congr (a₁ := F.args) (a₂ := F.args) hE (.id w.source)
      rfl rfl (fun p => (hp p).eq) (fun i => (ha i).eq) (fun f => (hf f).eq) (fun j => (hg j).eq))
    rw [IndArgs.ind_subst, IndArgs.ctor_subst] at h
    exact h
  have hz (hz : (E.get F.args.head).block.level{F.args.levels} = .zero) :
      (E.get F.args.head).block.Subsingleton E ∧ xs = ⊥ ∧ ys = ⊥ := by
    have hs := hal.subsingleton (ls := F.args.levels) (ν := fun _ => 0) (by simp [hz])
    have ey : ys = ⊥ := by
      funext i
      have h := j.recursiveFieldExpr hE w.source rfl rfl hp ha hf i
      dsimp only at h
      rw [hs.recursive_zero hz i] at h
      exact (hg i).empty h w
    exact ⟨hs, erased_values j hs hz w hp hf, ey⟩
  have ei : is = ((E.get a.head).block.ctors s c).targetIndex a.levels a.params (fs.comp σ) :=
    F.targetIndices_subst E s c fs σ
  have hd : eliminate E Δ s cases G (indexNames E Δ a s is) t
      (eval E Δ (F.args.ctor s c fs gs) σ ρ) = eval E Δ (F.iotaRhs E s c fs gs) σ ρ := by
    rw [ei] at hy ⊢
    rw [eval_eq E Δ (F.args.ctor s c fs gs)]
    exact eliminate_case hE w.target rfl rfl hy rfl hz fun _ _ ef eg =>
      apps_caseBody hE j hF hf hg w ef eg
  have hn := w.refl.name e
  have h := hr.fixed w
  rw [Eliminator.iotaType, motiveResult_subst] at hn h
  rw [eval_eq E Δ (F.iotaLhs E s c fs gs)]
  exact (congr(project E Δ $hn (eval E Δ (F.iotaType E s c fs gs) σ ρ, $hd))).trans h

end Metalean
