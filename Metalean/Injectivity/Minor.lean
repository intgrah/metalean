/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Applications
public import Metalean.Injectivity.Lifting

import Metalean.Syntax.Inductive.Iota.Substitution
import Metalean.Typing.Env
import Metalean.Typing.Inductive

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}
  {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
  {xs : Subst ζ ℓ (ι.ctors s c).nrecFields m}

theorem Approximates.iotaRhs {us : Fin (ι.ctors s c).nrecFields → Level ℓ}
    (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (hc : Judgment E Δ Γ (F₁.minor s c) (F₂.minor s c) (F₁.caseFnType E s c))
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f)
      (((E.get F₁.args.head).block.ctors s c).ordinaryFieldExpr F₁.args.levels F₁.args.params fs f))
    (hx : ∀ j, Judgment E Δ Γ (xs j) (xs j)
      (((E.get F₁.args.head).block.ctors s c).recursiveFieldExpr F₁.args fs j))
    (hd : ∀ j,
      let Ξ := Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params
      LiftingEq E Ξ (us j) (F₁.field E s c j) (F₂.field E s c j) ∧
      Approximates E Δ r (Ξ.snoc (F₁.field E s c j).type)
        (F₁.field E s c j).value (F₂.field E s c j).value) :
    Approximates E Δ r Γ (F₁.iotaRhs E s c fs xs) (F₂.iotaRhs E s c fs xs) := by
  let χ := ι.ctors s c
  let C := (E.get F₁.args.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let Φ := Lifting.tele (F₁.field E s c)
  let σ : Subst ζ ℓ (m + χ.nfields) m := Fin.append Subst.id fs
  let ih₁ := F₁.iotaIH E s c fs xs
  let ih₂ := F₂.iotaIH E s c fs xs
  have hB := (hE.entryWF F₁.args.head).block
  have hΞ := (hB.ctors s c).ordinaryFieldTele hp
  have hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok :=
    (hΞ.append (Lifting.tele_congr fun j => (hd j).1.toPredicateEq).left).appendCtxWF hΓ
  have hσ (i : Var (m + χ.nfields)) : Judgment E Δ Γ (σ i) (σ i) (((Γ ++ Ξ).get i).subst σ) :=
    Judgment.extendFamily (Judgment.id hΓ) (fun f => by simpa [Ξ, C] using hf f) i
  have hx' j : Judgment E Δ Γ (xs j) (xs j) ((F₁.field E s c j).subst σ).type := by
    rw [Eliminator.field_subst_type]
    exact hx j
  have hsub j (i : Var (m + χ.nfields + 1)) :
      Judgment E Δ Γ (σ.extend (xs j) i) (σ.extend (xs j) i)
        ((((Γ ++ Ξ).snoc (F₁.field E s c j).type).get i).subst (σ.extend (xs j))) := by
    cases i using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, Expr.wk_subst_extend, Subst.extend_last]
      exact hx' j
    | cast i =>
      rw [Ctx.get_snoc _ _ i.castSucc (Nat.ne_of_lt i.isLt), Expr.wk_subst_extend, Subst.extend_castSucc]
      exact hσ i
  have hh' j : E[Γ] ⊢ ih₁ j ≡ ih₂ j : ((F₁.field E s c j).subst σ).predicate.inst (xs j) := by
    have h := (hd j).1.value.substitution (fun i => (hsub j i).eq)
    simpa [ih₁, ih₂, Eliminator.iotaIH, Lifting.subst, Expr.inst_subst_lift] using h
  have ha' j : Approximates E Δ r Γ (ih₁ j) (ih₂ j) := by
    have hΓ' := (hΞ.appendCtxWF hΓ).snoc ⟨_, (hd j).1.type.left⟩
    have h := (hd j).2.subst hΓ' (hsub j)
    simpa [ih₁, ih₂, Eliminator.iotaIH, Lifting.subst, Expr.inst_subst_lift] using h
  have hs : E[Γ] ⊢ χ.caseSubst fs xs ih₁ ≡ χ.caseSubst fs xs ih₂ ⊣ Γ ++ (Ξ ++ Φ) := by
    intro i
    exact Eliminator.forall_caseSubst
      (motive := fun i e t => E[Γ] ⊢ e ≡ χ.caseSubst fs xs ih₂ i : t)
      (fun v => by
        rw [CtorSig.caseSubst, Fin.append_left, Fin.append_left]
        exact hΓ.var v)
      (fun f => by
        rw [CtorSig.caseSubst, Fin.append_left, Fin.append_right]
        exact (hf f).eq)
      (fun j => by
        rw [CtorSig.caseSubst, Fin.append_right, Fin.interleave_left]
        exact (hx' j).eq)
      (fun j => by
        rw [CtorSig.caseSubst, Fin.append_right, Fin.interleave_right]
        exact hh' j) i
  refine Approximates.apps hstep he hw hc
    hs (fun f => (hf f).approximates he) (fun i => ?_)
  cases i using Fin.interleaveCases with
  | left j => simpa using (hx j).approximates he
  | right j => simpa using ha' j

end Metalean
