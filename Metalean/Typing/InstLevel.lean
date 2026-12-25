/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs

import Metalean.Syntax.Structure.Naturality

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n : Nat} {Γ : Ctx ζ ℓ 0 n} {e e₁ e₂ t : Expr ζ ℓ n}

private theorem compatType_instL (ls : Param ℓ → Level ℓ') (η : Head ζ (.inductive Eq.sig))
    (u : Level ℓ) (α r β f : Expr ζ ℓ n) :
    (Quot.compatType η u α r β f){ls} = Quot.compatType η u{ls} α{ls} r{ls} β{ls} f{ls} := by
  simp [Quot.compatType, Quot.eqApp, funext_iff]

private theorem posField_inst_eq {ι : IndSig} {d : FieldSig ι.toIndArity}
    (ls : Param ℓ → Level ℓ') (fd : PosField ζ ℓ n d) : fd{ls} = fd.instL ls := rfl

private theorem posField_instL {ι : IndSig} (ls : Param ℓ → Level ℓ')
    (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields) :
    (a.posField E s c j).instL ls = a{ls}.posField E s c j := by
  change (a.posField E s c j){ls} = _
  simp [IndArgs.posField]

theorem Defeq.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ{ls}] ⊢ e₁{ls} ≡ e₂{ls} : t{ls} := by
  intro d
  induction d using Defeq.rec
    (motive_2 := fun {_} Δ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ _ =>
      E[Δ{ls}] ⊢ [F₁{ls}; fd₁{ls}] q₁.instL ls ≡ [F₂{ls}; fd₂{ls}] q₂.instL ls) with
    simp -failIfUnchanged only [Ctor.ordinaryFieldExpr, Inductive.paramType_instL, Ctx.instL_append,
      Inductive.inputTele_instL, Expr.inst_sort, Level.inst_inst, Ctor.fieldType_instL,
      Ctor.positiveFieldExpr_instL, IndArgs.ind_instL, Ctor.targetIndex_tuple_instL,
      IndArgs.ctor_instL, Projectible.projectionType_instL, Ctx.inst_snoc,
      Eliminator.motiveType_instL, Eliminator.caseFnType_instL,
      Ctor.ordinaryFieldTeleAux_instL, Eliminator.instL_subst, Subst.wkN_instL,
      posField_inst_eq, posField_instL, Eliminator.iotaType_instL,
      Eliminator.iotaLhs_instL, Eliminator.iotaRhs_instL, Ctx.get_instL, Expr.inst_var,
      Eliminator.ofLiftings_instL, PosField.interpret_instL, BlockElim.instL,
      FieldElim.instL, Subst.wk_instL, Expr.instL_wkClosed, Expr.instL_instL,
      Expr.inst_const, Expr.instL_inst, Expr.instL_app, Expr.inst_lam,
      Expr.instL_wk, Expr.inst_forallE, Expr.instL_wkFrom, Level.inst_imax,
      Expr.inst_letE, Level.inst_zero, Expr.appList_cons, Expr.appList_nil,
      Expr.inst_ind, Fin.isValue, InstLevel.inst_vecCons,
      InstLevel.inst_vecEmpty, Expr.inst_quot, Expr.inst_quotLift,
      Expr.inst_quotMk, Expr.inst_quotInd, Level.inst_max,
      Level.inst_one, Level.inst_succ, Inductive.motiveResult,
      Inductive.indexType_instL, Expr.instL_apps,
      Eliminator.apply_instL, Projectible.indices_instL,
      Projectible.rebuildTerm_instL] at *
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF ih
  | indDF hη hl _ _ _ ihp iha ihi =>
    exact .indDF hη (congrArg (InstLevel.inst ls) hl) ihp iha ihi
  | ctorDF hη hl _ _ _ _ _ _ _ ihp iha ihf ihr iht ihtr ihres =>
    exact .ctorDF hη (congrArg (InstLevel.inst ls) hl) ihp iha ihf ihr iht ihtr ihres
  | @projDF _ _ _ _ a₂ _ _ _ _ _ _ h hη hl _ _ _ _ ihp iha ihm iht =>
    exact .projDF (a₂ := a₂{ls}) h hη (congrArg (InstLevel.inst ls) hl) ihp iha ihm iht
  | @projCtor _ _ _ a _ _ f _ _ _ h _ _ _ _ _ _ _ ihp iha ihf ihx iht ihl ihr =>
    cases f <;> exact .projCtor (a := a{ls}) h ihp iha ihf ihx iht ihl ihr
  | recrDF hη hl _ _ hv _ _ hu hr _ _ _ _ _ _ ihp iha ihP ihh ihm ihc ihq ihi ihmaj ihres =>
    exact .recrDF hη (congrArg (InstLevel.inst ls) hl) ihp iha (congrArg (InstLevel.inst ls) hv)
      ihP ihh (congrArg (InstLevel.inst ls) hu) (hr.instL ls) ihm ihc ihq ihi ihmaj ihres
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht₁' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht iht₁' iht₂' => exact .forallEDF iht iht₁' iht₂'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    exact .beta iht iht' ihe' ihe ihres ihinst
  | zeta _ _ _ _ iht ihv ihr ihinst => exact .zeta iht ihv ihr ihinst
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe => exact .eta iht iht' ihtwk ihewk ihe
  | @etaStruct _ _ _ a _ _ _ _ hs _ _ _ _ ihp iha ihmaj ihr =>
    exact .etaStruct (a := a{ls}) hs ihp iha ihmaj ihr
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hl _ _ _ _ _ _ _ _ _ _ _ _ ihp iha ihP ihh ihm ihc ihq ihfs ihxs iht ih₁ ih₂ =>
    exact .iota hl ihp iha ihP ihh ihm ihc ihq ihfs ihxs iht ih₁ ih₂
  | quotDF _ _ ihα ihr => exact .quotDF ihα ihr
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF ihα ihr iha
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF ihα ihr ihβ ihf (by rw [← compatType_instL]; simpa using ihh) iha
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres => exact .quotIndDF ihα ihr ihβ ihf iha ihres
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
    exact .quotIota ihα ihr ihβ ihf (by rw [← compatType_instL]; simpa using ihh) iha ih₁ ih₂
  | delta _ _ iht ihv => exact .delta iht ihv
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ihe ihm ihc ihq =>
    exact .nested (by simpa [Inductive.inputTele, InstLevel.inst_tuple] using ihe)
      (hr.instL ls) ihm ihc fun s c j => by
      simpa using! ihq s c j

theorem CtxWF.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ ok →
    E[Γ{ls}] ⊢ ok :=
  Tele.Forall.map _ fun _ _ ⟨u, ht⟩ => ⟨u{ls}, ht.instLevel ls⟩

theorem TeleWF.instLevel {m : Nat} {Δ : Ctx ζ ℓ n m} {P : Level ℓ → Prop} {Q : Level ℓ' → Prop}
    (ls : Param ℓ → Level ℓ') (hPQ : ∀ {u}, P u → Q u{ls}) :
    E[Γ] ⊢ Δ ctx[P] →
    E[Γ{ls}] ⊢ Δ{ls} ctx[Q] :=
  Tele.Forall.map _ fun _ _ ⟨u, hu, ht⟩ => ⟨u{ls}, hPQ hu, by
    simpa using! ht.instLevel ls⟩

end Metalean
