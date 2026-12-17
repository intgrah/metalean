/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
import Metalean.Typing.Substitution
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n : Nat} {Γ : Ctx ζ ℓ 0 n} {e e₁ e₂ t : Expr ζ ℓ n}

theorem Defeq.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ{ls}] ⊢ e₁{ls} ≡ e₂{ls} : t{ls} := by
  intro d
  induction d with
    simp -failIfUnchanged [Ctx.get_instL] at *
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF ih
  | indDF _ _ ihp ihi => exact .indDF ihp ihi
  | ctorDF _ _ _ _ _ _ ihp ihf ihr iht ihtr ihres =>
    exact .ctorDF ihp ihf ihr iht ihtr ihres
  | recrDF ha _ _ _ _ _ _ ihp ihm ihc ihi ihmaj ihres =>
    exact .recrDF (ha.instL ls) ihp ihm ihc ihi ihmaj ihres
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht₁' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht iht₁' iht₂' => exact .forallEDF iht iht₁' iht₂'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    exact .beta iht iht' ihe' ihe ihres ihinst
  | zeta _ _ _ _ iht ihv ihr ihinst => exact .zeta iht ihv ihr ihinst
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    exact .eta iht iht' ihtwk ihewk ihe
  | etaStruct hs _ _ _ ihp ihmaj ihr => exact .etaStruct hs ihp ihmaj ihr
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hl _ _ _ _ _ _ _ _ ihp ihm ihc ihf ihr iht ih₁ ih₂ =>
    exact .iota hl ihp ihm ihc ihf ihr iht ih₁ ih₂
  | quotDF _ _ ihα ihr => exact .quotDF ihα ihr
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF ihα ihr iha
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF ihα ihr ihβ ihf ihh iha
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres =>
    exact .quotIndDF ihα ihr ihβ ihf iha ihres
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
    exact .quotIota ihα ihr ihβ ihf ihh iha ih₁ ih₂
  | delta _ _ iht ihv => exact .delta iht ihv

theorem CtxWF.instLevel (ls : Param ℓ → Level ℓ') :
    E[Γ] ⊢ ok →
    E[Γ{ls}] ⊢ ok := by
  intro hΓ
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
      have ⟨u, ht⟩ := ht
      exact .snoc ih ⟨u{ls}, ht.instLevel ls⟩

end Metalean
