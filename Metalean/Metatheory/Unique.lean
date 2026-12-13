/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Metatheory.Injectivity
import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e t t₁ t₂ : Expr ζ ℓ n}

theorem Defeq.uniqTy :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e : t₁ →
    E[Γ] ⊢ e : t₂ →
    E[Γ] ⊢ t₁ ≡ t₂ typ := by
  intro hE hΓ h₁ h₂
  induction h₁.generation with
  | var ht => exact ht.trans h₂.var_inv.symm
  | sort ht => exact ht.trans h₂.sort_inv.symm
  | const ht => exact ht.trans h₂.const_inv.symm
  | ind ht => exact ht.trans h₂.ind_result.symm
  | ctor ht _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.ctor_result.symm
  | recr ht _ _ _ _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.recr_result.symm
  | quot ht => exact ht.trans h₂.quot_inv.symm
  | quotMk ht hα hr => exact (ht.trans (.ofDefEq (.quotDF hα hr))).trans h₂.quotMk_inv.symm
  | quotLift ht _ _ hβ => exact (ht.trans (.ofDefEq hβ)).trans h₂.quotLift_inv.symm
  | quotInd ht _ _ _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.quotInd_inv.symm
  | app ht hf ha _ ih =>
    have ⟨_, _, hf₂, _, ht₂⟩ := h₂.app_inv
    have ⟨_, hc, _⟩ := (ih hΓ hf hf₂).forallE_inj hE hΓ
    exact ht.trans ((hc.inst_congr₂ ha).trans ht₂.symm)
  | lam ht hd hb _ ih =>
    have ⟨_, _, hb₂, ht₂⟩ := h₂.lam_inv
    have ⟨_, hd⟩ := hd
    exact ht.trans ((TypeEq.forallE_cod hd (ih (hΓ.snoc ⟨_, hd⟩) hb hb₂)).trans ht₂.symm)
  | forallE ht hd hc _ _ ihd ihc =>
    have ⟨_, _, hd₂, hc₂, ht₂⟩ := h₂.forallE_ty_inv
    obtain rfl := (ihd hΓ hd hd₂).sort_inj hE hΓ
    have hΓ' := hΓ.snoc ⟨_, hd⟩
    obtain rfl := (ihc hΓ' hc hc₂).sort_inj hE hΓ'
    exact ht.trans ht₂.symm
  | letE ht _ _ hb _ ih =>
    have ⟨_, _, _, hb₂, ht₂⟩ := h₂.letE_inv
    exact ht.trans ((ih hΓ hb hb₂).trans ht₂.symm)

theorem TypeEq.sort_uniq :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    ∃ l, E[Γ] ⊢ t₁ ≡ t₂ : .sort l := by
  intro hE hΓ h
  induction h using Relation.TransGen.trans_induction_on with
  | single h => exact h
  | trans _ _ ih₁ ih₂ =>
    have ⟨l₁, h₁⟩ := ih₁
    have ⟨l₂, h₂⟩ := ih₂
    obtain rfl := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h₁.right h₂.left)
    exact ⟨l₁, h₁.trans h₂⟩

end Metalean
