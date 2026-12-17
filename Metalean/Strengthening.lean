/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
import Metalean.Normalisation.Reification
import Metalean.Normalisation.Renaming
import Metalean.Normalisation.Coherence
import Metalean.Injectivity.Inversion
import Metalean.Typing.Inversion
import Metalean.Typing.Inductive
import Metalean.Typing.Env

namespace Metalean

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {a b A B : Expr ζ ℓ n}

theorem reflectDefeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (w : Embedding E Γ Δ σ)
    (ha : E[Γ] ⊢ a : A) (hb : E[Γ] ⊢ b : B)
    (he : E[Δ] ⊢ a.subst σ ≡ b.subst σ : A.subst σ) :
    E[Γ] ⊢ a ≡ b : A := by
  have ha' := computes hE hΓ ha
  have hb' := computes hE hΓ hb
  have eq := Form.rename_injective w.inj ((ha'.map w).eq_of_defeq hE w.target he (hb'.map w))
  exact ha'.defeq hE hΓ (eq.symm ▸ hb')

structure Strengthens (w : Embedding E Γ Δ σ) (a : Expr ζ ℓ n) : Prop where
  infer : ∀ {T}, E[Δ] ⊢ a.subst σ : T → ∃ A, E[Γ] ⊢ a : A

namespace Strengthens

variable {w : Embedding E Γ Δ σ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)

include hE

theorem inferType {T : Expr ζ ℓ m} (h : Strengthens w a) (ha : E[Δ] ⊢ a.subst σ : T) :
    ∃ A u, E[Γ] ⊢ a : A ∧ E[Γ] ⊢ A : .sort u ∧ E[Δ] ⊢ A.subst σ ≡ T : .sort u := by
  have ⟨_, hb⟩ := h.infer ha
  have ⟨_, ht⟩ := hb.regular
  have he := Defeq.uniqTy hE w.target (hb.substitution w.typed) ha
  exact ⟨_, _, hb, ht, he.sortEq hE w.target (ht.substitution w.typed)⟩

include hΓ

theorem check (h : Strengthens w a) (hA : E[Γ] ⊢ A typ)
    (ha : E[Δ] ⊢ a.subst σ : A.subst σ) :
    E[Γ] ⊢ a : A := by
  have ⟨_, _, hb, ht, he⟩ := h.inferType hE ha
  have ⟨_, hA⟩ := hA
  exact .defeqDF (reflectDefeq hE hΓ w ht hA he) hb

theorem pi {D : Expr ζ ℓ m} {C : Expr ζ ℓ (m + 1)}
    (h : Strengthens w a) (hf : E[Δ] ⊢ a.subst σ : .forallE D C) :
    ∃ D' C', E[Γ] ⊢ a : .forallE D' C' ∧ E[Γ] ⊢ D' typ ∧ E[Δ] ⊢ D ≡ D'.subst σ typ := by
  have ⟨_, _, ha, ht, he⟩ := h.inferType hE hf
  have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ht
  have ⟨_, hr, hc⟩ := hn.type_inv
  have hp := computes hE w.target he.right
  have ⟨_, _, _, _, _, _, eq⟩ := forallE_inv hp
  have hx := ((hn.map w).eq_of_defeq hE w.target he hp).trans eq
  cases hc with
  | pi hd =>
    have hπ := TypeEq.ofDefEq (he.symm.trans (hr.defeq.substitution w.typed))
    exact ⟨_, _, .defeqDF hr.defeq ha, ⟨_, hd.typed⟩, (hπ.forallE_inj hE w.target).1⟩
  | _ => cases hx

theorem sort {u : Level ℓ} (h : Strengthens w a)
    (ha : E[Δ] ⊢ a.subst σ : .sort u) :
    E[Γ] ⊢ a : .sort u :=
  h.check hE hΓ ⟨_, .sortDF⟩ ha

theorem family {es As : Fin k → Expr ζ ℓ n} (ih : ∀ i, Strengthens w (es i))
    (ht : ∀ i, (∀ j, j < i → E[Γ] ⊢ es j : As j) → E[Γ] ⊢ As i typ)
    (he : ∀ i, E[Δ] ⊢ (es i).subst σ : (As i).subst σ) (i : Fin k) :
    E[Γ] ⊢ es i : As i := by
  induction i using WellFoundedLT.induction with
  | ind i hlt => exact (ih i).check hE hΓ (ht i hlt) (he i)

theorem quotient {α r : Expr ζ ℓ n} {u : Level ℓ}
    (iα : Strengthens w α) (ir : Strengthens w r)
    (hα : E[Δ] ⊢ α.subst σ : .sort u) (hr : E[Δ] ⊢ r.subst σ : Quot.relType (α.subst σ)) :
    E[Γ] ⊢ α : .sort u ∧ E[Γ] ⊢ r : Quot.relType α := by
  have hα' := iα.sort hE hΓ hα
  exact ⟨hα', ir.check hE hΓ ⟨_, Quot.relType_congr hα'⟩ (by simpa [Quot.relType] using hr)⟩

end Strengthens

theorem liftTypable {τ : Subst ζ ℓ k n}
    (hΓ : E[Γ.snoc A] ⊢ ok) (hτ : ∀ i, ∃ T, E[Γ] ⊢ τ i : T) (i : Var (k + 1)) :
    ∃ T, E[Γ.snoc A] ⊢ τ.lift i : T := by
  cases i using Fin.lastCases with
  | last => exact ⟨_, by simpa using hΓ.varLast⟩
  | cast i =>
    have ⟨_, hi⟩ := hτ i
    exact ⟨_, by simpa using hi.wk A⟩

theorem strengthensSubst (hE : EnvWF E) (e : Expr ζ ℓ k)
    (hΓ : E[Γ] ⊢ ok) (w : Embedding E Γ Δ σ) {τ : Subst ζ ℓ k n}
    (hτ : ∀ i, ∃ T, E[Γ] ⊢ τ i : T) :
    Strengthens w (e.subst τ) := by
  induction e generalizing n m with (constructor; intro T he)
  | var i => exact hτ i
  | sort => exact ⟨_, .sortDF⟩
  | const η ls =>
    have ⟨_, ht⟩ := (hE.entryWF η).constType (Γ := Γ) ls
    exact ⟨_, .constDF ht⟩
  | ind η s ls ps is ip ii =>
    have hI := (hE.entryWF η).block
    have ⟨hp, hi⟩ := he.ind_typed hE
    have hp' := Strengthens.family hE hΓ (fun p => ip p hΓ w hτ)
      (Inductive.paramType_isType (ls := ls) hI) (by simpa using hp)
    exact ⟨_, .indDF hp' (Strengthens.family hE hΓ (fun i => ii i hΓ w hτ)
      (fun i => Inductive.indexType_isType (hI.indices s) i hΓ hp') (by simpa using hi))⟩
  | ctor η s c ls ps fs rs ip ifs ir =>
    have hI := (hE.entryWF η).block
    have ⟨hp, hf, hr⟩ := he.ctor_typed hE
    have hp' := Strengthens.family hE hΓ (fun p => ip p hΓ w hτ)
      (Inductive.paramType_isType (ls := ls) hI) (by simpa using hp)
    have hf' := Strengthens.family hE hΓ (fun f => ifs f hΓ w hτ)
      (fun f hlt => ⟨_, (hI.ctors s c).ordinaryFieldExpr_congr hI.params f hp' hlt⟩)
      (by simpa using hf)
    refine ⟨_, .ctor_congr hI hp' hf' fun r => ?_⟩
    exact (ir r hΓ w hτ).check hE hΓ ((hI.ctors s c).recursiveFieldExpr rfl r hΓ hp' hf')
      (by simpa using hr r)
  | recr η s ls u ps ms cs is a ip im ic ii ia =>
    have hI := (hE.entryWF η).block
    have ⟨hl, hp, hm, hc, hi, ha⟩ := he.recr_typed hE
    have hp' := Strengthens.family hE hΓ (fun p => ip p hΓ w hτ)
      (Inductive.paramType_isType (ls := ls) hI) (by simpa using hp)
    have hm' (t) := (im t hΓ w hτ).check hE hΓ
      (Inductive.motiveType_congr (l := u) (s := t) hI hp').left (by simpa using hm t)
    have hi' := Strengthens.family hE hΓ (fun i => ii i hΓ w hτ)
      (fun i => Inductive.indexType_isType (hI.indices s) i hΓ hp') (by simpa using hi)
    refine ⟨_, .recr hl hp' hm' (fun t c => ?_) hi' ?_⟩
    · exact (ic t c hΓ w hτ).check hE hΓ (Inductive.caseFnType_congr hI hp' hm').left
        (by simpa using hc t c)
    exact (ia hΓ w hτ).check hE hΓ ⟨_, .indDF hp' hi'⟩ ha
  | quot η u α r iα ir =>
    have ⟨hα, hr⟩ := he.quot_formation_inv
    have ⟨hα', hr'⟩ := (iα hΓ w hτ).quotient hE hΓ (ir hΓ w hτ) hα hr
    exact ⟨_, .quotDF hα' hr'⟩
  | quotMk η u α r a iα ir ia =>
    have ⟨hα, hr, ha⟩ := he.quotMk_typed
    have ⟨hα', hr'⟩ := (iα hΓ w hτ).quotient hE hΓ (ir hΓ w hτ) hα hr
    exact ⟨_, .quotMkDF hα' hr' ((ia hΓ w hτ).check hE hΓ ⟨_, hα'⟩ ha)⟩
  | quotLift η u v α r β f p a iα ir iβ ihf ihp ia =>
    have hEq := hE.eqBlock η
    have ⟨hα, hr, hβ, hf, hp, ha⟩ := he.quotLift_typed hEq
    have ⟨hα', hr'⟩ := (iα hΓ w hτ).quotient hE hΓ (ir hΓ w hτ) hα hr
    have hβ' := (iβ hΓ w hτ).sort hE hΓ hβ
    have hf' := (ihf hΓ w hτ).check hE hΓ ⟨_, .forallEDF hα' (hβ'.wk _) (hβ'.wk _)⟩
      (by simpa using hf)
    refine ⟨_, .quotLiftDF hα' hr' hβ' hf' ?_ ((ia hΓ w hτ).check hE hΓ ⟨_, .quotDF hα' hr'⟩ ha)⟩
    apply (ihp hΓ w hτ).check hE hΓ ⟨_, Quot.compatType_congr hEq hα' hr' hβ' hf'⟩
    simpa [Quot.compatType, Quot.eqApp, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one] using hp
  | quotInd η u α r β f a iα ir iβ ihf ia =>
    have ⟨hα, hr, hβ, hf, ha⟩ := he.quotInd_typed
    have ⟨hα', hr'⟩ := (iα hΓ w hτ).quotient hE hΓ (ir hΓ w hτ) hα hr
    have hq := Defeq.quotDF (η := η) hα' hr'
    have hβ' := (iβ hΓ w hτ).check hE hΓ
      ⟨_, .forallEDF hq (.sortDF (l := .zero)) .sortDF⟩ hβ
    have ha' := (ia hΓ w hτ).check hE hΓ ⟨_, hq⟩ ha
    refine ⟨_, .quotIndDF hα' hr' hβ' ?_ ha' (.app hβ' ha')⟩
    apply (ihf hΓ w hτ).check hE hΓ ⟨_, Quot.minorType_congr hα' hr' hβ'⟩
    simpa [Quot.minorType, Quot.minorQuotMk] using hf
  | app f a ihf ia =>
    have ⟨_, _, hf, ha, _⟩ := he.app_inv
    have ⟨_, _, hf', hd, eq⟩ := (ihf hΓ w hτ).pi hE hΓ hf
    exact ⟨_, .app hf' ((ia hΓ w hτ).check hE hΓ hd (eq.conv ha))⟩
  | lam A b iA ib =>
    have ⟨_, ⟨_, hA⟩, hb, _⟩ := he.lam_inv
    have hA' := (iA hΓ w hτ).sort hE hΓ hA
    have hΓ' := hΓ.snoc ⟨_, hA'⟩
    have ⟨_, _, hb', ht, _⟩ := (ib hΓ' (w.snoc ⟨_, hA'⟩) (liftTypable hΓ' hτ)).inferType hE hb
    exact ⟨_, .lamDF hA' ht ht hb' hb'⟩
  | forallE A B iA iB =>
    have ⟨_, _, hA, hB, _⟩ := he.forallE_ty_inv
    have hA' := (iA hΓ w hτ).sort hE hΓ hA
    have hΓ' := hΓ.snoc ⟨_, hA'⟩
    have hB' := (iB hΓ' (w.snoc ⟨_, hA'⟩) (liftTypable hΓ' hτ)).sort hE hΓ' hB
    exact ⟨_, .forallEDF hA' hB' hB'⟩
  | letE A v b iA iv ib =>
    have ⟨_, ⟨_, hA⟩, hv, hb, _⟩ := he.letE_inv
    have hA' := (iA hΓ w hτ).sort hE hΓ hA
    have hv' := (iv hΓ w hτ).check hE hΓ ⟨_, hA'⟩ hv
    have hτ' : ∀ i, ∃ T, E[Γ] ⊢ τ.extend (v.subst τ) i : T := by
      simpa [Fin.forall_fin_succ'] using And.intro hτ (Exists.intro _ hv')
    rw [← Expr.inst_subst, Expr.inst_subst_lift] at hb
    have ⟨_, _, hb', ht, _⟩ := (ib hΓ w hτ').inferType hE hb
    rw [← Expr.inst_subst_lift] at hb'
    exact ⟨_, (Defeq.zeta hA' hv' ht hb').left⟩

public theorem Defeq.strengthen {e₁ e₂ : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ.snoc B] ⊢ ok →
    E[Γ.snoc B] ⊢ e₁.wk ≡ e₂.wk : A.wk →
    E[Γ] ⊢ e₁ ≡ e₂ : A := by
  intro hE (.snoc hΓ hB) he
  let w := Embedding.wk hΓ hB
  have hs (e : Expr ζ ℓ n) : Strengthens w e := by
    simpa using strengthensSubst hE e hΓ w (τ := Subst.id) (fun i => ⟨_, CtxWF.var i hΓ⟩)
  simp only [← Expr.subst_wk] at he
  have ⟨_, ht⟩ := he.regular
  have hA : E[Γ] ⊢ A typ := ⟨_, (hs A).sort hE hΓ ht⟩
  have ⟨_, h₂⟩ := (hs e₂).infer he.right
  exact reflectDefeq hE hΓ w ((hs e₁).check hE hΓ hA he.left) h₂ he

end Metalean
