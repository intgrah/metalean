/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs

import Metalean.Strengthening.Choice
import Metalean.Strengthening.Recursor
import Metalean.Typing.Structure

namespace Metalean

open Normalisation Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {a b A B : Expr ζ ℓ n}

theorem strengthensSubst (hE : EnvWF E) (e : Expr ζ ℓ k)
    (hΓ : E[Γ] ⊢ ok) (w : Embedding E Γ Δ σ) {τ : Subst ζ ℓ k n}
    (hτ : ∀ i, ∃ T, E[Γ] ⊢ τ i : T) :
    Strengthens w (e.subst τ) := by
  induction e using Expr.rec
    (motive_2 := fun _ _ _ q => ∀ {n m} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ},
      E[Γ] ⊢ ok → ∀ (w : Embedding E Γ Δ σ) {τ},
      (∀ i, ∃ T, E[Γ] ⊢ τ i : T) → StrengthensChoice w (q.subst τ))
    (motive_3 := fun _ _ b => ∀ {n m} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ},
      E[Γ] ⊢ ok → ∀ (w : Embedding E Γ Δ σ) {τ},
      (∀ i, ∃ T, E[Γ] ⊢ τ i : T) → StrengthensBlock w (b.subst τ))
    generalizing n m with (try (apply Strengthens.mk; intro T he))
  | var i => exact hτ i
  | sort => exact ⟨_, .sortDF⟩
  | const η ls =>
    have ⟨_, ht⟩ := (hE.entryWF η).constType (Γ := Γ) ls
    exact ⟨_, .constDF ht⟩
  | ind η s ls ps as is ip ia ii =>
    let a := (IndArgs.mk η ls ps as).subst τ
    have hI := (hE.entryWF η).block
    have ⟨hp, ha, hi⟩ := Defeq.ind_typed (a := a.subst σ) (is := fun i => ((is i).subst τ).subst σ)
      hE w.target he
    have hp' := Strengthens.family hE hΓ (fun p => ip p hΓ w hτ)
      (Inductive.paramType_isType hI)
      (by simpa [-Expr.subst_subst] using! hp)
    have ha' := Strengthens.inputs hE hΓ
      (fun i _ h => ia i h (w.liftN h) (liftTypableN h hτ)) hp' ha
    have hi' := Strengthens.family hE hΓ (fun i => ii i hΓ w hτ)
      (fun i => Inductive.indexType_isType (hI.indices s) i hΓ hp')
      (by simpa [-Expr.subst_subst] using! hi)
    exact ⟨_, Defeq.indDF rfl rfl hp' ha' hi'⟩
  | ctor η s c ls ps as fs rs ip ia ifs ir =>
    let a := (IndArgs.mk η ls ps as).subst τ
    have hI := (hE.entryWF η).block
    have ⟨hp, ha, hf, hr⟩ := Defeq.ctor_typed (a := a.subst σ)
      (fds := fun f => ((fs f).subst τ).subst σ) (recFds := fun r => ((rs r).subst τ).subst σ)
      hE w.target he
    have hp' := Strengthens.family hE hΓ (fun p => ip p hΓ w hτ)
      (Inductive.paramType_isType hI)
      (by simpa [-Expr.subst_subst] using! hp)
    have ha' := Strengthens.inputs hE hΓ
      (fun i _ h => ia i h (w.liftN h) (liftTypableN h hτ)) hp' ha
    have hf' := Strengthens.family hE hΓ (fun f => ifs f hΓ w hτ)
      (fun f hlt => ⟨_, (hI.ctors s c).ordinaryFieldExpr_congr hI.params f hp' hlt⟩)
      (by simpa [-Expr.subst_subst] using! hf)
    have hr' r := (ir r hΓ w hτ).check hE hΓ
      ((hI.ctors s c).recursiveFieldExpr (a := a) hE hΓ r hp' ha' hf')
      (by simpa [-Expr.subst_subst] using! hr r)
    exact ⟨_, Defeq.ctor_congr
      hE (.id hΓ) rfl rfl hp' ha' hf' hr'⟩
  | proj idx x ix =>
    have ⟨ι, a, s, c, h, f, hidx, _, _, hm, _⟩ :=
      Defeq.proj_typed (maj := (x.subst τ).subst σ) hE w.target he
    have ⟨_, _, hm', ht, eq⟩ := (ix hΓ w hτ).inferType hE hm
    have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ht
    have ⟨_, hr, hc⟩ := hn.type_inv
    have htarget := computes hE w.target eq.right
    have ⟨_, _, _, _, hshape⟩ := htarget.ind_inv
    have hx := ((hn.map w).eq_of_defeq hE w.target eq htarget).trans hshape
    cases hc with
    | @ind _ _ κ η t ls ps as is _ _ _ hp ha _ =>
      let b := IndArgs.mk η ls ps as
      have hd : E[Δ] ⊢ (b.ind t is).subst σ ≡ a.ind s h.indices typ :=
        .ofDefEq ((hr.defeq.substitution w.typed).symm.trans eq)
      rw [IndArgs.ind_subst] at hd
      have ⟨hk, hη, hs⟩ := hd.ind_head hE w.target
      cases hk
      have hhead : η = a.head := eq_of_heq hη
      subst η
      have hs := eq_of_heq hs
      subst t
      have hv := Defeq.defeqDF hr.defeq hm'
      rw [h.indices_eq is] at hv
      rw [← hidx]
      exact ⟨_, h.projection_hasType (a := b) hE (.id hΓ) f
        (fun p => (hp p).typed) (fun i => (ha i).typed) hv⟩
    | _ => cases hx
  | recr η s ls ps as vs preds secs b is x ip ia iP ih ib ii ix =>
    cases b with
    | mk u ms cs qs =>
      let F := (Eliminator.mk ⟨η, ls, ps, as⟩ vs preds secs u ms cs qs).subst τ
      exact (Strengthens.recr (F := F) hE hΓ
        (fun p => ip p hΓ w hτ)
        (fun i _ h => ia i h (w.liftN h) (liftTypableN h hτ))
        (fun i _ h ha => iP i (h.snoc ha) ((w.liftN h).snoc ha)
          (liftTypable (h.snoc ha) (liftTypableN h hτ)))
        (fun i _ h ha => ih i (h.snoc ha) ((w.liftN h).snoc ha)
          (liftTypable (h.snoc ha) (liftTypableN h hτ)))
        (ib hΓ w hτ) (fun i => ii i hΓ w hτ) (ix hΓ w hτ)).infer he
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
    have hβ' := (iβ hΓ w hτ).check hE hΓ ⟨_, .sortDF (l := v)⟩ hβ
    have hf' := (ihf hΓ w hτ).check hE hΓ ⟨_, .forallEDF hα' (hβ'.wk _) (hβ'.wk _)⟩
      (by simpa using hf)
    refine ⟨_, .quotLiftDF hα' hr' hβ' hf' ?_ ((ia hΓ w hτ).check hE hΓ ⟨_, .quotDF hα' hr'⟩ ha)⟩
    apply (ihp hΓ w hτ).check hE hΓ ⟨_, Quot.compatType_congr hEq hα' hr' hβ' hf'⟩
    rw [Quot.compatType_subst]
    exact hp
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
    have ⟨_, _, hf', ht, eq⟩ := (ihf hΓ w hτ).inferType hE hf
    have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ht
    have ⟨_, hr, hc⟩ := hn.type_inv
    have hx := ((hn.map w).eq_of_defeq hE w.target eq (computes hE w.target eq.right)).trans
      ((normalisation hE ℓ).forallE w.target ⟨_, eq.right⟩)
    cases hc with
    | pi hd =>
      have hπ := TypeEq.ofDefEq (eq.symm.trans (hr.defeq.substitution w.typed))
      have ha' := (hπ.forallE_inj hE w.target).1.conv ha
      exact ⟨_, .app (.defeqDF hr.defeq hf') ((ia hΓ w hτ).check hE hΓ ⟨_, hd.typed⟩ ha')⟩
    | _ => cases hx
  | lam A b iA ib =>
    have ⟨_, ⟨u, hA⟩, hb, _⟩ := he.lam_inv
    have hA' := (iA hΓ w hτ).check hE hΓ ⟨_, .sortDF (l := u)⟩ hA
    have hΓ' := hΓ.snoc ⟨_, hA'⟩
    have ⟨_, _, hb', ht, _⟩ := (ib hΓ' (w.snoc ⟨_, hA'⟩) (liftTypable hΓ' hτ)).inferType hE hb
    exact ⟨_, .lamDF hA' ht ht hb' hb'⟩
  | forallE A B iA iB =>
    have ⟨u, v, hA, hB, _⟩ := he.forallE_ty_inv
    have hA' := (iA hΓ w hτ).check hE hΓ ⟨_, .sortDF (l := u)⟩ hA
    have hΓ' := hΓ.snoc ⟨_, hA'⟩
    have hB' := (iB hΓ' (w.snoc ⟨_, hA'⟩) (liftTypable hΓ' hτ)).check hE hΓ' ⟨_, .sortDF (l := v)⟩ hB
    exact ⟨_, .forallEDF hA' hB' hB'⟩
  | letE A v b iA iv ib =>
    have ⟨_, ⟨u, hA⟩, hv, hb, _⟩ := he.letE_inv
    have hA' := (iA hΓ w hτ).check hE hΓ ⟨_, .sortDF (l := u)⟩ hA
    have hv' := (iv hΓ w hτ).check hE hΓ ⟨_, hA'⟩ hv
    have hτ' : ∀ i, ∃ T, E[Γ] ⊢ τ.extend (v.subst τ) i : T := by
      simpa [Fin.forall_fin_succ'] using And.intro hτ (Exists.intro _ hv')
    rw [← Expr.inst_subst, Expr.inst_subst_lift] at hb
    have ⟨_, _, hb', ht, _⟩ := (ib hΓ w hτ').inferType hE hb
    rw [← Expr.inst_subst_lift] at hb'
    exact ⟨_, (Defeq.zeta hA' hv' ht hb').left⟩
  | skip =>
    exact ⟨fun _ _ _ _ _ _ _ _ => .skip⟩
  | leaf =>
    constructor
    intro fields F r Ξ ps fd ρ hd hΞ _ _ _ _ _ _ h
    cases fd
    exact .leaf
  | input =>
    constructor
    intro fields F r Ξ ps fd ρ hd hΞ _ _ _ _ _ _ h
    cases fd
    exact .input
  | @pi _ _ _ q ih n m Γ Δ σ hΓ w τ hτ =>
    constructor
    intro fields F r Ξ ps fd ρ hd hΞ _ hp₀ hP hm hρ
    dsimp only
    intro hq
    have @RecFieldWF.pi _ _ _ _ _ _ _ t _ _ _ ht hb := hd
    have .pi he := hq
    have ht' := ht.instLevel F.args.levels
    have hA : E[Γ] ⊢ t{F.args.levels}.subst ρ typ := ⟨_, ht'.substitution hρ⟩
    let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{F.args.levels}.subst ρ)
    have hΓ' := hΓ.snoc hA
    have ih' := ih hΓ' (w.snoc hA) (liftTypable hΓ' hτ)
    apply ChoiceEq.pi
    apply ih'.check hb (hΞ.snoc ⟨_, ht⟩) hΓ' (params_lift hp₀) (hP.wkN (Θ := Θ))
      (Defeq.motives_wkN (Θ := Θ) hm) (hρ.lift ⟨_, ht'⟩)
    have hw := Subst.wkN_comp_liftN σ 1
    simp only [Subst.liftN] at hw
    simpa [hw] using! he
  | @nested _ _ _ _ _ _ _ _ ib ie n m Γ Δ σ hΓ w τ hτ =>
    exact .nested hE (ib hΓ w hτ) (fun i _ h => ie i h (w.liftN h) (liftTypableN h hτ))
  | @mk _ _ _ _ _ _ im ic iq n m Γ Δ σ hΓ w τ hτ =>
    exact .mk (fun s => im s hΓ w hτ) (fun s c => ic s c hΓ w hτ)
      (fun s c j _ h => iq s c j h (w.liftN h) (liftTypableN h hτ))

public theorem Defeq.infer_wkN {Ξ : Ctx ζ ℓ n (n + k)} {T : Expr ζ ℓ (n + k)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ ++ Ξ] ⊢ ok →
    E[Γ ++ Ξ] ⊢ a.wkN k : T →
    ∃ A, E[Γ] ⊢ a : A := by
  intro hE hΓ hΞ he
  have hs : Strengthens (Embedding.wkN hΞ) a := by
    simpa using strengthensSubst hE a hΓ (.wkN hΞ) (τ := Subst.id) (fun i => ⟨_, CtxWF.var i hΓ⟩)
  rw [Expr.wkN_eq_subst] at he
  exact hs.infer he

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
  have ⟨u, ht⟩ := he.regular
  have hA : E[Γ] ⊢ A typ := ⟨u, (hs A).check hE hΓ ⟨_, .sortDF⟩ ht⟩
  have ⟨_, h₂⟩ := (hs e₂).infer he.right
  exact reflectDefeq hE hΓ w ((hs e₁).check hE hΓ hA he.left) h₂ he

end Metalean
