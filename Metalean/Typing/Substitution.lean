/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Syntax.Substitution
public import Metalean.Syntax.Weakening
import Metalean.Syntax.Structure.Projection

@[expose] public section

namespace Metalean

variable {ζ : Sigs} (E : Env ζ) {ℓ n m : Nat}
  (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m)

private inductive SubstImage (v : Var n) : Prop where
  | typed (h : E[Γ₂] ⊢ σ v : (Γ₁.get v).subst σ)
  | renamed (w : Var m) (hσ : σ v = .var w)
      (htype : Γ₂.get w = (Γ₁.get v).subst σ)

private def SubstRen : Prop :=
  ∀ v : Var n, SubstImage E Γ₁ Γ₂ σ v

variable {E Γ₁ Γ₂ σ} {σ₁ σ₂ : Subst ζ ℓ n m} {σ' σ₁' σ₂' : Subst ζ ℓ (n + 1) m} {Γ : Ctx ζ ℓ 0 m}

namespace Defeq

private theorem substOf
    (P : ∀ {n m : Nat}, Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 m → Subst ζ ℓ n m → Prop)
    (image : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      P Γ₁ Γ₂ σ → SubstRen E Γ₁ Γ₂ σ)
    (lift : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
      {t : Expr ζ ℓ n}, P Γ₁ Γ₂ σ → P (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift)
    {n : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {e₁ e₂ t : Expr ζ ℓ n}
    {σ : Subst ζ ℓ n m} (hσ : P Γ₁ Γ₂ σ) :
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ ≡ e₂.subst σ : t.subst σ := by
  intro h
  induction h generalizing m Γ₂ with
    simp! -failIfUnchanged [Expr.inst_subst, Fin.fun_vecCons, Fin.fun_vecEmpty,
      Fin.const_fin_one] at *
  | var _ ih =>
    cases image hσ _ with
    | typed d => exact d
    | renamed w hw htype =>
      simpa [hw, ← htype] using .var
        (by simpa [htype] using ih hσ)
  | symm _ ih => exact .symm (ih hσ)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hσ) (ih₂ hσ)
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF (ih hσ)
  | indDF _ _ ihp ihi => exact .indDF (fun p => ihp p hσ) (fun i => ihi i hσ)
  | ctorDF _ _ _ _ _ _ ihp ihf ihr iht ihtr ihres =>
    exact .ctorDF (fun p => ihp p hσ) (fun f => ihf f hσ) (fun f => ihr f hσ)
      (fun f => iht f hσ) (fun f => ihtr f hσ) (ihres hσ)
  | recrDF ha _ _ _ _ _ _ ihp ihm ihc ihi ihmaj ihres =>
    exact .recrDF ha (fun p => ihp p hσ) (fun s => ihm s hσ)
      (fun s c => ihc s c hσ) (fun i => ihi i hσ) (ihmaj hσ) (ihres hσ)
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    exact .appDF (iht hσ) (iht' (lift hσ)) (ihf hσ) (iha hσ) (ihres hσ)
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    exact .lamDF (iht hσ) (iht₁' (lift hσ)) (iht₂' (lift hσ))
      (ihe₁ (lift hσ)) (ihe₂ (lift hσ))
  | forallEDF _ _ _ iht iht₁' iht₂' =>
    exact .forallEDF (iht hσ) (iht₁' (lift hσ)) (iht₂' (lift hσ))
  | defeqDF _ _ iht ihe => exact .defeqDF (iht hσ) (ihe hσ)
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    exact .beta (iht hσ) (iht' (lift hσ)) (ihe' (lift hσ)) (ihe hσ) (ihres hσ) (ihinst hσ)
  | zeta _ _ _ _ iht ihv ihr ihinst => exact .zeta (iht hσ) (ihv hσ) (ihr hσ) (ihinst hσ)
  | @eta n Γ₁ l₁ l₂ e t t' _ _ _ _ _ iht iht' ihtwk ihewk ihe =>
    have hlift : ((fun w => σ.lift.lift (Ren.wkFrom n w)) :
        Subst ζ ℓ (n + 1) (m + 2)) = fun v => (σ.lift v).wkFrom m := by
      funext w
      cases w using Fin.lastCases with
      | last => simp
      | cast w =>
        simp
        rfl
    exact .eta
      (iht hσ) (iht' (lift hσ))
      (by simpa using ihtwk (lift hσ))
      (by
        have dewk := ihewk (lift hσ)
        simp! [Expr.wkFrom_subst σ.lift.lift] at dewk
        rwa [hlift, ← Expr.subst_wkFrom σ.lift] at dewk)
      (ihe hσ)
  | etaStruct hs _ _ _ ihp ihmaj ihr =>
    exact .etaStruct hs (fun p => ihp p hσ) (ihmaj hσ) (ihr hσ)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp hσ) (ih₁ hσ) (ih₂ hσ)
  | iota hl _ _ _ _ _ _ _ _ ihp ihm ihc ihf ihr iht ih₁ ih₂ =>
    exact .iota hl (fun p => ihp p hσ) (fun s => ihm s hσ) (fun s c => ihc s c hσ)
      (fun f => ihf f hσ) (fun f => ihr f hσ) (iht hσ) (ih₁ hσ) (ih₂ hσ)
  | quotDF _ _ ihα ihr => exact .quotDF (ihα hσ) (ihr hσ)
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF (ihα hσ) (ihr hσ) (iha hσ)
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact .quotLiftDF (ihα hσ) (ihr hσ) (ihβ hσ) (ihf hσ) (ihh hσ) (iha hσ)
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres =>
    exact .quotIndDF (ihα hσ) (ihr hσ) (ihβ hσ) (ihf hσ) (iha hσ) (ihres hσ)
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
    exact .quotIota (ihα hσ) (ihr hσ) (ihβ hσ) (ihf hσ) (ihh hσ) (iha hσ) (ih₁ hσ) (ih₂ hσ)
  | delta _ _ iht ihv => exact .delta (iht hσ) (ihv hσ)

theorem wkFrom {cut n : Nat} {e₁ e₂ t : Expr ζ ℓ n}
    (Γ₀ : Ctx ζ ℓ 0 cut) (Δ : Ctx ζ ℓ cut n) (t₁ : Expr ζ ℓ cut) :
    E[Γ₀ ++ Δ] ⊢ e₁ ≡ e₂ : t →
    E[Γ₀.insert t₁ Δ] ⊢ e₁.wkFrom cut ≡ e₂.wkFrom cut : t.wkFrom cut := by
  simpa [Expr.wkFrom_eq_subst] using
    substOf Subst.Renames
      (fun hσ v => have ⟨w, hw, htype⟩ := hσ v; .renamed w hw htype)
      Subst.Renames.lift (Subst.renames_wkFrom Γ₀ t₁ Δ)

theorem wk {e₁ e₂ t : Expr ζ ℓ m} (t₁ : Expr ζ ℓ m) :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ.snoc t₁] ⊢ e₁.wk ≡ e₂.wk : t.wk :=
  wkFrom Γ #t[] t₁

end Defeq

private theorem SubstRen.lift {t : Expr ζ ℓ n} (h : SubstRen E Γ₁ Γ₂ σ) :
    SubstRen E (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift := fun v => by
  cases v using Fin.lastCases with
  | last =>
    exact .renamed (Fin.last m) (Subst.lift_last σ)
      (by simp)
  | cast v =>
    cases h v with
    | typed d =>
      refine .typed ?_
      simpa using d.wk (t.subst σ)
    | renamed w hw htype =>
      refine .renamed w.castSucc ?_ ?_
      · simp [hw, Expr.wk]
      · simp
        exact congrArg Expr.wk htype

private theorem SubstRen.inst
    {t e : Expr ζ ℓ m} (he : E[Γ] ⊢ e : t) :
    SubstRen E (Γ.snoc t) Γ (Subst.id.extend e) := fun v => by
  cases v using Fin.lastCases with
  | last =>
    exact .typed (by simpa [Expr.wk_subst_extend] using he)
  | cast v =>
    refine .renamed v (Subst.extend_castSucc _ _ _) ?_
    simp
    change _ = (Γ.get v).wk.inst e
    simp

namespace Defeq

private theorem substRen {e₁ e₂ t : Expr ζ ℓ n} :
    SubstRen E Γ₁ Γ₂ σ →
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ ≡ e₂.subst σ : t.subst σ :=
  substOf (SubstRen E) id SubstRen.lift

theorem substitution {e₁ e₂ t : Expr ζ ℓ n} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ ≡ e₂.subst σ : t.subst σ :=
  fun hσ h => h.substRen fun v => .typed (hσ v)

theorem beta_inst {e t : Expr ζ ℓ m} {e' t' : Expr ζ ℓ (m + 1)} :
    E[Γ.snoc t] ⊢ e' : t' →
    E[Γ] ⊢ e : t →
    E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e := by
  intro he' he
  have ⟨_, ht⟩ := he.regular
  have ⟨_, ht'⟩ := he'.regular
  have hσ := SubstRen.inst he
  exact .beta ht ht' he' he (ht'.substRen hσ) (he'.substRen hσ)

theorem beta_subst {t : Expr ζ ℓ n} {e' t' : Expr ζ ℓ (n + 1)} {e : Expr ζ ℓ m} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁.snoc t] ⊢ e' : t' →
    E[Γ₂] ⊢ e : t.subst σ →
    E[Γ₂] ⊢ .app ((Expr.lam t e').subst σ) e ≡ e'.subst (σ.extend e) :
      t'.subst (σ.extend e) := by
  intro hσ he' he
  have h := he'.substRen (SubstRen.lift (σ := σ) (Γ₂ := Γ₂) fun v => .typed (hσ v))
  rw [← Expr.inst_subst_lift, ← Expr.inst_subst_lift]
  exact h.beta_inst he

theorem inst_congr {e₁ e₂ t : Expr ζ ℓ m} {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ.snoc t] ⊢ e₁' ≡ e₂' : t' →
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁'.inst e₁ ≡ e₂'.inst e₂ : t'.inst e₁ := by
  intro he' he
  have ⟨_, ht⟩ := he.regular
  have ⟨_, ht'⟩ := he'.regular
  have hte' := (ht'.beta_inst he.left).symm.trans
    ((Defeq.appDF ht .sortDF (.lamDF ht .sortDF .sortDF ht' ht') he .sortDF).trans
      (ht'.beta_inst he.right))
  exact (he'.left.beta_inst he.left).symm.trans
    ((Defeq.appDF ht ht' (.lamDF ht ht' ht' he' he') he hte').trans
      (.defeqDF hte'.symm (he'.right.beta_inst he.right)))

theorem snocConv {t₁ t₂ : Expr ζ ℓ m} {l : Level ℓ}
    {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort l →
    E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t' →
    E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t' := by
  intro ht d
  have hσ : SubstRen E (Γ.snoc t₁) (Γ.snoc t₂) Subst.id := fun v => by
    cases v using Fin.lastCases with
    | last =>
      refine .typed ?_
      rw [Ctx.get_last, Expr.subst_id]
      refine .defeqDF (l := l) (t₁ := t₂.wk) ?_ ?_
      · exact ht.symm.wk t₂
      · rw [← Ctx.get_last Γ t₂]
        refine .var (l := l) ?_
        rw [Ctx.get_last]
        exact (ht.right).wk t₂
    | cast v =>
      exact .renamed v.castSucc rfl <| by
        rw [Expr.subst_id, Γ.get_snoc t₂ v.castSucc (Nat.ne_of_lt v.isLt),
          Γ.get_snoc t₁ v.castSucc (Nat.ne_of_lt v.isLt)]
  simpa using d.substRen hσ

end Defeq

theorem IsType.substitution {t : Expr ζ ℓ n} :
    E[Γ₁] ⊢ t typ →
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₂] ⊢ t.subst σ typ :=
  fun ⟨u, ht⟩ hσ => ⟨u, ht.substitution hσ⟩

theorem SubstEq.nil {σ₁ σ₂ : Subst ζ ℓ 0 m} :
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ #t[] := nofun

theorem SubstEq.extend {t : Expr ζ ℓ n} {e₁ e₂ : Expr ζ ℓ m} :
    E[Γ₂] ⊢ e₁ ≡ e₂ : t.subst σ₁ →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₁.extend e₁ ≡ σ₂.extend e₂ ⊣ Γ₁.snoc t := by
  intro he hσ v
  cases v using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend]
  | cast v => simpa [Expr.wk_subst_extend] using hσ v

theorem SubstEq.wk_comp {t : Expr ζ ℓ n} :
    E[Γ₂] ⊢ σ₁' ≡ σ₂' ⊣ Γ₁.snoc t →
    E[Γ₂] ⊢ Subst.wk.comp σ₁' ≡ Subst.wk.comp σ₂' ⊣ Γ₁ :=
  fun hσ v => by simpa [Expr.wk_subst] using hσ v.castSucc

theorem SubstEq.lift {t : Expr ζ ℓ n} :
    E[Γ₁] ⊢ t typ →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂.snoc (t.subst σ₁)] ⊢ σ₁.lift ≡ σ₂.lift ⊣ Γ₁.snoc t := by
  intro ⟨u, ht⟩ hσ v
  cases v using Fin.lastCases with
  | last =>
    simp
    rw [← Γ₂.get_last (t.subst σ₁)]
    exact .var <| by
      simpa [Expr.wk] using (ht.substitution hσ.left).wk (t.subst σ₁)
  | cast v => simpa using (hσ v).wk (t.subst σ₁)

theorem SubstEq.liftN {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : TeleWF E P Γ₁ Δ) :
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂ ++ Ctx.substN σ₁ k Δ] ⊢ σ₁.liftN k ≡ σ₂.liftN k ⊣ Γ₁ ++ Δ := by
  intro hσ
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Δ t ih =>
    have .snoc hΔ ⟨u, _, ht⟩ := hΔ
    exact (ih hΔ).lift ⟨u, ht⟩

theorem TeleWF.substitution {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    TeleWF E P Γ₁ Δ →
    TeleWF E P Γ₂ (Δ.substN σ k) := by
  intro hσ hΔ
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Δ t ih =>
    have .snoc hΔ ⟨u, hu, ht⟩ := hΔ
    exact .snoc (ih hΔ) ⟨u, hu, ht.substitution (SubstEq.liftN hΔ hσ)⟩

end Metalean
