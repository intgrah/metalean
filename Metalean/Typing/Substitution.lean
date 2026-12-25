/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Substitution
public import Metalean.Typing.Defs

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

private theorem SubstRen.ofRenames (hσ : Subst.Renames Γ₁ Γ₂ σ) :
    SubstRen E Γ₁ Γ₂ σ := fun v =>
  have ⟨w, hw, ht⟩ := hσ v
  .renamed w hw ht

theorem Subst.renames_wkN {k : Nat} {Γ : Ctx ζ ℓ 0 n}
    (Δ : Ctx ζ ℓ n (n + k)) :
    Subst.Renames Γ (Γ ++ Δ) (Subst.wkN k) := fun v =>
  ⟨v.castAdd k, rfl, (Ctx.get_append Γ Δ v).trans (Expr.wkN_eq_subst _ k)⟩

private theorem ChoiceEq.subst_field {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {j : Fin (ι.ctors s c).nposFields}
    {C : Ctor ζ ι s c} {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {q₁ q₂ : FieldElim ζ ℓ (m + (ι.ctors s c).nfields) (ι.fields s c j)} :
    E[Γ₂ ++ (C.ordinaryFieldTele ls ps).substN σ _] ⊢
      [(F₁.subst (Subst.wkN _)).subst (σ.liftN _); (F₁.args.posField E s c j).subst
        (σ.liftN _)] q₁ ≡
      [(F₂.subst (Subst.wkN _)).subst (σ.liftN _); (F₂.args.posField E s c j).subst
        (σ.liftN _)] q₂ →
    E[Γ₂ ++ C.ordinaryFieldTele ls (ps.comp σ)] ⊢
      [(F₁.subst σ).subst (Subst.wkN _); (F₁.subst σ).args.posField E s c j] q₁ ≡
      [(F₂.subst σ).subst (Subst.wkN _); (F₂.subst σ).args.posField E s c j] q₂ := by
  intro h
  simpa using! h

section

variable {P : ∀ {n m : Nat}, Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 m → Subst ζ ℓ n m → Prop}
  (lift : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    {t : Expr ζ ℓ n}, P Γ₁ Γ₂ σ → P (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift)

include lift in
private theorem liftN {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) (hσ : P Γ₁ Γ₂ σ) :
    P (Γ₁ ++ Δ) (Γ₂ ++ Δ.substN σ k) (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc _ _ _ ih => exact lift ih

include lift in
private theorem liftInput {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Subst ζ ℓ ι.nparams n} (i : Fin ι.nnestables) (hσ : P Γ₁ Γ₂ σ) :
    P (Γ₁ ++ I.inputTele ls ps i) (Γ₂ ++ I.inputTele ls (ps.comp σ) i) (σ.liftN _) := by
  rw [← Inductive.inputTele_subst]
  exact liftN lift _ hσ

variable (P)

private theorem Defeq.substOf
    (image : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      P Γ₁ Γ₂ σ → SubstRen E Γ₁ Γ₂ σ)
    (lift : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
      {t : Expr ζ ℓ n}, P Γ₁ Γ₂ σ → P (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift)
    {e₁ e₂ t : Expr ζ ℓ n} (hσ : P Γ₁ Γ₂ σ) :
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ ≡ e₂.subst σ : t.subst σ := by
  intro h
  induction h using Defeq.rec
    (motive_2 := fun {n} Γ₁ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ _ =>
      ∀ {m} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, P Γ₁ Γ₂ σ →
      E[Γ₂] ⊢ [F₁.subst σ; fd₁.subst σ] q₁.subst σ ≡ [F₂.subst σ; fd₂.subst σ] q₂.subst σ)
        generalizing m Γ₂ with
    simp -failIfUnchanged -proj only [Eliminator.motiveType_subst,
      Eliminator.caseFnType_subst, PosField.subst, FieldElim.subst,
      BlockElim.subst, Expr.subst, Expr.inst_subst, Expr.wk_subst_lift, Subst.lift_last,
      ↓Quot.compatType_subst, Expr.wkClosed_subst, Inductive.paramType_subst,
      Ctor.fieldType_subst, Ctor.positiveFieldExpr_subst, IndArgs.ind_subst,
      Ctor.targetIndex_tuple_subst, IndArgs.ctor_subst, Projectible.projectionType_subst,
      Eliminator.iotaType_subst, Eliminator.iotaLhs_subst, Eliminator.iotaRhs_subst,
      Inductive.indexType_subst, Expr.subst_apps, Eliminator.apply_subst,
      Projectible.indices_subst, Projectible.rebuildTerm_subst] at *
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
  | indDF hη hl _ _ _ ihp iha ihi =>
    exact .indDF hη hl (fun p => ihp p hσ) (fun i => iha i (liftInput lift i hσ))
      (fun i => ihi i hσ)
  | ctorDF hη hl _ _ _ _ _ _ _ ihp iha ihf ihr iht ihtr ihres =>
    exact .ctorDF hη hl (fun p => ihp p hσ) (fun i => iha i (liftInput lift i hσ))
      (fun f => ihf f hσ) (fun f => ihr f hσ) (fun f => iht f hσ) (fun f => ihtr f hσ) (ihres hσ)
  | @projDF _ _ _ a₁ a₂ _ _ _ _ _ _ h hη hl _ _ _ _ ihp iha ihm iht =>
    exact .projDF (a₁ := a₁.subst σ) (a₂ := a₂.subst σ) h hη hl
      (fun p => ihp p hσ) (fun i => iha i (liftInput lift i hσ)) (ihm hσ) (iht hσ)
  | @projCtor _ _ _ a _ _ f _ _ _ h _ _ _ _ _ _ _ ihp iha ihf ihx iht ihl ihr =>
    cases f <;>
      exact .projCtor (a := a.subst σ) h (fun p => ihp p hσ)
        (fun i => iha i (liftInput lift i hσ)) (fun i => ihf i hσ)
        (fun j => ihx j hσ) (iht hσ) (ihl hσ) (ihr hσ)
  | recrDF hη hl _ _ hv _ _ hu hr _ _ _ _ _ _ ihp iha ihP ihh ihm ihc ihq ihi ihmaj ihres =>
    exact .recrDF hη hl (fun p => ihp p hσ) (fun i => iha i (liftInput lift i hσ)) hv
      (fun i => ihP i (lift (liftInput lift i hσ))) (fun i => ihh i (lift (liftInput lift i hσ)))
      hu hr (fun s => ihm s hσ) (fun s c => ihc s c hσ)
      (fun s c j => (ihq s c j (liftN lift _ hσ)).subst_field)
      (fun i => ihi i hσ) (ihmaj hσ) (ihres hσ)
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
        simp! only [Expr.wk_subst_lift, Expr.wkFrom_subst σ.lift.lift] at dewk
        rwa [hlift, ← Expr.subst_wkFrom σ.lift] at dewk)
      (ihe hσ)
  | @etaStruct _ _ _ a _ _ _ _ hs _ _ _ _ ihp iha ihmaj ihr =>
    exact .etaStruct (a := a.subst σ) hs (fun p => ihp p hσ)
      (fun i => iha i (liftInput lift i hσ)) (ihmaj hσ) (ihr hσ)
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel (ihp hσ) (ih₁ hσ) (ih₂ hσ)
  | iota hl _ _ _ _ _ _ _ _ _ _ _ _ ihp iha ihP ihh ihm ihc ihq ihf ihr iht ih₁ ih₂ =>
    exact .iota hl (fun p => ihp p hσ)
      (fun i => iha i (liftInput lift i hσ))
      (fun i => ihP i (lift (liftInput lift i hσ)))
      (fun i => ihh i (lift (liftInput lift i hσ)))
      (fun s => ihm s hσ) (fun s c => ihc s c hσ)
      (fun s c j => (ihq s c j (liftN lift _ hσ)).subst_field)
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
  | skip => exact .skip
  | pi _ ih hσ => exact .pi (by simpa using ih (lift hσ))
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ihe ihm ihc ihq hσ =>
    exact .nested (fun i => by simpa using! ihe i (liftInput lift _ hσ)) hr
      (fun s => by simpa using ihm s hσ) (fun s c => by simpa using ihc s c hσ)
      (fun s c j => by simpa using! (ihq s c j (liftN lift _ hσ)).subst_field)

private theorem ChoiceEq.substOf
    (image : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      P Γ₁ Γ₂ σ → SubstRen E Γ₁ Γ₂ σ)
    (lift : ∀ {n m : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
      {t : Expr ζ ℓ n}, P Γ₁ Γ₂ σ → P (Γ₁.snoc t) (Γ₂.snoc (t.subst σ)) σ.lift)
    {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d}
    (hσ : P Γ₁ Γ₂ σ) :
    E[Γ₁] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ →
    E[Γ₂] ⊢ [F₁.subst σ; fd₁.subst σ] q₁.subst σ ≡ [F₂.subst σ; fd₂.subst σ] q₂.subst σ := by
  intro h
  induction h using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True) generalizing m Γ₂ with
  | skip => exact .skip
  | pi _ ih => exact .pi (by simpa using ih (lift hσ))
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr hm hc _ ihe _ _ ihq =>
    exact .nested (fun i => by simpa using! ihe i (liftInput lift _ hσ)) hr
      (fun s => by simpa using (hm s).substOf P image lift hσ)
      (fun s c => by simpa using (hc s c).substOf P image lift hσ)
      (fun s c j => by simpa using! (ihq s c j (liftN lift _ hσ)).subst_field)
  | _ => trivial

end

namespace Defeq

theorem subst_renames {e₁ e₂ t : Expr ζ ℓ n} :
    Subst.Renames Γ₁ Γ₂ σ →
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ ≡ e₂.subst σ : t.subst σ :=
  substOf Subst.Renames SubstRen.ofRenames Subst.Renames.lift

theorem wkFrom {cut n : Nat} {e₁ e₂ t : Expr ζ ℓ n}
    (Γ₀ : Ctx ζ ℓ 0 cut) (Δ : Ctx ζ ℓ cut n) (t₁ : Expr ζ ℓ cut) :
    E[Γ₀ ++ Δ] ⊢ e₁ ≡ e₂ : t →
    E[Γ₀.insert t₁ Δ] ⊢ e₁.wkFrom cut ≡ e₂.wkFrom cut : t.wkFrom cut := by
  intro h
  simpa [Expr.wkFrom_eq_subst] using
    h.subst_renames (Subst.renames_wkFrom Γ₀ t₁ Δ)

theorem wk {e₁ e₂ t : Expr ζ ℓ m} (t₁ : Expr ζ ℓ m) :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ.snoc t₁] ⊢ e₁.wk ≡ e₂.wk : t.wk :=
  wkFrom Γ #t[] t₁

end Defeq

theorem ChoiceEq.subst_renames {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d} :
    Subst.Renames Γ₁ Γ₂ σ →
    E[Γ₁] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ →
    E[Γ₂] ⊢ [F₁.subst σ; fd₁.subst σ] q₁.subst σ ≡ [F₂.subst σ; fd₂.subst σ] q₂.subst σ :=
  ChoiceEq.substOf Subst.Renames SubstRen.ofRenames Subst.Renames.lift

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
      · simp only [Ctx.get_castSucc, Expr.wk_subst_lift]
        exact congrArg Expr.wk htype

private theorem SubstRen.id : SubstRen E Γ Γ Subst.id :=
  fun v => .renamed v rfl (Expr.subst_id _).symm

private theorem SubstRen.extend {t : Expr ζ ℓ n} {e : Expr ζ ℓ m}
    (hσ : SubstRen E Γ₁ Γ₂ σ) (he : E[Γ₂] ⊢ e : t.subst σ) :
    SubstRen E (Γ₁.snoc t) Γ₂ (σ.extend e) := fun v => by
  cases v using Fin.lastCases with
  | last =>
    exact .typed (by simpa [Expr.wk_subst_extend] using he)
  | cast v =>
    cases hσ v with
    | typed h => exact .typed (by simpa [Expr.wk_subst_extend] using h)
    | renamed w h ht => exact .renamed w (by simpa) (by simpa [Expr.wk_subst_extend] using ht)

private theorem SubstRen.snocConv {t₁ t₂ : Expr ζ ℓ m} {l : Level ℓ}
    (ht : E[Γ] ⊢ t₁ ≡ t₂ : .sort l) :
    SubstRen E (Γ.snoc t₁) (Γ.snoc t₂) Subst.id := fun v => by
  cases v using Fin.lastCases with
  | last =>
    refine .typed ?_
    rw [Γ.get_last, Expr.subst_id]
    refine .defeqDF (l := l) (t₁ := t₂.wk) ?_ ?_
    · exact ht.symm.wk t₂
    · rw [← Γ.get_last t₂]
      refine .var (l := l) ?_
      rw [Γ.get_last]
      exact (ht.right).wk t₂
  | cast v =>
    exact .renamed v.castSucc rfl <| by
      rw [Expr.subst_id, Γ.get_snoc t₂ v.castSucc (Nat.ne_of_lt v.isLt),
        Γ.get_snoc t₁ v.castSucc (Nat.ne_of_lt v.isLt)]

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
  have hσ := SubstRen.id.extend (t := t) (e := e) (Γ₂ := Γ) (E := E) (by simpa using he)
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

theorem snocConv {t₁ t₂ : Expr ζ ℓ m} {l : Level ℓ}
    {e₁' e₂' t' : Expr ζ ℓ (m + 1)} :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort l →
    E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t' →
    E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t' := by
  intro ht d
  simpa using d.substRen (SubstRen.snocConv ht)

end Defeq

theorem ChoiceEq.substitution {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ →
    E[Γ₂] ⊢ [F₁.subst σ; fd₁.subst σ] q₁.subst σ ≡ [F₂.subst σ; fd₂.subst σ] q₂.subst σ :=
  fun hσ => ChoiceEq.substOf (SubstRen E) id SubstRen.lift fun v => .typed (hσ v)

theorem ChoiceEq.snocConv {t₁ t₂ : Expr ζ ℓ m} {l : Level ℓ}
    {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ (m + 1) ι} {d : FieldSig ι.toIndArity}
    {fd₁ fd₂ : PosField ζ ℓ (m + 1) d} {q₁ q₂ : FieldElim ζ ℓ (m + 1) d} :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort l →
    E[Γ.snoc t₁] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ →
    E[Γ.snoc t₂] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ := by
  intro ht h
  simpa using h.substOf (SubstRen E) id SubstRen.lift (SubstRen.snocConv ht)

theorem IsType.subst_renames {t : Expr ζ ℓ n} :
    E[Γ₁] ⊢ t typ →
    Subst.Renames Γ₁ Γ₂ σ →
    E[Γ₂] ⊢ t.subst σ typ :=
  fun ⟨u, ht⟩ hσ => ⟨u, ht.subst_renames hσ⟩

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
    simp only [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
    rw [← Γ₂.get_last (t.subst σ₁)]
    exact .var <| by
      simpa [Expr.wk] using (ht.substitution hσ.left).wk (t.subst σ₁)
  | cast v => simpa using (hσ v).wk (t.subst σ₁)

theorem SubstEq.liftN {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : E[Γ₁] ⊢ Δ ctx[P]) :
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂ ++ Δ.substN σ₁ k] ⊢ σ₁.liftN k ≡ σ₂.liftN k ⊣ Γ₁ ++ Δ := by
  intro hσ
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Δ t ih =>
    have .snoc hΔ ⟨u, _, ht⟩ := hΔ
    exact (ih hΔ).lift ⟨u, ht⟩

theorem TeleWF.substitution {k : Nat} {P : Level ℓ → Prop} {Δ : Ctx ζ ℓ n (n + k)} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    E[Γ₁] ⊢ Δ ctx[P] →
    E[Γ₂] ⊢ (Δ.substN σ k) ctx[P] := by
  intro hσ hΔ
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Δ t ih =>
    have .snoc hΔ ⟨u, hu, ht⟩ := hΔ
    exact .snoc (ih hΔ) ⟨u, hu, ht.substitution (SubstEq.liftN hΔ hσ)⟩

/--
The substitutions agree by identity, by a common well-formed substitution, or by
successive extensions with definitionally equal terms.
-/
inductive SubstCongr (E : Env ζ) (Γ₂ : Ctx ζ ℓ 0 m) :
    {n : Nat} → Ctx ζ ℓ 0 n → Subst ζ ℓ n m → Subst ζ ℓ n m → Prop where
  | id : SubstCongr E Γ₂ Γ₂ Subst.id Subst.id
  | same {n : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ n m} :
    E[Γ₂] ⊢ σ ⊣ Γ₁ →
    SubstCongr E Γ₂ Γ₁ σ σ
  | extend {n : Nat} {Γ₁ : Ctx ζ ℓ 0 n} {σ₁ σ₂ : Subst ζ ℓ n m}
    {t : Expr ζ ℓ n} {a₁ a₂ : Expr ζ ℓ m} :
    SubstCongr E Γ₂ Γ₁ σ₁ σ₂ →
    E[Γ₁] ⊢ t typ →
    E[Γ₂] ⊢ a₁ ≡ a₂ : t.subst σ₁ →
    SubstCongr E Γ₂ (Γ₁.snoc t) (σ₁.extend a₁) (σ₂.extend a₂)

theorem SubstCongr.left :
    SubstCongr E Γ₂ Γ₁ σ₁ σ₂ →
    SubstCongr E Γ₂ Γ₁ σ₁ σ₁ := by
  intro h
  induction h with
  | id => exact .id
  | same h => exact .same h
  | extend _ ht ha ih => exact .extend ih ht ha.left

theorem SubstCongr.ofEq :
    E[Γ₁] ⊢ ok →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    SubstCongr E Γ₂ Γ₁ σ₁ σ₂ := by
  intro hΓ hσ
  induction hΓ with
  | nil =>
    obtain rfl : σ₁ = σ₂ := funext nofun
    exact .same hσ.left
  | @snoc n Γ t _ ht ih =>
    have ha : E[Γ₂] ⊢ σ₁ (Fin.last n) ≡ σ₂ (Fin.last n) : t.subst (Subst.wk.comp σ₁) := by
      simpa [Expr.wk_subst] using hσ (Fin.last n)
    simpa using (ih hσ.wk_comp).extend ht ha

private theorem SubstCongr.sound {e₁ e₂ t : Expr ζ ℓ n} :
    SubstCongr E Γ₂ Γ₁ σ₁ σ₂ →
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    SubstRen E Γ₁ Γ₂ σ₁ ∧ SubstRen E Γ₁ Γ₂ σ₂ ∧
      E[Γ₂] ⊢ e₁.subst σ₁ ≡ e₂.subst σ₂ : t.subst σ₁ := by
  intro hσ he
  induction hσ with
  | id => exact ⟨.id, .id, by simpa using he⟩
  | same h => exact ⟨fun v => .typed (h v), fun v => .typed (h v), he.substitution h⟩
  | extend _ hA ha ih =>
    have ⟨_, hA⟩ := hA
    have ⟨_, ht⟩ := he.regular
    have ⟨h₁, h₂, hdom⟩ := ih hA
    have ha₂ := Defeq.defeqDF hdom ha.right
    refine ⟨h₁.extend ha.left, h₂.extend ha₂, ?_⟩
    have ht₁ := ht.substRen h₁.lift
    have ht₂ := ht.substRen h₂.lift
    have hf := (ih (.lamDF hA .sortDF .sortDF ht ht)).2.2
    have hg := (ih (.lamDF hA ht ht he he)).2.2
    rw [Expr.subst, Expr.subst, Expr.subst] at hf hg
    have hty := (ht₁.beta_inst ha.left).symm.trans
      ((Defeq.appDF hdom.left .sortDF hf ha .sortDF).trans (ht₂.beta_inst ha₂))
    have hcod := (ht₁.beta_inst ha.left).symm.trans
      ((Defeq.appDF hdom.left .sortDF (.lamDF hdom.left .sortDF .sortDF ht₁ ht₁)
        ha .sortDF).trans (ht₁.beta_inst ha.right))
    have hβ₁ := (he.left.substRen h₁.lift).beta_inst ha.left
    have hβ₂ := (he.right.substRen h₂.lift).beta_inst ha₂
    simpa using hβ₁.symm.trans
      ((Defeq.appDF hdom.left ht₁ hg ha hcod).trans (.defeqDF hty.symm hβ₂))

theorem Defeq.substitution_congr {e₁ e₂ t : Expr ζ ℓ n} :
    SubstCongr E Γ₂ Γ₁ σ₁ σ₂ →
    E[Γ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ₂] ⊢ e₁.subst σ₁ ≡ e₂.subst σ₂ : t.subst σ₁ :=
  fun hσ he => (hσ.sound he).2.2

end Metalean
