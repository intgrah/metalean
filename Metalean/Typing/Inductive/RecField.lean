/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Ordinary

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps₁ ps₂ : Subst ζ ℓ ι.nparams n}
  {as₁ as₂ : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}

theorem Defeq.input_apply (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    {i : Fin ι.nnestables} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n} :
    (∀ p, E[Γ] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢ as₁ i ≡ as₂ i : .sort ((E.get η).block.inputLevels i){ls} →
    (∀ j, E[Γ] ⊢ xs₁ j ≡ xs₂ j : (E.get η).block.inputType ls ps₁ i xs₁ j) →
    E[Γ] ⊢ (as₁ i).subst (Fin.append Subst.id xs₁) ≡
      (as₂ i).subst (Fin.append Subst.id xs₂) : .sort ((E.get η).block.inputLevels i){ls} := by
  intro hp ha hx
  have hΔ := (hE.entryWF η).block.inputTele i hp
  have hσ := SubstEq.extendFamily (Δ := (E.get η).block.inputTele ls ps₁ i)
    hΓ (by simpa using hx)
  have he (v : Var (n + ι.arity i)) (hv : v.val < n) :
      Fin.append Subst.id xs₁ v = Fin.append Subst.id xs₂ v :=
    (Fin.append_left Subst.id xs₁ (v.castLT hv)).trans
      (Fin.append_left Subst.id xs₂ (v.castLT hv)).symm
  exact (hΔ.substitution_congr_append he hσ ha).2

theorem Inductive.params_lift {k : Nat} {ps : Subst ζ ι.nlevels ι.nparams m}
    {σ : Subst ζ ℓ m n} (h : Subst.comp ps{ls} σ = ps₁) :
    Subst.comp (ps.comp (Subst.wkN k)){ls} (σ.liftN k) = ps₁.comp (Subst.wkN k) := by
  subst ps₁
  funext p
  change ((ps p).subst (Subst.wkN k)){ls}.subst (σ.liftN k) =
    (((ps p){ls}).subst σ).subst (Subst.wkN k)
  simp

open Inductive

theorem RecFieldWF.instantiatedType_congr {Δ : Ctx ζ ι.nlevels 0 m}
    {ps : Subst ζ ι.nlevels ι.nparams m} {d : FieldSig ι.toIndArity}
    {fd : RecField ζ ι.nlevels m d} {σ₁ σ₂ : Subst ζ ℓ m n} {a₁ a₂ : IndArgs ζ ℓ n ι}
    (h : RecFieldWF E I Δ ps fd) (hE : EnvWF E) (hhead : (E.get a₁.head).block = I)
    (hΔ : E[Δ] ⊢ ok) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (hp₁ : Subst.comp ps{a₁.levels} σ₁ = a₁.params) (hp₂ : Subst.comp ps{a₁.levels} σ₂ = a₂.params)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Δ{a₁.levels} →
    E[Γ] ⊢ fd.instantiatedType a₁ σ₁ ≡ fd.instantiatedType a₂ σ₂ : .sort (fd.level E I Level.param){a₁.levels} := by
  intro hp ha hσ
  cases a₁
  cases a₂
  rename_i η ls ps₁ as₁ η₂ ls₂ ps₂ as₂
  change η = η₂ at hη
  change ls = ls₂ at hl
  change (E.get η).block = I at hhead
  subst η₂ ls₂
  subst I
  change Subst.comp ps{ls} σ₁ = ps₁ at hp₁
  change Subst.comp ps{ls} σ₂ = ps₂ at hp₂
  induction h generalizing n with
  | const ht => exact (ht.instLevel ls).substitution_congr (hΔ.instLevel ls) hσ
  | @pi m Δ ps t u d b ht _ ih =>
    have ht' := ht.instLevel ls
    have ht₁ := ht'.substitution_congr (hΔ.instLevel ls) hσ
    have hb := ih (.snoc hΔ ⟨_, ht⟩) (hΓ.snoc_id ⟨_, ht₁.left⟩) _ _ (hσ.lift ⟨_, ht'⟩) _ _
      (Defeq.params_wkN
        (Θ := .snoc .nil (t{ls}.subst σ₁)) hp)
      (Defeq.inputs_wkN
        (Θ := .snoc .nil (t{ls}.subst σ₁)) ha)
      (params_lift hp₁) (params_lift hp₂)
    rw [RecField.level, Level.inst_imax]
    exact .forallEDF ht₁ hb (ht₁.snocConv hb)
  | @leaf _ _ t _ is hi =>
    rw [RecField.level, Level.inst_id]
    refine Defeq.indDF
      rfl rfl hp ha fun i => ?_
    subst ps₁
    simpa using! ((hi i).instLevel ls).substitution_congr (hΔ.instLevel ls) hσ
  | @input _ _ i _ xs hx =>
    rw [RecField.level, Level.inst_id]
    refine Defeq.input_apply
      hE hΓ (fun p => (hp p).left) (ha i) fun j => ?_
    simpa [hp₁] using! ((hx j).instLevel ls).substitution_congr (hΔ.instLevel ls) hσ
  | @nested m Δ ps κ fields t θ ds args us qs is hq _ hl hi ih =>
    have hq' p := ((hq p).instLevel ls).substitution_congr (hΔ.instLevel ls) hσ
    let a (qs : Subst ζ ℓ κ.nparams n) (as : (i : Fin κ.nnestables) → Expr ζ ℓ (n + κ.arity i)) :
        IndArgs ζ ℓ n ⟨κ, fields⟩ := ⟨θ, us{ls}, qs, as⟩
    let args' (ps : Subst ζ ℓ ι.nparams n)
        (as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)) (σ : Subst ζ ℓ m n)
        (i : Fin κ.nnestables) :=
      (args i).instantiatedType ((⟨η, ls, ps, as⟩ : IndArgs ζ ℓ n ι).subst
        (Subst.wkN (κ.arity i))) (σ.liftN (κ.arity i))
    rw [RecField.level, Level.inst_inst]
    refine Defeq.indDF (a₁ := a (Subst.comp qs{ls} σ₁) (args' ps₁ as₁ σ₁))
      (a₂ := a (Subst.comp qs{ls} σ₂) (args' ps₂ as₂ σ₂))
      rfl rfl ?_ ?_ ?_
    · intro p
      simpa using! hq' p
    · intro i
      have hΘ := (hE.entryWF θ).block.inputTele i hq
      have hΘ' := hΘ.instLevel (Q := fun _ => True) ls fun _ => trivial
      have hargs := ih i (hΘ.appendCtxWF hΔ) (hΓ.append_id (hΘ'.substitution hσ.left))
        _ _ (by rw [Ctx.instL_append]; exact hσ.liftN hΘ') _ _
        (Defeq.params_wkN hp)
        (Defeq.inputs_wkN ha)
        (params_lift hp₁) (params_lift hp₂)
      rw [hl i] at hargs
      rw [Inductive.inputTele_instL, Inductive.inputTele_subst] at hargs
      simpa using! hargs
    · intro j
      simpa using! ((hi j).instLevel ls).substitution_congr (hΔ.instLevel ls) hσ

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ctor : Ctor ζ ι s c}
  {a a₁ a₂ : IndArgs ζ ℓ n ι}
  {fds fds₁ fds₂ : Subst ζ ℓ (ι.ctors s c).nfields n}

theorem InductiveWF.projection_recursive_level (h : InductiveWF E I) (hs : I.Projection E s c)
    (j : Fin (ι.ctors s c).nrecFields) :
    ((I.ctors s c).recursive j).level E I Level.param ≤ I.level := by
  cases (h.ctors s c).levelOK j with
  | inl hj =>
    rcases hs.largeElim with hl | hl
    · exact hl.recursive s c j
    · have := hl (fun _ => 0)
      simp [hj] at this
  | inr hj => exact hj

theorem CtorWF.ordinaryCtx (h : CtorWF E I ctor) (hB : InductiveWF E I) :
    E[I.params ++ ctor.ordinaryTele] ⊢ ok :=
  (h.ordinaryTeleAux _ le_rfl).appendCtxWF hB.params.ctxWF

theorem CtorWF.recursiveFieldExpr_congr (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (h : CtorWF E (E.get a₁.head).block ctor) (f : Fin (ι.ctors s c).nrecFields)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    (∀ g, E[Γ] ⊢ fds₁ g ≡ fds₂ g : ctor.ordinaryFieldExpr a₁.levels a₁.params fds₁ g) →
    E[Γ] ⊢ ctor.recursiveFieldExpr a₁ fds₁ f ≡ ctor.recursiveFieldExpr a₂ fds₂ f :
      .sort ((ctor.recursive f).level E (E.get a₁.head).block Level.param){a₁.levels} := by
  intro hp ha hf
  have hσ := Ctor.forall_ordinarySubst le_rfl hp hf
  have ht := (h.recursive f).instantiatedType_congr hE rfl
    (h.ordinaryCtx (hE.entryWF _).block) hΓ
    (by simp) (by simp) hη hl hp ha hσ
  simpa [Ctor.recursiveFieldExpr, ← hl] using ht

theorem CtorWF.recursiveFieldExpr (h : CtorWF E (E.get a.head).block ctor)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (f : Fin (ι.ctors s c).nrecFields) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fds g : ctor.ordinaryFieldExpr a.levels a.params fds g) →
    E[Γ] ⊢ ctor.recursiveFieldExpr a fds f typ :=
  fun hp ha hf => ⟨_, h.recursiveFieldExpr_congr hE (.id hΓ) f rfl rfl hp ha hf⟩

theorem CtorWF.fieldTele (h : CtorWF E (E.get a.head).block ctor)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels})
    (stop : Fin ((ι.ctors s c).nrecFields + 1) := ⟨(ι.ctors s c).nrecFields, Nat.lt_succ_self _⟩) :
    TeleWF E (fun _ => True) Γ (ctor.fieldTele a stop) := by
  have htele := h.ordinaryFieldTele hp
  refine htele.append ?_
  apply TeleWF.ofTypes
  intro f
  exact ⟨_, trivial, h.recursiveFieldExpr_congr hE (.id (htele.appendCtxWF hΓ)) _ rfl rfl
    (Defeq.params_wkN hp) (Defeq.inputs_wkN ha) fun g => h.boundOrdinary g hp⟩

@[typing_rule]
theorem Defeq.ctor_congr {recFds₁ recFds₂ : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ) (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fds₁ f) →
    (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      ((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fds₁ f) →
    E[Γ] ⊢ a₁.ctor s c fds₁ recFds₁ ≡ a₂.ctor s c fds₂ recFds₂ :
      a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁) := by
  intro hp ha hf hr
  have hB := (hE.entryWF a₁.head).block
  have hC := hB.ctors s c
  refine Defeq.ctorDF (fieldLevels := fun f => (((E.get a₁.head).block.ctors s c).ordinary f).level{a₁.levels})
    (recFieldLevels := fun f =>
      (((E.get a₁.head).block.ctors s c).recursive f |>.level E (E.get a₁.head).block Level.param){a₁.levels})
    hη hl hp ha hf hr ?_ ?_ (.indDF hη hl hp ha ?_)
  · intro f
    simpa [← hη, ← hl] using hC.ordinaryFieldExpr_congr hB.params f hp (fun g _ => hf g)
  · intro f
    simpa [← hη] using hC.recursiveFieldExpr_congr hE hΓ f hη hl hp ha hf
  · intro i
    simpa [← hη, ← hl] using hC.targetIndex_congr hB.params i hp hf

end Metalean
