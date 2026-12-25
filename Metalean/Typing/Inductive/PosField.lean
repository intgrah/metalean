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

theorem Defeq.input_apply (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    {i : Fin ι.nnestables} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n} :
    (∀ p, E[Γ] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p) →
    E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢ as₁ i ≡ as₂ i :
      .sort ((E.get η).block.inputLevels i){ls} →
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
  exact ha.substitution_congr (SubstCongr.ofAppend he hΔ hσ).2

theorem Inductive.params_lift {k : Nat} {ps : Subst ζ ι.nlevels ι.nparams m}
    {σ : Subst ζ ℓ m n} (h : Subst.comp ps{ls} σ = ps₁) :
    Subst.comp (ps.comp (Subst.wkN k)){ls} (σ.liftN k) = ps₁.comp (Subst.wkN k) := by
  subst ps₁
  funext p
  change ((ps p).subst (Subst.wkN k)){ls}.subst (σ.liftN k) =
    (((ps p){ls}).subst σ).subst (Subst.wkN k)
  simp

open Inductive

theorem PosFieldWF.instantiatedType_congr {Δ : Ctx ζ ι.nlevels 0 m}
    {ps : Subst ζ ι.nlevels ι.nparams m} {d : FieldSig ι.toIndArity}
    {fd : PosField ζ ι.nlevels m d} {σ₁ σ₂ : Subst ζ ℓ m n} {a₁ a₂ : IndArgs ζ ℓ n ι}
    (h : E[Δ] ⊢[I; ps] fd pos) (hE : E ⊢ ok) (hhead : (E.get a₁.head).block = I)
    (hΔ : E[Δ] ⊢ ok) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (hp₁ : Subst.comp ps{a₁.levels} σ₁ = a₁.params) (hp₂ : Subst.comp ps{a₁.levels} σ₂ = a₂.params)
    (hargs : E[Γ] ⊢ a₁ ≡ a₂ args) :
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Δ{a₁.levels} →
    E[Γ] ⊢ fd.instantiatedType a₁ σ₁ ≡ fd.instantiatedType a₂ σ₂ :
      .sort (fd.level E I Level.param){a₁.levels} := by
  intro hσ
  simp only [PosField.instantiatedType, ← hargs.levels]
  induction h generalizing n with
  | const ht =>
    exact (ht.instLevel a₁.levels).substitution_congr
      (.ofEq (hΔ.instLevel a₁.levels) hσ)
  | @pi m Δ ps t u d b ht _ ih =>
    have ht' := ht.instLevel a₁.levels
    have ht₁ := ht'.substitution_congr (.ofEq (hΔ.instLevel a₁.levels) hσ)
    have hb := ih (a₁ := a₁.subst Subst.wk) hhead (.snoc hΔ ⟨_, ht⟩) (hΓ.snoc_id ⟨_, ht₁.left⟩)
      (params_lift hp₁) (params_lift hp₂) (hargs.wkN (.snoc .nil (t{a₁.levels}.subst σ₁)))
      (hσ.lift ⟨_, ht'⟩)
    rw [PosField.level, Level.inst_imax]
    exact .forallEDF ht₁ hb (ht₁.snocConv hb)
  | @leaf _ _ t _ is hi =>
    subst I
    rw [PosField.level, Level.inst_id]
    refine Defeq.indDF hargs.head hargs.levels hargs.params hargs.inputs fun i => ?_
    simpa [← hp₁] using! ((hi i).instLevel a₁.levels).substitution_congr
      (.ofEq (hΔ.instLevel a₁.levels) hσ)
  | @input _ _ i _ xs hx =>
    subst I
    rw [PosField.level, Level.inst_id]
    refine Defeq.input_apply
      hE hΓ (fun p => (hargs.params p).left) (hargs.inputs i) fun j => ?_
    simpa [hp₁] using! ((hx j).instLevel a₁.levels).substitution_congr
      (.ofEq (hΔ.instLevel a₁.levels) hσ)
  | @nested m Δ ps κ fields t θ ds args us qs is hq _ hl hi ih =>
    let b (a : IndArgs ζ ℓ n ι) (σ : Subst ζ ℓ m n) : IndArgs ζ ℓ n ⟨κ, fields⟩ :=
      ⟨θ, us{a₁.levels}, Subst.comp qs{a₁.levels} σ,
        fun i => ((args i){a₁.levels}.subst (σ.liftN _)).type (a.subst (Subst.wkN _))⟩
    rw [PosField.level, Level.inst_inst]
    refine Defeq.indDF (a₁ := b a₁ σ₁) (a₂ := b a₂ σ₂) rfl rfl ?_ ?_ ?_
    · intro p
      simpa [b] using! ((hq p).instLevel a₁.levels).substitution_congr
        (.ofEq (hΔ.instLevel a₁.levels) hσ)
    · intro i
      have hΘ := (hE.entryWF θ).block.inputTele i hq
      have hΘ' := hΘ.instLevel (Q := fun _ => True) a₁.levels fun _ => trivial
      have hb := ih i (a₁ := a₁.subst (Subst.wkN _)) hhead (hΘ.appendCtxWF hΔ)
        (hΓ.append_id (hΘ'.substitution hσ.left))
        (params_lift hp₁) (params_lift hp₂) (hargs.wkN _)
        (by rw [Ctx.instL_append]; exact hσ.liftN hΘ')
      rw [Inductive.inputTele_instL, Inductive.inputTele_subst] at hb
      simpa [b, hl i] using! hb
    · intro j
      simpa [b] using! ((hi j).instLevel a₁.levels).substitution_congr
        (.ofEq (hΔ.instLevel a₁.levels) hσ)

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ctor : Ctor ζ ι s c}
  {a a₁ a₂ : IndArgs ζ ℓ n ι}
  {fds fds₁ fds₂ : Subst ζ ℓ (ι.ctors s c).nfields n}

theorem InductiveWF.projection_positive_level (h : InductiveWF E I) (hs : Projectible ι s c)
    (j : Fin (ι.ctors s c).nposFields) :
    ((I.ctors s c).positive j).level E I Level.param ≤ I.level := by
  cases (h.ctors s c).levelOK j with
  | inl hj => exact False.elim ((h.flags.projections s hs.enabled).1 hj.2)
  | inr hj => exact hj

theorem CtorWF.ordinaryCtx (h : CtorWF E I ctor) (hB : InductiveWF E I) :
    E[I.params ++ ctor.ordinaryTele] ⊢ ok :=
  (h.ordinaryTeleAux _ le_rfl).appendCtxWF hB.params.ctxWF

theorem CtorWF.positiveFieldExpr_congr (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (h : CtorWF E (E.get a₁.head).block ctor) (f : Fin (ι.ctors s c).nposFields)
    (hargs : E[Γ] ⊢ a₁ ≡ a₂ args) :
    (∀ g, E[Γ] ⊢ fds₁ g ≡ fds₂ g : ctor.ordinaryFieldExpr a₁.levels a₁.params fds₁ g) →
    E[Γ] ⊢ ctor.positiveFieldExpr a₁ fds₁ f ≡ ctor.positiveFieldExpr a₂ fds₂ f :
      .sort ((ctor.positive f).level E (E.get a₁.head).block Level.param){a₁.levels} := by
  intro hf
  have hσ := Ctor.forall_ordinarySubst le_rfl hargs.params hf
  have ht := (h.positive f).instantiatedType_congr hE rfl
    (h.ordinaryCtx (hE.entryWF _).block) hΓ
    (by simp) (by simp) hargs hσ
  simpa [Ctor.positiveFieldExpr, ← hargs.levels] using ht

theorem CtorWF.positiveFieldExpr (h : CtorWF E (E.get a.head).block ctor)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (f : Fin (ι.ctors s c).nposFields) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fds g : ctor.ordinaryFieldExpr a.levels a.params fds g) →
    E[Γ] ⊢ ctor.positiveFieldExpr a fds f typ :=
  fun hp ha hf => ⟨_, h.positiveFieldExpr_congr hE (.id hΓ) f ⟨rfl, rfl, hp, ha⟩ hf⟩

theorem CtorWF.fieldTele (h : CtorWF E (E.get a.head).block ctor)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels})
    (stop : Fin ((ι.ctors s c).nposFields + 1) := ⟨(ι.ctors s c).nposFields, Nat.lt_succ_self _⟩) :
    E[Γ] ⊢ (ctor.fieldTele a stop) ctx := by
  have htele := h.ordinaryFieldTele hp
  refine htele.append ?_
  apply TeleWF.ofTypes
  intro f
  have hargs : E[Γ] ⊢ a ≡ a args := ⟨rfl, rfl, hp, ha⟩
  exact ⟨_, trivial, h.positiveFieldExpr_congr hE (.id (htele.appendCtxWF hΓ)) _
    (hargs.wkN _) fun g => h.boundOrdinary g hp⟩

@[typing_rule]
theorem Defeq.ctor_congr {posFds₁ posFds₂ : Subst ζ ℓ (ι.ctors s c).nposFields n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ) (hargs : E[Γ] ⊢ a₁ ≡ a₂ args) :
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
      ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fds₁ f) →
    (∀ f, E[Γ] ⊢ posFds₁ f ≡ posFds₂ f :
      ((E.get a₁.head).block.ctors s c).positiveFieldExpr a₁ fds₁ f) →
    E[Γ] ⊢ a₁.ctor s c fds₁ posFds₁ ≡ a₂.ctor s c fds₂ posFds₂ :
      a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁) := by
  intro hf hr
  have ⟨hη, hl, hp, ha⟩ := hargs
  have hB := (hE.entryWF a₁.head).block
  have hC := hB.ctors s c
  refine Defeq.ctorDF (fieldLevels := fun f =>
    (((E.get a₁.head).block.ctors s c).ordinary f).level{a₁.levels})
    (posFieldLevels := fun f =>
      (((E.get a₁.head).block.ctors s c).positive f |>.level E
        (E.get a₁.head).block Level.param){a₁.levels})
    hη hl hp ha hf hr ?_ ?_ (.indDF hη hl hp ha ?_)
  · intro f
    simpa [← hη, ← hl] using hC.ordinaryFieldExpr_congr hB.params f hp (fun g _ => hf g)
  · intro f
    simpa [← hη] using hC.positiveFieldExpr_congr hE hΓ f hargs hf
  · intro i
    simpa [← hη, ← hl] using hC.targetIndex_congr hB.params i hp hf

end Metalean
