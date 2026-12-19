/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Structure.Projection

import Metalean.Syntax.Substitution
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean.Inductive.IsStructure

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {a a₁ a₂ : IndArgs ζ ℓ n ι} {maj maj₁ maj₂ : Expr ζ ℓ n}

variable {h : (E.get a₁.head).block.IsStructure E s c}

private theorem Projection.ordinary {f : Fin (ι.ctors s c).nfields}
    (p : Projection E Γ a₁ a₂ h (((E.get a₁.head).block.ctors s c).ordinary f).level{a₁.levels}
      (h.projType (a₁.subst Subst.wk) f (.var (Fin.last n)))
      (h.projType (a₂.subst Subst.wk) f (.var (Fin.last n)))
      ((ι.ctors s c).caseOrdinary f))
    (hl : a₁.levels = a₂.levels) (hm : E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices) :
    E[Γ] ⊢ h.projTerm a₁ f maj₁ ≡ h.projTerm a₂ f maj₂ : h.projType a₁ f maj₁ := by
  rw [h.projTerm_eq_recr, h.projTerm_eq_recr, ← hl]
  simpa [Expr.inst] using p.term hm

private theorem Projection.ordinary_iota {f : Fin (ι.ctors s c).nfields}
    (p : Projection E Γ a₁ a₁ h (((E.get a₁.head).block.ctors s c).ordinary f).level{a₁.levels}
      (h.projType (a₁.subst Subst.wk) f (.var (Fin.last n)))
      (h.projType (a₁.subst Subst.wk) f (.var (Fin.last n)))
      ((ι.ctors s c).caseOrdinary f))
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (hf : ∀ g, E[Γ] ⊢ fs g : ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs g)
    (hx : ∀ j, E[Γ] ⊢ xs j : ((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fs j) :
    E[Γ] ⊢ h.projTerm a₁ f (a₁.ctor s c fs xs) ≡ fs f :
      h.projType a₁ f (a₁.ctor s c fs xs) := by
  rw [projTerm_eq_recr]
  simpa [Expr.inst, CtorSig.caseOrdinary, CtorSig.caseSubst, Expr.boundVars] using
    p.iota hE hΓ hf hx

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
  (h : (E.get a₁.head).block.IsStructure E s c)

include hE hΓ

theorem projection_spec (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (f : Fin (ι.ctors s c).nfields) :
    Projection E Γ a₁ a₂ h (((E.get a₁.head).block.ctors s c).ordinary f).level{a₁.levels}
      (h.projType (a₁.subst Subst.wk) f (.var (Fin.last n)))
      (h.projType (a₂.subst Subst.wk) f (.var (Fin.last n)))
      ((ι.ctors s c).caseOrdinary f) := by
  induction f using Fin.strong_induction_on generalizing n with
  | h f ih =>
    have hB := (hE.entryWF a₁.head).block
    have hC := hB.ctors s c
    apply projection_congr hE hΓ hη hl hp ha
    next =>
      let T := a₁.ind s h.indices
      have hΔ := hΓ.snoc_id ⟨_, h.indType (fun p => (hp p).left) fun i => (ha i).left⟩
      have hp' := Defeq.params_wkN (Θ := .snoc .nil T) hp
      have ha' := Defeq.inputs_wkN (Θ := .snoc .nil T) ha
      have hv := h.varMajor (fun p => (hp p).left) fun i => (ha i).left
      have hl' : (a₁.subst Subst.wk).levels = (a₂.subst Subst.wk).levels := hl
      rw [projType_eq, projType_eq, ← hl']
      have hproj g hg := (ih g hg hΔ h hη hl' hp' ha').ordinary hl' hv
      exact hC.ordinaryFieldExpr_congr hB.params f hp' hproj
    next =>
      intro χ C σ b Δ hΔ hp' ha' hf hx
      rw [projType_subst, IndArgs.subst_subst, Subst.wk_comp_extend, Expr.subst, Subst.extend_last, projType_eq]
      have hproj g hg := (ih g hg hΔ h rfl rfl hp' ha').ordinary_iota hE hΔ hf hx
      exact .defeqDF (hC.ordinaryFieldExpr_congr hB.params f hp' hproj).symm (hf f)

theorem projTerm_congr (f : Fin (ι.ctors s c).nfields) :
    a₁.head = a₂.head →
    a₁.levels = a₂.levels →
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projTerm a₁ f maj₁ ≡ h.projTerm a₂ f maj₂ : h.projType a₁ f maj₁ := by
  intro hη hl hp ha hm
  exact (h.projection_spec hE hΓ hη hl hp ha f).ordinary hl hm

theorem projType_congr (f : Fin (ι.ctors s c).nfields) :
    a₁.head = a₂.head →
    a₁.levels = a₂.levels →
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projType a₁ f maj₁ ≡ h.projType a₂ f maj₂ typ := by
  intro hη hl hp ha hm
  have hB := (hE.entryWF a₁.head).block
  rw [projType_eq, projType_eq, ← hl]
  exact .ofDefEq ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp
    fun g _ => h.projTerm_congr hE hΓ g hη hl hp ha hm)

theorem recursive_projection_spec (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (j : Fin (ι.ctors s c).nrecFields) :
    Projection E Γ a₁ a₂ h
      ((((E.get a₁.head).block.ctors s c).recursive j).level E (E.get a₁.head).block Level.param){a₁.levels}
      (h.projRecursiveType (a₁.subst Subst.wk) j (.var (Fin.last n)))
      (h.projRecursiveType (a₂.subst Subst.wk) j (.var (Fin.last n)))
      ((ι.ctors s c).caseRecursive j) := by
  have hC := (hE.entryWF a₁.head).block.ctors s c
  apply projection_congr hE hΓ hη hl hp ha
  next =>
    let T := a₁.ind s h.indices
    have hΔ := hΓ.snoc_id ⟨_, h.indType (fun p => (hp p).left) fun i => (ha i).left⟩
    have hp' := Defeq.params_wkN (Θ := .snoc .nil T) hp
    have ha' := Defeq.inputs_wkN (Θ := .snoc .nil T) ha
    have hv := h.varMajor (fun p => (hp p).left) fun i => (ha i).left
    exact hC.recursiveFieldExpr_congr hE hΔ j hη hl hp' ha' fun f =>
      h.projTerm_congr hE hΔ f hη hl hp' ha' hv
  next =>
    intro χ C σ b Δ hΔ hp' ha' hf hx
    rw [projRecursiveType_subst, IndArgs.subst_subst, Subst.wk_comp_extend, Expr.subst, Subst.extend_last,
      projRecursiveType]
    have hproj f := (h.projection_spec hE hΔ rfl rfl hp' ha' f).ordinary_iota hE hΔ hf hx
    exact .defeqDF (hC.recursiveFieldExpr_congr hE hΔ j rfl rfl hp' ha' hproj).symm
      (hx j)

theorem projRecursive_congr (j : Fin (ι.ctors s c).nrecFields) :
    a₁.head = a₂.head →
    a₁.levels = a₂.levels →
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projRecursive a₁ j maj₁ ≡ h.projRecursive a₂ j maj₂ : h.projRecursiveType a₁ j maj₁ := by
  intro hη hl hp ha hm
  unfold projRecursive
  rw [← hl]
  simpa [Expr.inst] using (h.recursive_projection_spec hE hΓ hη hl hp ha j).term hm

theorem projRecursiveType_congr (j : Fin (ι.ctors s c).nrecFields) :
    a₁.head = a₂.head →
    a₁.levels = a₂.levels →
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projRecursiveType a₁ j maj₁ ≡ h.projRecursiveType a₂ j maj₂ typ := by
  intro hη hl hp ha hm
  exact .ofDefEq (((hE.entryWF a₁.head).block.ctors s c).recursiveFieldExpr_congr hE hΓ j
    hη hl hp ha fun f => h.projTerm_congr hE hΓ f hη hl hp ha hm)

variable (h : (E.get a.head).block.IsStructure E s c)

theorem projTerm_hasType (f : Fin (ι.ctors s c).nfields) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s h.indices →
    E[Γ] ⊢ h.projTerm a f maj : h.projType a f maj :=
  h.projTerm_congr hE hΓ f rfl rfl

theorem projTerm_ctor (f : Fin (ι.ctors s c).nfields)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fs g : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs g) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs j) →
    E[Γ] ⊢ h.projTerm a f (a.ctor s c fs xs) ≡ fs f :
      h.projType a f (a.ctor s c fs xs) := by
  intro hp ha hf hx
  exact (h.projection_spec hE hΓ rfl rfl hp ha f).ordinary_iota hE hΓ hf hx

theorem projRecursive_hasType (j : Fin (ι.ctors s c).nrecFields) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s h.indices →
    E[Γ] ⊢ h.projRecursive a j maj : h.projRecursiveType a j maj :=
  h.projRecursive_congr hE hΓ j rfl rfl

theorem projRecursive_ctor (j : Fin (ι.ctors s c).nrecFields)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fs g : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs g) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs j) →
    E[Γ] ⊢ h.projRecursive a j (a.ctor s c fs xs) ≡ xs j :
      h.projRecursiveType a j (a.ctor s c fs xs) := by
  intro hp ha hf hx
  have p := h.recursive_projection_spec hE hΓ rfl rfl hp ha j
  have hr := p.iota hE hΓ hf hx
  dsimp only at hr
  rw [CtorSig.caseRecursive, Expr.subst, CtorSig.caseSubst, Fin.append_right, Fin.interleave_left] at hr
  simpa [projRecursive, Expr.inst, CtorSig.caseRecursive] using hr

theorem rebuildTerm_hasType (is : Subst ζ ℓ (ι.nindices s) n) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s h.indices →
    E[Γ] ⊢ h.rebuildTerm a maj : a.ind s is := by
  intro hp ha hm
  have ht := Defeq.ctor_congr hE hΓ rfl rfl hp ha
    (fun f => h.projTerm_hasType hE hΓ f hp ha hm) (fun j => h.projRecursive_hasType hE hΓ j hp ha hm)
  rw [h.indices_eq is]
  rwa [h.indices_eq (((E.get a.head).block.ctors s c).targetIndex a.levels a.params
    (fun f => h.projTerm a f maj))] at ht

theorem rebuildTerm_eta {is : Subst ζ ℓ (ι.nindices s) n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s is →
    E[Γ] ⊢ maj ≡ h.rebuildTerm a maj : a.ind s is := by
  rw [h.indices_eq is]
  intro hp ha hm
  exact (Defeq.etaStruct h hp ha hm (h.rebuildTerm_hasType hE hΓ h.indices hp ha hm)).symm

theorem ext {is : Subst ζ ℓ (ι.nindices s) n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj₁ : a.ind s is →
    E[Γ] ⊢ maj₂ : a.ind s is →
    (∀ f,
      E[Γ] ⊢ h.projTerm a f maj₁ : h.projType a f maj₁ →
      E[Γ] ⊢ h.projTerm a f maj₂ : h.projType a f maj₁ →
      E[Γ] ⊢ h.projTerm a f maj₁ ≡ h.projTerm a f maj₂ : h.projType a f maj₁) →
    (∀ j,
      E[Γ] ⊢ h.projRecursive a j maj₁ : h.projRecursiveType a j maj₁ →
      E[Γ] ⊢ h.projRecursive a j maj₂ : h.projRecursiveType a j maj₁ →
      E[Γ] ⊢ h.projRecursive a j maj₁ ≡ h.projRecursive a j maj₂ : h.projRecursiveType a j maj₁) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a.ind s is := by
  rw [h.indices_eq is]
  intro hp ha hm₁ hm₂ hf hr
  let C := (E.get a.head).block.ctors s c
  let fs₁ := fun f => h.projTerm a f maj₁
  let fs₂ := fun f => h.projTerm a f maj₂
  have hB := (hE.entryWF a.head).block
  have hC := hB.ctors s c
  have hf' (f : Fin (ι.ctors s c).nfields) :
      E[Γ] ⊢ fs₁ f ≡ fs₂ f : C.ordinaryFieldExpr a.levels a.params fs₁ f := by
    induction f using Fin.strong_induction_on with
    | h f ih =>
      have ht := hC.ordinaryFieldExpr_congr hB.params f hp ih
      exact hf f (h.projTerm_hasType hE hΓ f hp ha hm₁)
        (.defeqDF ht.symm (h.projTerm_hasType hE hΓ f hp ha hm₂))
  have hr' (j : Fin (ι.ctors s c).nrecFields) :
      E[Γ] ⊢ h.projRecursive a j maj₁ ≡ h.projRecursive a j maj₂ : h.projRecursiveType a j maj₁ := by
    have ht := hC.recursiveFieldExpr_congr hE hΓ j rfl rfl hp ha hf'
    exact hr j (h.projRecursive_hasType hE hΓ j hp ha hm₁)
      (.defeqDF ht.symm (h.projRecursive_hasType hE hΓ j hp ha hm₂))
  have he := Defeq.ctor_congr hE hΓ rfl rfl hp ha hf' hr'
  rw [h.indices_eq (C.targetIndex a.levels a.params fs₁)] at he
  exact (h.rebuildTerm_eta hE hΓ hp ha hm₁).trans (he.trans (h.rebuildTerm_eta hE hΓ hp ha hm₂).symm)

end Metalean.Inductive.IsStructure
