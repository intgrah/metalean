/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Structure.Projection

@[expose] public section

namespace Metalean.Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {a a₁ a₂ : IndArgs ζ ℓ n ι} {maj maj₁ maj₂ : Expr ζ ℓ n}
  (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)

namespace Projection

open Projectible

section

variable (h : (E.get a₁.head).block.Projection E s c)

include hE hΓ

omit hΓ in
theorem projection_spec (_ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (f : Fin (ι.ctors s c).nfields) :
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projType E a₁ f maj₁ ≡ h.projType E a₂ f maj₂ :
      .sort (((E.get a₁.head).block.ctors s c).ordinary f).level{a₁.levels} := by
  intro hm
  induction f using Fin.strong_induction_on with
  | ind f ih =>
    have hB := (hE.entryWF a₁.head).block
    have hC := hB.ctors s c
    have hf g hg := Defeq.projDF (f := .inl g) h hη hl hp ha hm (ih g hg)
    simpa [projType, CtorSig.Field.index, ← hη, ← hl] using hC.ordinaryFieldExpr_congr hB.params f hp hf

theorem projTerm_congr (f : Fin (ι.ctors s c).nfields)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ .proj f.val maj₁ ≡ .proj f.val maj₂ : h.projType E a₁ f maj₁ := by
  intro hp ha hm
  exact .projDF (f := .inl f) h hη hl hp ha hm (h.projection_spec hE hΓ hη hl hp ha f hm)

theorem projType_congr (f : Fin (ι.ctors s c).nfields)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projType E a₁ f maj₁ ≡ h.projType E a₂ f maj₂ typ := by
  intro hp ha hm
  exact .ofDefEq (h.projection_spec hE hΓ hη hl hp ha f hm)

theorem recursive_projection_spec (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (j : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projRecursiveType E a₁ j maj₁ ≡ h.projRecursiveType E a₂ j maj₂ :
      .sort (((E.get a₁.head).block.ctors s c).recursive j |>.level
        E (E.get a₁.head).block Level.param){a₁.levels} := by
  intro hm
  have hC := (hE.entryWF a₁.head).block.ctors s c
  have ht := hC.recursiveFieldExpr_congr hE hΓ j hη hl hp ha
    (fun f => h.projTerm_congr hE hΓ f hη hl hp ha hm)
  simpa [projRecursiveType, ← hη] using ht

theorem projRecursive_congr (j : Fin (ι.ctors s c).nrecFields)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) maj₁ ≡
      .proj ((ι.ctors s c).nfields + j.val) maj₂ : h.projRecursiveType E a₁ j maj₁ := by
  intro hp ha hm
  exact .projDF (f := .inr j) h hη hl hp ha hm (h.recursive_projection_spec hE hΓ hη hl hp ha j hm)

theorem projRecursiveType_congr (j : Fin (ι.ctors s c).nrecFields)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projRecursiveType E a₁ j maj₁ ≡ h.projRecursiveType E a₂ j maj₂ typ := by
  intro hp ha hm
  exact .ofDefEq (h.recursive_projection_spec hE hΓ hη hl hp ha j hm)

theorem projection_congr (f : (ι.ctors s c).Field)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ .proj f.index maj₁ ≡ .proj f.index maj₂ : h.projectionType E a₁ f maj₁ := by
  cases f with
  | inl f => exact h.projTerm_congr hE hΓ f hη hl
  | inr j => exact h.projRecursive_congr hE hΓ j hη hl

theorem projectionType_congr (f : (ι.ctors s c).Field)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ h.projectionType E a₁ f maj₁ ≡ h.projectionType E a₂ f maj₂ typ := by
  cases f with
  | inl f => exact h.projType_congr hE hΓ f hη hl
  | inr j => exact h.projRecursiveType_congr hE hΓ j hη hl

end

variable (h : (E.get a.head).block.Projection E s c)

include hE hΓ

theorem projTerm_hasType (f : Fin (ι.ctors s c).nfields) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s h.indices →
    E[Γ] ⊢ .proj f.val maj : h.projType E a f maj :=
  h.projTerm_congr hE hΓ f rfl rfl

theorem projTerm_ctor (f : Fin (ι.ctors s c).nfields)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fs g : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs g) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs j) →
    E[Γ] ⊢ .proj f.val (a.ctor s c fs xs) ≡ fs f :
      h.projType E a f (a.ctor s c fs xs) := by
  intro hp ha hf hx
  have hm := Defeq.ctor_congr hE hΓ rfl rfl hp ha hf hx
  rw [h.indices_eq (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs)] at hm
  induction f using Fin.strong_induction_on with
  | ind f ih =>
    have hB := (hE.entryWF a.head).block
    have ht := (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp ih
    exact .projCtor (f := .inl f) h hp ha hf hx ht.left
      (h.projTerm_hasType hE hΓ f hp ha hm) (.defeqDF ht.symm (hf f))

theorem projRecursive_hasType (j : Fin (ι.ctors s c).nrecFields) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s h.indices →
    E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) maj : h.projRecursiveType E a j maj :=
  h.projRecursive_congr hE hΓ j rfl rfl

theorem projection_hasType (f : (ι.ctors s c).Field) :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ maj : a.ind s h.indices →
    E[Γ] ⊢ .proj f.index maj : h.projectionType E a f maj :=
  h.projection_congr hE hΓ f rfl rfl

theorem projRecursive_ctor (j : Fin (ι.ctors s c).nrecFields)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fs g : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs g) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs j) →
    E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) (a.ctor s c fs xs) ≡ xs j :
      h.projRecursiveType E a j (a.ctor s c fs xs) := by
  intro hp ha hf hx
  have hm := Defeq.ctor_congr hE hΓ rfl rfl hp ha hf hx
  rw [h.indices_eq (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs)] at hm
  have hC := (hE.entryWF a.head).block.ctors s c
  have ht := hC.recursiveFieldExpr_congr hE hΓ j rfl rfl hp ha
    (fun f => h.projTerm_ctor hE hΓ f hp ha hf hx)
  exact .projCtor (f := .inr j) h hp ha hf hx ht.left (h.projRecursive_hasType hE hΓ j hp ha hm)
    (.defeqDF ht.symm (hx j))

theorem projection_ctor (f : (ι.ctors s c).Field)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    (∀ g, E[Γ] ⊢ fs g : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs g) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs j) →
    E[Γ] ⊢ .proj f.index (a.ctor s c fs xs) ≡ Sum.elim fs xs f :
      h.projectionType E a f (a.ctor s c fs xs) := by
  cases f with
  | inl f => exact h.projTerm_ctor hE hΓ f
  | inr j => exact h.projRecursive_ctor hE hΓ j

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
    (fun f => .proj f.val maj))] at ht

end Projection

namespace IsStructure

variable (h : (E.get a.head).block.IsStructure E s c)

include hE hΓ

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
      E[Γ] ⊢ .proj f.val maj₁ : h.projType E a f maj₁ →
      E[Γ] ⊢ .proj f.val maj₂ : h.projType E a f maj₁ →
      E[Γ] ⊢ .proj f.val maj₁ ≡ .proj f.val maj₂ : h.projType E a f maj₁) →
    (∀ j,
      E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) maj₁ : h.projRecursiveType E a j maj₁ →
      E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) maj₂ : h.projRecursiveType E a j maj₁ →
      E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) maj₁ ≡
        .proj ((ι.ctors s c).nfields + j.val) maj₂ : h.projRecursiveType E a j maj₁) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : a.ind s is := by
  rw [h.indices_eq is]
  intro hp ha hm₁ hm₂ hf hr
  let C := (E.get a.head).block.ctors s c
  let fs₁ : Subst ζ ℓ (ι.ctors s c).nfields n := fun f => .proj f.val maj₁
  let fs₂ : Subst ζ ℓ (ι.ctors s c).nfields n := fun f => .proj f.val maj₂
  have hB := (hE.entryWF a.head).block
  have hC := hB.ctors s c
  have hf' (f : Fin (ι.ctors s c).nfields) :
      E[Γ] ⊢ fs₁ f ≡ fs₂ f : C.ordinaryFieldExpr a.levels a.params fs₁ f := by
    induction f using Fin.strong_induction_on with
    | ind f ih =>
      have ht := hC.ordinaryFieldExpr_congr hB.params f hp ih
      exact hf f (h.projTerm_hasType hE hΓ f hp ha hm₁)
        (.defeqDF ht.symm (h.projTerm_hasType hE hΓ f hp ha hm₂))
  have hr' (j : Fin (ι.ctors s c).nrecFields) :
      E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) maj₁ ≡
        .proj ((ι.ctors s c).nfields + j.val) maj₂ : h.projRecursiveType E a j maj₁ := by
    have ht := hC.recursiveFieldExpr_congr hE hΓ j rfl rfl hp ha hf'
    exact hr j (h.projRecursive_hasType hE hΓ j hp ha hm₁)
      (.defeqDF ht.symm (h.projRecursive_hasType hE hΓ j hp ha hm₂))
  have he := Defeq.ctor_congr hE hΓ rfl rfl hp ha hf' hr'
  rw [h.indices_eq (C.targetIndex a.levels a.params fs₁)] at he
  exact (h.rebuildTerm_eta hE hΓ hp ha hm₁).trans (he.trans (h.rebuildTerm_eta hE hΓ hp ha hm₂).symm)

end IsStructure

end Metalean.Inductive
