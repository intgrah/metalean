/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure.Projection
public import Metalean.Typing.Inductive.Case
public import Metalean.Typing.Inductive.Iota

import Metalean.Syntax.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean.Inductive.IsStructure

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {a a₁ a₂ : IndArgs ζ ℓ n ι} {maj maj₁ maj₂ : Expr ζ ℓ n}

variable (h : (E.get a.head).block.IsStructure E s c)

include h

theorem indices_eq {α : Sort _} (g : Fin (ι.nindices s) → α) : g = h.indices :=
  funext h.no_indices.elim

theorem indType :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ a.ind s h.indices : .sort (E.get a.head).block.level{a.levels} :=
  fun hp ha => .indDF rfl rfl hp ha h.no_indices.elim

theorem varMajor :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ.snoc (a.ind s h.indices)] ⊢ .var (Fin.last n) :
      (a.subst Subst.wk).ind s h.indices := by
  intro hp ha
  have hv : E[Γ.snoc (a.ind s h.indices)] ⊢ .var (Fin.last n) : (a.ind s h.indices).wk := by
    rw [← Γ.get_last]
    exact .var (by simpa [Expr.wk] using (h.indType hp ha).wk (a.ind s h.indices))
  rw [← Expr.subst_wk, IndArgs.ind_subst, h.indices_eq (Subst.comp h.indices Subst.wk)] at hv
  exact hv

omit h

structure Projection (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (a₁ a₂ : IndArgs ζ ℓ n ι) (h : (E.get a₁.head).block.IsStructure E s c)
    (u : Level ℓ) (t₁ t₂ : Expr ζ ℓ (n + 1))
    (x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) : Prop where
  type : E[Γ.snoc (a₁.ind s h.indices)] ⊢ t₁ ≡ t₂ : .sort u
  body : E[Γ ++ (h.projection a₁ u t₁ x).caseTele E s c] ⊢ x :
    (h.projection a₁ u t₁ x).caseType E s c
  head : a₁.head = a₂.head
  levels : a₁.levels = a₂.levels
  params : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p
  inputs : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
    a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
  motive : ∀ t, E[Γ] ⊢ (h.projection a₁ u t₁ x).motive t ≡ (h.projection a₂ u t₂ x).motive t :
    (h.projection a₁ u t₁ x).motiveType t E
  minor : ∀ t d, E[Γ] ⊢ (h.projection a₁ u t₁ x).minor t d ≡ (h.projection a₂ u t₂ x).minor t d :
    (h.projection a₁ u t₁ x).caseFnType E t d

variable {h : (E.get a₁.head).block.IsStructure E s c} {u : Level ℓ}
  {t₁ t₂ : Expr ζ ℓ (n + 1)}
  {x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)}

theorem Projection.result (p : Projection E Γ a₁ a₂ h u t₁ t₂ x)
    (hm : E[Γ] ⊢ maj : a₁.ind s h.indices) :
    E[Γ] ⊢ motiveResult ((h.projection a₁ u t₁ x).motive s) h.indices maj ≡
      t₁.inst maj : .sort u := by
  rw [motiveResult, Expr.apps_eq_self_of_zero (Fin.eq_zero_of_isEmpty h.no_indices)]
  exact p.type.left.beta_inst hm

theorem Projection.term (p : Projection E Γ a₁ a₂ h u t₁ t₂ x)
    (hm : E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices) :
    E[Γ] ⊢ (h.projection a₁ u t₁ x).apply s h.indices maj₁ ≡
      (h.projection a₂ u t₂ x).apply s h.indices maj₂ : t₁.inst maj₁ := by
  let F₁ := h.projection a₁ u t₁ x
  let F₂ := h.projection a₂ u t₂ x
  have hv : F₁.predLevels = F₂.predLevels := by simp [F₁, F₂, projection, ← p.levels]
  have he := Defeq.recr p.head p.levels p.params p.inputs hv
    (fun i => (LiftingEq.const (p.inputs i)).predicate) (fun i => (LiftingEq.const (p.inputs i)).value)
    rfl (.inl h.largeElim) p.motive p.minor (fun _ _ _ => .skip)
    (is₂ := h.indices) h.no_indices.elim hm
  exact .defeqDF (p.result hm.left) he

private theorem field_lifting (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (j : Fin (ι.ctors s c).nrecFields) :
    let C := (E.get a₁.head).block.ctors s c
    LiftingEq E (Γ ++ C.ordinaryFieldTele a₁.levels a₁.params)
      ((C.recursive j).level E (E.get a₁.head).block Level.param){a₁.levels}
      ((h.projection a₁ u t₁ x).field E s c j) ((h.projection a₂ u t₂ x).field E s c j) := by
  have hB := (hE.entryWF a₁.head).block
  have hC := hB.ctors s c
  have hΘ := hC.ordinaryFieldTele fun p => (hp p).left
  have hσ := (paramSubstEq hp).liftN (hC.ordinaryTele a₁.levels)
  rw [← Ctx.instL_append] at hσ
  simp only [Eliminator.field, projection, RecField.interpret_skip, IndArgs.recField]
  rw [← hη, ← hl]
  exact (hC.recursive j).skip (a₂ := a₂.subst (Subst.wkN _))
    hE rfl (hC.ordinaryCtx hB) (hΓ.append_id hΘ)
    (by simp [IndArgs.subst]) (by simp [IndArgs.subst])
    hη hl (Defeq.params_wkN hp) (Defeq.inputs_wkN ha) hσ

theorem Projection.iota (p : Projection E Γ a₁ a₂ h u t₁ t₂ x)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (hf : ∀ f, E[Γ] ⊢ fs f :
      ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs f)
    (hx : ∀ j, E[Γ] ⊢ xs j : ((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fs j) :
    let F := h.projection a₁ u t₁ x
    E[Γ] ⊢ F.apply s h.indices (a₁.ctor s c fs xs) ≡
      x.subst ((ι.ctors s c).caseSubst fs xs (F.iotaIH E s c fs xs)) :
      t₁.inst (a₁.ctor s c fs xs) := by
  let F := h.projection a₁ u t₁ x
  have hp i := (p.params i).left
  have ha i := (p.inputs i).left
  have hP i := (LiftingEq.const (ha i)).predicate
  have hh i := (LiftingEq.const (ha i)).value
  have hmotive t := (p.motive t).left
  have hminor t d := (p.minor t d).left
  have hm := Defeq.ctor_congr hE hΓ rfl rfl hp ha hf hx
  rw [h.indices_eq (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs)] at hm
  have hl := F.iotaLhs_hasType hE hΓ hp ha hP hh (.inl h.largeElim) hmotive hminor (fun _ _ _ => .skip) hf hx
  have hr := F.iotaRhs_lam_of_fields hE hΓ p.body (h.projectionCases_self a₁ u t₁ x)
    hp (field_lifting hE hΓ rfl rfl hp ha) hf hx
  have hi := h.indices_eq (F.targetIndices E s c fs)
  have ht : E[Γ] ⊢ F.iotaType E s c fs xs ≡ t₁.inst (a₁.ctor s c fs xs) : .sort u := by
    rw [Eliminator.iotaType, hi]
    exact p.result hm
  have hiota := Defeq.iota h.largeElim hp ha hP hh hmotive hminor (fun _ _ _ => .skip)
    hf hx ht.left hl hr.left
  have he := Defeq.defeqDF ht (hiota.trans hr)
  rw [Eliminator.iotaLhs, hi] at he
  exact he

theorem projection_congr (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    E[Γ.snoc (a₁.ind s h.indices)] ⊢ t₁ ≡ t₂ : .sort u →
    (let χ := ι.ctors s c
     let C := (E.get a₁.head).block.ctors s c
     let σ : Subst ζ ℓ n (n + χ.nfields + 2 * χ.nrecFields) :=
       (Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nrecFields))
     let b := a₁.subst σ
     let Δ := Γ ++ (h.projection a₁ u t₁ x).caseTele E s c
     E[Δ] ⊢ Subst.id ⊣ Δ →
     (∀ p, E[Δ] ⊢ b.params p : (E.get b.head).block.paramType b.levels b.params p) →
     (∀ i, E[Δ ++ (E.get b.head).block.inputTele b.levels b.params i] ⊢
       b.inputs i : .sort ((E.get b.head).block.inputLevels i){b.levels}) →
     (∀ f, E[Δ] ⊢ χ.caseOrdinary f :
       C.ordinaryFieldExpr b.levels b.params χ.caseOrdinary f) →
     (∀ j, E[Δ] ⊢ χ.caseRecursive j :
       C.recursiveFieldExpr b χ.caseOrdinary j) →
     E[Δ] ⊢ x : t₁.subst (σ.extend (b.ctor s c χ.caseOrdinary χ.caseRecursive))) →
    Projection E Γ a₁ a₂ h u t₁ t₂ x := by
  intro hp ha ht hb
  let χ := ι.ctors s c
  let F₁ := h.projection a₁ u t₁ x
  let F₂ := h.projection a₂ u t₂ x
  let σ := (Subst.wkN (ζ := ζ) (ℓ := ℓ) (n := n) χ.nfields).comp (Subst.wkN (2 * χ.nrecFields))
  let b := a₁.subst σ
  let Δ := Γ ++ F₁.caseTele E s c
  let z := b.ctor s c χ.caseOrdinary χ.caseRecursive
  have hi : E[Γ] ⊢ a₁.ind s h.indices ≡ a₂.ind s h.indices :
      .sort (E.get a₁.head).block.level{a₁.levels} := .indDF hη hl hp ha h.no_indices.elim
  have hm : E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E := by
    rw [h.motiveType_self]
    exact .lamDF hi .sortDF .sortDF ht (hi.snocConv ht)
  have hB := (hE.entryWF a₁.head).block
  have htele : TeleEq E Γ (F₁.caseTele E s c) (F₂.caseTele E s c) :=
    hB.caseTele_congr hη hl hp fun j => LiftingEq.toPredicateEq (field_lifting hE hΓ hη hl hp ha j)
  have hp₁ p := (hp p).left
  have ha₁ i := (ha i).left
  have hΔ := hΓ.append_id htele.left
  have hp' : ∀ p, E[Δ] ⊢ b.params p : (E.get b.head).block.paramType b.levels b.params p := by
    unfold Δ b σ
    rw [Eliminator.caseTele, ← Tele.append_assoc, ← IndArgs.subst_subst]
    exact Defeq.params_wkN (Defeq.params_wkN hp₁)
  have ha' : ∀ i, E[Δ ++ (E.get b.head).block.inputTele b.levels b.params i] ⊢
      b.inputs i : .sort ((E.get b.head).block.inputLevels i){b.levels} := by
    unfold Δ b σ
    rw [Eliminator.caseTele, ← Tele.append_assoc, ← IndArgs.subst_subst]
    exact Defeq.inputs_wkN (Defeq.inputs_wkN ha₁)
  have ⟨hf, hx⟩ := F₁.caseFields hE hΔ hp₁
  have hz : E[Δ] ⊢ z : b.ind s h.indices := by
    have hd := Defeq.ctor_congr hE hΔ rfl rfl hp' ha' hf hx
    rw [h.indices_eq (((E.get b.head).block.ctors s c).targetIndex b.levels b.params χ.caseOrdinary)] at hd
    exact hd
  have hβ : E[Δ] ⊢ F₁.caseType E s c ≡ t₁.subst (σ.extend z) : .sort u := by
    have ht' : E[Δ.snoc (b.ind s h.indices)] ⊢ t₁.subst σ.lift : .sort u := by
      let C := (E.get a₁.head).block.ctors s c
      have hd := (ht.left.wkN_lift (Δ := C.ordinaryFieldTele a₁.levels a₁.params)).wkN_lift
        (Δ := Lifting.tele (F₁.field E s c))
      simp only [Expr.subst_subst, Subst.lift_comp] at hd
      rw [IndArgs.ind_subst, h.indices_eq (Subst.comp h.indices σ)] at hd
      unfold Δ
      rw [Eliminator.caseTele, ← Tele.append_assoc]
      exact hd
    change E[Δ] ⊢ (F₁.subst σ).iotaType E s c χ.caseOrdinary χ.caseRecursive ≡ _ : _
    rw [Eliminator.iotaType, motiveResult, Expr.apps_eq_self_of_zero (Fin.eq_zero_of_isEmpty h.no_indices),
      ← Expr.inst_subst_lift]
    have hj := ht'.beta_inst hz
    change E[Δ] ⊢ .app ((.lam (a₁.ind s h.indices) t₁ : Expr ζ ℓ n).subst σ) z ≡ _ : _
    rw [Expr.subst, IndArgs.ind_subst, h.indices_eq (Subst.comp h.indices σ)]
    exact hj
  have hbody : E[Δ] ⊢ x : F₁.caseType E s c := .defeqDF hβ.symm (hb hΔ hp' ha' hf hx)
  have hminor : E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c := by
    have he₁ : F₁.minor s c = (F₁.caseTele E s c).lam x := h.projectionCases_self a₁ u t₁ x
    have he₂ : F₂.minor s c = (F₂.caseTele E s c).lam x := by
      unfold F₂
      cases a₂ with
      | mk η₂ ls₂ ps₂ as₂ =>
        change a₁.head = η₂ at hη
        subst η₂
        exact projectionCases_self ⟨a₁.head, ls₂, ps₂, as₂⟩ h u t₂ x
    rw [he₁, he₂]
    exact htele.lam hbody
  have hmotive (t : Fin ι.nsorts) : E[Γ] ⊢ F₁.motive t ≡ F₂.motive t : F₁.motiveType t E := by
    obtain rfl := h.sort_unique t
    exact hm
  have hminors (t : Fin ι.nsorts) (d : Fin (ι.nctors t)) :
      E[Γ] ⊢ F₁.minor t d ≡ F₂.minor t d : F₁.caseFnType E t d := by
    obtain rfl := h.sort_unique t
    obtain rfl := h.ctor_unique d
    exact hminor
  exact ⟨ht, hbody, hη, hl, hp, ha, hmotive, hminors⟩

end Metalean.Inductive.IsStructure
