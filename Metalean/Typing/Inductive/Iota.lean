/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Interpret

import Metalean.Meta.Typing
import Metalean.Syntax.Inductive.Iota.Substitution
import Metalean.Syntax.Substitution
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean.Eliminator

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n}

theorem iotaLhs_hasType (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ) :
    (∀ p, E[Γ] ⊢ F.args.params p :
      (E.get F.args.head).block.paramType F.args.levels F.args.params p) →
    (∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) →
    (∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
        (F.args.inputs i)] ⊢ F.predicates i : .sort (F.predLevels i)) →
    (∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
        (F.args.inputs i)] ⊢ F.sections i : F.predicates i) →
    (E.get F.args.head).block.RecAllowed E F.level →
    (∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) →
    (∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _))
      (F.args.recField E s c j) (F.args.recField E s c j)
      (F.choices s c j) (F.choices s c j)) →
    (∀ f, E[Γ] ⊢ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j) →
    E[Γ] ⊢ F.iotaLhs E s c fs xs : F.iotaType E s c fs xs := by
  intro hp ha hP hh hr hm hc hq hf hx
  have hC := (hE.entryWF F.args.head).block.ctors s c
  have hσ := Ctor.forall_ordinarySubst le_rfl hp hf
  have hi := fun i => hC.targetIndex i hσ
  typing

private theorem iotaArgs (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ) :
    (∀ j, E[(Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele
        F.args.levels F.args.params).snoc (F.field E s c j).type] ⊢
      (F.field E s c j).value : (F.field E s c j).predicate) →
    (∀ f, E[Γ] ⊢ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j) →
    let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
    let Θ := Lifting.tele (F.field E s c)
    let σ : Subst ζ ℓ (n + (ι.ctors s c).nfields) n := Fin.append Subst.id fs
    let ws := Fin.interleave xs (F.iotaIH E s c fs xs)
    (∀ f, E[Γ] ⊢ fs f : (Δ.entry (by omega) (by omega)).subst
      (Fin.append Subst.id fun g => fs (g.castLE f.isLt.le))) ∧
    E[Γ] ⊢ σ ⊣ Γ ++ Δ ∧
    ∀ p, E[Γ] ⊢ ws p : (Θ.entry (by omega) (by omega)).subst
      (Fin.append σ fun q => ws (q.castLE p.isLt.le)) := by
  intro hv hf hx
  let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Θ := Lifting.tele (F.field E s c)
  let σ : Subst ζ ℓ (n + (ι.ctors s c).nfields) n := Fin.append Subst.id fs
  let ihs := F.iotaIH E s c fs xs
  have hfs (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊢ fs f :
      (Δ.entry (by omega) (by omega)).subst
        (Fin.append Subst.id fun g => fs (g.castLE f.isLt.le)) := by
    simpa [Δ] using hf f
  have hσ : E[Γ] ⊢ σ ⊣ Γ ++ Δ := SubstEq.extendFamily hΓ hfs
  have hxs (j : Fin (ι.ctors s c).nrecFields) :
      E[Γ] ⊢ xs j : ((F.field E s c j).subst σ).type := by
    rw [field_subst_type]
    exact hx j
  have hihs (j : Fin (ι.ctors s c).nrecFields) :
      E[Γ] ⊢ ihs j : ((F.field E s c j).subst σ).predicate.inst (xs j) := by
    have h := (hv j).substitution (SubstEq.extend (hxs j) hσ)
    simpa [ihs, iotaIH, Lifting.subst, Expr.inst_subst_lift] using h
  refine ⟨hfs, hσ, fun p => ?_⟩
  have hp := forall_caseSubst (motive := fun _ e t => E[Γ] ⊢ e : t)
    (fun v => hΓ.var v) hf hxs hihs (p.natAdd (n + (ι.ctors s c).nfields))
  rw [CtorSig.caseSubst, Fin.append_right, caseTele, ← Tele.append_assoc, Ctx.get_subst_append_right] at hp
  exact hp

theorem iotaRhs_hasType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (∀ p, E[Γ] ⊢ F.args.params p :
      (E.get F.args.head).block.paramType F.args.levels F.args.params p) →
    (∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) →
    (∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
        (F.args.inputs i)] ⊢ F.predicates i : .sort (F.predLevels i)) →
    (∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
        (F.args.inputs i)] ⊢ F.sections i : F.predicates i) →
    (E.get F.args.head).block.RecAllowed E F.level →
    (∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) →
    (∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.subst (Subst.wkN _))
      (F.args.recField E s c j) (F.args.recField E s c j)
      (F.choices s c j) (F.choices s c j)) →
    (∀ f, E[Γ] ⊢ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j) →
    E[Γ] ⊢ F.iotaRhs E s c fs xs : F.iotaType E s c fs xs := by
  intro hp ha hP hh hr hm hc hq hf hx
  let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Θ := Lifting.tele (F.field E s c)
  have hl j := (field_congr hE hΓ s c j rfl rfl hp
    (fun i => ⟨ha i, rfl, hP i⟩) rfl hm (hq s c j)).2 hh hr hc hq
  have ⟨hfs, _, hargs⟩ := iotaArgs (.id hΓ) (fun j => (hl j).value) hf hx
  have hminor := hc s c
  rw [caseFnType, caseTele, Ctx.pi, Tele.foldr_append] at hminor
  change E[Γ] ⊢ F.minor s c : Δ.pi (Θ.pi (F.caseType E s c)) at hminor
  rw [← Expr.subst_id (Δ.pi _)] at hminor
  have hord := Ctx.pi_applyFamily hminor hfs
  have hrhs := Ctx.pi_applyFamily hord hargs
  change E[Γ] ⊢ F.iotaRhs E s c fs xs :
    (F.caseType E s c).subst ((ι.ctors s c).caseSubst fs xs (F.iotaIH E s c fs xs)) at hrhs
  simpa using hrhs

theorem iotaRhs_lam_of_fields (hE : EnvWF E) (hΓ : E[Γ] ⊢ Subst.id ⊣ Γ)
    {x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)}
    (hxbody : E[Γ ++ F.caseTele E s c] ⊢ x : F.caseType E s c)
    (hminor : F.minor s c = (F.caseTele E s c).lam x) :
    (∀ p, E[Γ] ⊢ F.args.params p :
      (E.get F.args.head).block.paramType F.args.levels F.args.params p) →
    (∀ j, LiftingEq E (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele
      F.args.levels F.args.params)
      ((((E.get F.args.head).block.ctors s c).recursive j).level E (E.get F.args.head).block
        Level.param){F.args.levels} (F.field E s c j) (F.field E s c j)) →
    (∀ f, E[Γ] ⊢ fs f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f) →
    (∀ j, E[Γ] ⊢ xs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr F.args fs j) →
    E[Γ] ⊢ F.iotaRhs E s c fs xs ≡
      x.subst ((ι.ctors s c).caseSubst fs xs (F.iotaIH E s c fs xs)) : F.iotaType E s c fs xs := by
  intro hp hl hf hx
  let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Θ := Lifting.tele (F.field E s c)
  let σ : Subst ζ ℓ (n + (ι.ctors s c).nfields) n := Fin.append Subst.id fs
  let ws := Fin.interleave xs (F.iotaIH E s c fs xs)
  have ⟨hfs, hσ, hargs⟩ := iotaArgs hΓ (fun j => (hl j).value) hf hx
  have hΔ := ((hE.entryWF F.args.head).block.ctors s c).ordinaryFieldTele hp
  have hΘ := Lifting.tele_congr fun j => (hl j).toPredicateEq
  have hxbody : E[(Γ ++ Δ) ++ Θ] ⊢ x : F.caseType E s c := by
    rwa [Tele.append_assoc]
  have hlam := hΘ.lam hxbody
  have hfam := Ctx.pi_applyFamily (Ctx.lam_applyFamily hΓ hΔ hfs hlam) hargs
  have hargs' (p : Fin (2 * (ι.ctors s c).nrecFields)) : E[Γ] ⊢ ws p :
      ((Θ.substN σ _).entry (by omega) (by omega)).subst
        (Fin.append Subst.id fun q => ws (q.castLE p.isLt.le)) := by
    rw [Ctx.entry_substN _ _ _ p.val (by omega) (by omega) (by omega) (by omega),
      Expr.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
    exact hargs p
  have hbeta := Ctx.lam_applyFamily hΓ (hΘ.left.substitution hσ) hargs' (hxbody.substitution (hσ.liftN hΘ.left))
  rw [← Ctx.lam_subst] at hbeta
  simp only [Expr.subst_subst, Subst.liftN_comp_append, Subst.comp_id] at hbeta
  have hr := hfam.trans hbeta
  rw [iotaRhs, hminor, caseTele, Ctx.lam, Tele.foldr_append]
  change E[Γ] ⊢ ((Δ.lam (Θ.lam x)).apps fs).apps ws ≡
    x.subst ((ι.ctors s c).caseSubst fs xs (F.iotaIH E s c fs xs)) :
    F.iotaType E s c fs xs
  change E[Γ] ⊢ ((Δ.lam (Θ.lam x)).apps fs).apps ws ≡
    x.subst ((ι.ctors s c).caseSubst fs xs (F.iotaIH E s c fs xs)) :
    (F.caseType E s c).subst ((ι.ctors s c).caseSubst fs xs (F.iotaIH E s c fs xs)) at hr
  simpa using hr

end Metalean.Eliminator
