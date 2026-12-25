/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Inductive

@[expose] public noncomputable section

namespace Metalean.Domain

open Inductive OmegaCompletePartialOrder

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
  (hE : E ⊢ ok) (pre : Env.Prefix E₀ E)
  (blocks : ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block)

attribute [local irreducible] Env.find

private theorem validate {pre : Env.Prefix E₀ E} {m} {Γ : Ctx ζ₀ ℓ 0 m} {a b A : Expr ζ₀ ℓ m}
    (he : E₀[Γ] ⊢ a ≡ b : A)
    (h : E[Γ.map pre.sigs] ⊢ a.map pre.sigs ≡ b.map pre.sigs : A.map pre.sigs →
      (model Δ pre).holds he) :
    (model Δ pre).holds he :=
  h (he.map pre)

set_option linter.longDeclaration false in
include hE blocks in
theorem soundness : (model Δ pre).Sound := by
  intro _ _ _ _ _ he
  change (model Δ pre).holds he
  induction he using Defeq.rec (motive_2 := @Interpretation.holdsChoice _ _ _ (model Δ pre)) with
  | var _ ih =>
    map_rule pre, model
    exact .var ih.eq
  | symm _ ih =>
    map_rule pre, model
    exact ih.symm
  | trans _ _ ih₁ ih₂ =>
    map_rule pre, model
    exact ih₁.trans ih₂
  | sortDF =>
    map_rule pre, model
    apply Judgment.ofSort .sortDF
    · intro σ τ ρ v
      simp [eval_eq E Δ (.sort _), evaluate]
    · intro σ ρ v h
      have e := congrArg (Level.eval (fun _ => 0)) h
      simp at e
  | constDF _ ht =>
    map_rule pre, model
    refine ⟨.constDF ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.const ..), evaluate]
    · simp [eval_eq E Δ (.const ..), evaluate, eval_closed, Expr.wkClosed_subst]
  | indDF hη hl _ _ _ ip ia ii =>
    map_rule pre, model
    exact Block.ind hE (blocks _) ⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩ ii
  | @ctorDF _ Γ ι a₁ a₂ s c fs₁ fs₂ gs₁ gs₂ _ _ hη hl _ _ _ _ _ _ _ ip ia hf hg jt ju =>
    refine validate _ fun h => ?_
    map_rule pre, model
    have j := blocks a₁.head
    let a₁ := a₁.map pre.sigs
    let a₂ := a₂.map pre.sigs
    let fs₁ := Subst.map pre.sigs fs₁
    let fs₂ := Subst.map pre.sigs fs₂
    let gs₁ := Subst.map pre.sigs gs₁
    let gs₂ := Subst.map pre.sigs gs₂
    have hargs : E[Γ.map pre.sigs] ⊨[Δ] a₁ ≡ a₂ args :=
      ⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩
    refine ⟨h, ?_, ?_⟩
    · intro σ τ ρ w
      let b₁ := a₁.subst σ
      let b₂ := a₂.subst τ
      let C₁ := (E.get b₁.head).block.ctors s c
      let C₂ := (E.get b₂.head).block.ctors s c
      have hη' : b₁.head = b₂.head := hargs.head
      have hl' : b₁.levels = b₂.levels := hargs.levels
      have hb := indArgsName_subst_eq hE w.left.source w.left.target w.eq hargs.eq
      have ef f : name E Δ (C₁.ordinaryFieldExpr b₁.levels b₁.params (fs₁.comp σ) f)
        (fs₁.comp σ f) =
          name E Δ (C₂.ordinaryFieldExpr b₂.levels b₂.params (fs₂.comp τ) f) (fs₂.comp τ f) := by
        simpa using! name_eq (w.type (jt f).eq) (w.sub (hf f).eq)
      have eg f : name E Δ (C₁.positiveFieldExpr b₁ (fs₁.comp σ) f) (gs₁.comp σ f) =
          name E Δ (C₂.positiveFieldExpr b₂ (fs₂.comp τ) f) (gs₂.comp τ f) := by
        have h := name_eq (w.type (ju f).eq) (w.sub (hg f).eq)
        rw [Ctor.positiveFieldExpr_subst, Ctor.positiveFieldExpr_subst] at h
        exact h
      have hlev : (E.get b₁.head).block.level{b₁.levels} =
        (E.get b₂.head).block.level{b₂.levels} := by
        rw [hη', hl']
      simp only [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue]
      rw [hlev]
      split
      · congr 1 <;> exact congr(pack (Layer.ctor $hb s c $(funext ef) $(funext eg)
          $(funext fun i => (hf i).agrees w) $(funext fun i => (hg i).agrees w)))
      · rfl
    · intro σ ρ w
      let b := a₁.subst σ
      let d := indArgsName E Δ b
      by_cases hs : (E.get a₁.head).block.level{a₁.levels}.rel ∧ Projectible ι s c
      · exact record_fixed hE j hs.2 hs.1 w hargs.left
          (fun f => (hf f).left) (fun f => (hg f).left) h.left
      rw [IndArgs.ind, IndArgs.ctor, eval_eq E Δ (.ind ..), evaluate,
        eval_eq E Δ (.ctor ..), evaluate, project_unfold, next, inductiveCode, unpack_pack, reflect]
      by_cases hl : (E.get a₁.head).block.level{a₁.levels}.rel
      · have hn : ¬ ∃ c, Projectible ι s c :=
          fun hd => hd.elim fun _ hd => hs ⟨hl, (hd.ctor_unique c).symm ▸ hd⟩
        have hl' : (E.get d.head).block.level{d.levels}.rel := hl
        rw [ite_eq_left hl', dite_eq_right hn]
      · have hl' : ¬ (E.get d.head).block.level{d.levels}.rel := hl
        have hl'' : ¬ (E.get b.head).block.level{b.levels}.rel := hl
        rw [ite_eq_right hl', constructorValue, ite_eq_right hl'']
  | @projDF _ Γ ι a₁ a₂ s c f maj₁ _ _ h hη hl _ _ _ _ ip ia hm =>
    refine validate _ fun he => ?_
    map_rule pre, model
    have j := blocks a₁.head
    let a₁ := a₁.map pre.sigs
    let maj₁ := maj₁.map pre.sigs
    have hargs : E[Γ.map pre.sigs] ⊨[Δ] a₁ ≡ (a₂.map pre.sigs) args :=
      ⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩
    refine ⟨he, fun w => ?_, ?_⟩
    · rw [eval_proj, eval_proj, hm.agrees w]
    · intro σ ρ w
      by_cases hrel : (E.get a₁.head).block.level{a₁.levels}.rel
      · have ⟨hc, hf, hr⟩ := j.projection_arguments hE h hrel w hargs.left
          (h.name_major w hm.eq.left) (hm.fixed w)
        have ⟨hn, hk⟩ := projection_names hE h w hm.eq.left
        have hfield (i : Fin (ι.ctors s c).nfields) :
            E[Δ; σ; ρ]⟦.proj i.val maj₁⟧ = field (unpack (E[Δ; σ; ρ]⟦maj₁⟧)).components i := by
          rw [eval_proj]
          exact projectionValue_of_components hc (.inl i)
        cases f with
        | inl i =>
          rw [eval_proj, projectionValue_of_components hc (.inl i)]
          simp only [Projectible.projectionType, CtorSig.Field.index, Sum.elim_inl, hn i]
          exact hf i fun k _ => hfield k
        | inr i =>
          rw [eval_proj, projectionValue_of_components hc (.inr i)]
          simp only [Projectible.projectionType, CtorSig.Field.index, Sum.elim_inr, hk i]
          exact hr i hfield
      · have hz : (E.get a₁.head).block.level{a₁.levels} = .zero := by simpa using hrel
        exact (j.erasedProjections hE w.source h hz hargs.left hm.left f).fixed w
  | @projCtor _ Γ ι a s c f fs gs _ h _ _ _ _ _ _ _ ip ia hf hg _ _ hr =>
    refine validate _ fun he => ?_
    map_rule pre, model
    have j : Block E Δ (E.get (a.map pre.sigs).head).block := blocks a.head
    rw [show (Sum.elim fs gs f).map pre.sigs =
      Sum.elim (Subst.map pre.sigs fs) (Subst.map pre.sigs gs) f by cases f <;> rfl] at hr he ⊢
    let a := a.map pre.sigs
    let fs := Subst.map pre.sigs fs
    let gs := Subst.map pre.sigs gs
    have hargs : E[Γ.map pre.sigs] ⊨[Δ] a ≡ a args := ⟨rfl, rfl, ip, ia⟩
    apply Judgment.ofRight he hr
    intro σ ρ w
    have hv :
        projectionValue f.index (E[Δ; σ; ρ]⟦a.ctor s c fs gs⟧) =
          E[Δ; σ; ρ]⟦Sum.elim fs gs f⟧ := by
      simp only [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue]
      by_cases hrel : (E.get (a.subst σ).head).block.level{(a.subst σ).levels}.rel
      · rw [ite_eq_left hrel, projectionValue, components_withFields_ctor,
          unpack_pack, Layer.projection_ctor]
        cases f <;> rfl
      rw [ite_eq_right hrel, projectionValue_bot]
      have hz : (E.get a.head).block.level{a.levels} = .zero := by
        simpa using (show ¬ (E.get a.head).block.level{a.levels}.rel from hrel)
      have hI := (hE.entryWF a.head).block
      cases f with
      | inl i =>
        have ⟨hΘ, q⟩ := j.field a.levels i
        have ht := q.substitution (Context.wf hΘ) (Ctor.forall_ordinarySubst i.isLt.le hargs.params
          (fun k => hf (k.castLE i.isLt.le)))
        rw [inst_eq_zero_of_le (hI.projection_field_level h i) a.levels hz] at ht
        exact ((hf i).empty ht w).symm
      | inr i =>
        have ht := j.positiveFieldExpr hE w.source hargs hf i
        rw [inst_eq_zero_of_le (hI.projection_positive_level h i) a.levels hz] at ht
        exact ((hg i).empty ht w).symm
    rw [eval_proj, hv]
  | @recrDF _ Γ _ F₁ F₂ s is₁ _ maj₁ _ hη hl _ _ hv _ _ hu hr _ _ _ _ _ _ ip ia
      iP ih im ic iq hi hx =>
    map_rule pre, model
    have j := blocks F₁.args.head
    let F₁ := F₁.map pre.sigs
    let is₁ := Subst.map pre.sigs is₁
    let maj₁ := maj₁.map pre.sigs
    have hF : EliminatorJudgment E Δ (fun _ => eval E Δ) (Γ.map pre.sigs) F₁ (F₂.map pre.sigs) :=
      ⟨⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩, hv,
        fun i => (iP i).eq, fun i => (ih i).eq, fun i => (ih i).approximates le_rfl,
        hu, pre.allowed hr, im, ic, iq⟩
    exact ⟨hF.eq.recr hF.allowed (fun i => (hi i).eq) hx.eq,
      fun w => (preservesElimination hE Δ w.left.source j hF hi hx).agrees w,
      fun {σ ρ} _ => by
        rw [eval_eq E Δ (F₁.apply s is₁ maj₁) σ ρ]
        simp only [Eliminator.apply_subst, Inductive.motiveResult_subst]
        exact project_idempotent ..⟩
  | appDF _ _ _ _ _ ia ib iff ix hi =>
    map_rule pre, model
    exact .application ia ib iff ix hi.eq
  | lamDF _ _ _ _ _ ia hB hB' ib hb' =>
    map_rule pre, model
    exact .lambda ia hB.eq hB'.eq ib hb'.eq
  | forallEDF _ _ _ ia ib hB' =>
    map_rule pre, model
    exact .pi ia ib hB'.eq
  | defeqDF _ _ e h =>
    map_rule pre, model
    refine ⟨.defeqDF e.eq h.eq, h.agrees, fun v => ?_⟩
    rw [← e.agrees v.refl, ← name_eq (v.refl.type e.eq) (v.refl.sub h.eq.left)]
    exact h.fixed v
  | beta _ _ _ _ _ _ ia _ ib ix _ ih =>
    refine validate _ fun he => ?_
    map_rule pre, model
    apply Judgment.ofRight he ih
    intro σ ρ w
    rw [eval_app, eval_lam, app_lam, body_at w ia ib ix]
  | zeta _ _ _ _ _ _ _ ih =>
    refine validate _ fun he => ?_
    map_rule pre, model
    apply Judgment.ofRight he ih
    intro σ ρ w
    rw [eval_eq E Δ (.letE ..), evaluate, eval_inst]
  | @eta _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ hf =>
    refine validate _ fun he => ?_
    map_rule pre, model
    apply Judgment.ofRight he hf
    intro σ ρ w
    have p := hf.fixed w
    rw [eval_pi] at p
    have e := p
    rw [project_pi] at e
    rw [eval_lam]
    refine Eq.trans ?_ e
    congr 1
    conv => lhs; unfold body family
    apply bind_ext
    intro t ht hn d
    have k := app_equation p ht (project E Δ t (E[Δ; σ; ρ]⟦A.map pre.sigs⟧, d))
    simp only [hn, project_idempotent] at k
    simpa [eval_app, eval_wk, eval_eq E Δ (.var _), evaluate] using k
  | @etaStruct _ Γ ι b s c is maj h _ _ _ _ ip ia hm =>
    refine validate _ fun he => ?_
    map_rule pre, model
    have j := blocks b.head
    let b := b.map pre.sigs
    let maj := maj.map pre.sigs
    have hargs : E[Γ.map pre.sigs] ⊨[Δ] b ≡ b args := ⟨rfl, rfl, ip, ia⟩
    apply Judgment.ofRight he hm
    intro σ ρ w
    rw [h.indices_eq (Subst.map pre.sigs is)] at hm
    let B := b.subst σ
    let a := indArgsName E Δ B
    let x := E[Δ; σ; ρ]⟦maj⟧
    let y := (unpack x).components
    have hx := hm.fixed w
    rw [Projectible.rebuildTerm, IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate]
    by_cases hl : (E.get b.head).block.level{b.levels}.rel
    · have ⟨he, _, _⟩ := j.projection_arguments hE h.toProjectible hl w hargs
        (h.name_major w hm.eq) hx
      have ⟨hn, hk⟩ := projection_names hE h.toProjectible w hm.eq
      have ev (f : Fin (ι.ctors s c).nfields) : E[Δ; σ; ρ]⟦.proj f.val maj⟧ = field y f := by
        rw [eval_proj]
        exact projectionValue_of_components he (.inl f)
      have er (j : Fin (ι.ctors s c).nposFields) :
          E[Δ; σ; ρ]⟦.proj ((ι.ctors s c).nfields + j.val) maj⟧ = posField y j := by
        rw [eval_proj]
        exact projectionValue_of_components he (.inr j)
      have hl' : (E.get B.head).block.level{B.levels}.rel := hl
      have hnη : ¬ (Projectible ι s c ∧ ¬IsStructure ι s c) := fun hh => hh.2 h
      have hy : y = x := by
        rw [eval_eq E Δ (b.ind s h.indices), IndArgs.ind, evaluate,
          project_record h.toProjectible hl',
          withFields, ite_eq_right hnη] at hx
        have hy := congrArg (fun v => (unpack v).components) hx
        rw [unpack_pack] at hy
        exact hy.symm.trans hx
      simp only [h.projType_subst, Expr.subst] at hn
      simp only [h.projPositiveType_subst, Expr.subst] at hk
      rw [constructorValue, ite_eq_left hl', withFields, ite_eq_right hnη]
      exact
        (congr(pack (Layer.ctor a s c $(funext hn) $(funext hk) $(funext ev) $(funext er)))).trans
        (he.trans hy)
    · have hl' : ¬ (E.get B.head).block.level{B.levels}.rel := hl
      have hl'' : ¬ (E.get a.head).block.level{a.levels}.rel := hl
      rw [eval_eq E Δ (b.ind s h.indices), IndArgs.ind, evaluate] at hx
      rw [project_unfold, next, inductiveCode, unpack_pack, reflect, ite_eq_right hl''] at hx
      rw [constructorValue, ite_eq_right hl']
      exact hx
  | proofIrrel _ _ _ ip ia ib =>
    map_rule pre, model
    exact Judgment.ofRight (.proofIrrel ip.eq ia.eq ib.eq) ib fun v =>
      (ia.empty ip v).trans (ib.empty ip v).symm
  | @iota _ Γ _ F s c fs gs hal _ _ _ _ _ _ _ _ _ _ _ _ ip ia iP ih im ic iq hf hg _ _ hr =>
    refine validate _ fun e => ?_
    map_rule pre, model
    have j := blocks F.args.head
    let F := F.map pre.sigs
    let fs := Subst.map pre.sigs fs
    let gs := Subst.map pre.sigs gs
    have hal : (E.get F.args.head).block.LargeElim E := pre.large hal
    have hF : EliminatorJudgment E Δ (fun _ => eval E Δ) (Γ.map pre.sigs) F F :=
      ⟨⟨rfl, rfl, ip, ia⟩, rfl, fun i => (iP i).eq, fun i => (ih i).eq,
        fun i => (ih i).approximates le_rfl, rfl, .inl hal, im, ic, iq⟩
    apply Judgment.ofRight e hr
    intro σ ρ w
    let a := F.args.subst σ
    let is := (F.targetIndices E s c fs).comp σ
    let y := a.ctor s c (fs.comp σ) (gs.comp σ)
    let t := name E Δ (a.ind s is) y
    let G := canonical E Δ (F.subst σ)
    let cases := fun d => E[Δ; σ; ρ]⟦caseBody E F s d⟧
    let xs := fun i => E[Δ; σ; ρ]⟦fs i⟧
    let ys := fun i => E[Δ; σ; ρ]⟦gs i⟧
    have hy : E[Δ] ⊢ y : a.ind s is := by
      have h := w.refl.sub (Defeq.ctor_congr hE (.id w.source) hF.args.eq
        (fun f => (hf f).eq) (fun j => (hg j).eq))
      rw [IndArgs.ind_subst, IndArgs.ctor_subst] at h
      exact h
    have hz (hz : (E.get F.args.head).block.level{F.args.levels} = .zero) :
        (E.get F.args.head).block.Subsingleton E ∧ xs = ⊥ ∧ ys = ⊥ := by
      have hs := hal.subsingleton (ls := F.args.levels) (ν := fun _ => 0) (by simp [hz])
      have ey : ys = ⊥ := by
        funext i
        have h := j.positiveFieldExpr hE w.source hF.args hf i
        rw [hs.positive_zero hz i] at h
        exact (hg i).empty h w
      exact ⟨hs, erased_values j hs hz w hF.params hf, ey⟩
    have ei : is = ((E.get a.head).block.ctors s c).targetIndex a.levels a.params (fs.comp σ) :=
      F.targetIndices_subst E s c fs σ
    have hd : eliminate E Δ s cases G (indexNames E Δ a s is) t
        (E[Δ; σ; ρ]⟦F.args.ctor s c fs gs⟧) = E[Δ; σ; ρ]⟦F.iotaRhs E s c fs gs⟧ := by
      rw [ei] at hy ⊢
      rw [eval_eq E Δ (F.args.ctor s c fs gs)]
      exact eliminate_case hE w.target rfl rfl hy rfl hz fun _ _ ef eg =>
        apps_caseBody hE j hF hf hg w ef eg
    have hn := w.refl.name e
    have h := hr.fixed w
    rw [Eliminator.iotaType, motiveResult_subst] at hn h
    rw [eval_eq E Δ (F.iotaLhs E s c fs gs)]
    exact (congr(project E Δ $hn (E[Δ; σ; ρ]⟦F.iotaType E s c fs gs⟧, $hd))).trans h
  | @quotDF _ _ η u _ _ _ _ _ _ iα ir =>
    map_rule pre, model
    have hα := iα.eq
    have hr := ir.eq
    apply Judgment.ofSort (.quotDF hα hr)
    · intro σ τ ρ w
      rw [eval_eq, eval_eq, evaluate, evaluate]
      have e := quotName_eq (η := η.map pre.sigs) (w.sub hα) (by
        simpa [Quot.relType] using w.sub hr)
      simp only [quotName, Expr.quot.injEq, true_and] at e
      rw [e.1, e.2]
    · intro σ ρ w e
      have h := congrArg (Level.eval fun _ => 0) e
      simp at h
  | quotMkDF _ _ _ iα ir ia =>
    map_rule pre, model
    have hα := iα.eq
    have hr := ir.eq
    have ha := ia.eq
    refine ⟨.quotMkDF hα hr ha, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotMk ..), evaluate, name_eq (w.type hα) (w.sub ha), ia.agrees w]
    · rw [eval_eq E Δ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect]
  | @quotLiftDF _ Γ η _ v α _ r _ β _ f _ h₁ h₂ _ _ _ _ _ _ _ _ iα ir ib iff ih ia =>
    refine validate _ fun h => ?_
    map_rule pre, model
    have hh : E[Γ.map pre.sigs] ⊢ h₁.map pre.sigs ≡ h₂.map pre.sigs :
        Quot.compatType (E.get (η.map pre.sigs)).eqHead v (α.map pre.sigs) (r.map pre.sigs)
          (β.map pre.sigs) (f.map pre.sigs) := ih.eq
    refine ⟨h, fun w => ?_, fun w => ?_⟩
    · have e := name_eq (w.type ib.eq) (w.sub h)
      simp only [eval_eq E Δ (.quotLift ..), evaluate, e,
        ib.agrees w, iff.agrees w, ia.agrees w]
      rw [liftSpine_congr hE (w.sub iα.eq) (by simpa [Quot.relType] using w.sub ir.eq)
        (w.sub ib.eq) (by simpa using w.sub iff.eq)
        (by
          have hs := w.sub hh
          rw [Quot.compatType_subst] at hs
          exact hs)]
    · rw [eval_eq E Δ (.quotLift ..), evaluate, project_idempotent]
  | quotIndDF _ _ _ _ _ _ _ _ _ _ _ ht =>
    refine validate _ fun he => ?_
    map_rule pre, model
    refine ⟨he, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotInd ..), evaluate]
    · have e := ht.fixed w
      rw [eval_eq E Δ .prop, evaluate, project_unfold, next, unpack_pack, reflect] at e
      simp only [Level.rel, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at e
      rw [eval_eq E Δ (.quotInd ..), evaluate, ← e, project_decodeProp]
  | @quotIota _ _ η u v α r β f h a _ _ _ _ _ _ _ _ iα _ _ iF _ ia _ ik =>
    refine validate _ fun e => ?_
    map_rule pre, model
    have hα := iα.eq
    have ha := ia.eq
    apply Judgment.ofRight e ik
    intro σ ρ w
    have p := iF.fixed w
    rw [eval_pi] at p
    have t := w.refl.sub ha
    have d := eq_typeName (w.refl.type hα).left
    have eq (b : Expr ζ ℓ n) (hb : E[Δ] ⊢ (a.map pre.sigs).subst σ ≡ b : (α.map pre.sigs).subst σ) :
        app (E[Δ; σ; ρ]⟦f.map pre.sigs⟧) b (E[Δ; σ; ρ]⟦a.map pre.sigs⟧) =
          E[Δ; σ; ρ]⟦.app (f.map pre.sigs) (a.map pre.sigs)⟧ := by
      rw [eval_app, app_equation p (d.conv hb.right), app_equation p (d.conv t),
        name_eq d.right.typeEq (d.conv hb)]
    simp only [eval_eq E Δ (.quotLift ..), evaluate, w.refl.name e,
      eval_eq E Δ (.quotMk ..), evaluate, unpack_pack, liftAt, eq _ (eq_name t)]
    exact ik.fixed w
  | @delta _ _ _ η ls _ _ _ ht ih =>
    map_rule pre, model
    let η := η.map pre.sigs
    have h := Defeq.delta ht.eq ih.eq
    apply Judgment.ofRight h ih
    intro σ ρ w
    have e := w.refl.name h
    simp only [Expr.subst, Expr.wkClosed_subst] at e
    have k := ih.fixed w
    simp only [eval_closed, Expr.wkClosed_subst] at k
    simp only [eval_eq E Δ (.const ..), evaluate, eval_closed, e]
    have d : constant (fun _ => eval E Δ) η ls (E.get η) =
        E[Δ; Fin.elim0; ⊥]⟦(E.get η).defValue{ls}⟧ := by cases E.get η; rfl
    rwa [d]
  | skip => exact .skip
  | pi _ ih =>
    map_rule pre, model
    exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ie im ic iq =>
    map_rule pre, model
    exact .nested ie (pre.allowed hr) im ic iq

end Metalean.Domain
