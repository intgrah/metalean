/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Basic.ExistsUnique
public import Metalean.Normalisation.Elimination

public section

namespace Metalean

namespace Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat}
  {pre : Env.Prefix E₀ E} {Γ : Ctx ζ₀ ℓ 0 n}
  {a b A : Expr ζ₀ ℓ n}

private theorem validate (he : E₀[Γ] ⊢ a ≡ b : A)
    (h : E[Γ.map pre.sigs] ⊨ ok →
      E[Γ.map pre.sigs] ⊢ a.map pre.sigs ≡ b.map pre.sigs : A.map pre.sigs →
      ValidEq E (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs)) :
    (model ℓ pre).holds he :=
  fun hΓ => h hΓ (he.map pre)

set_option linter.longDeclaration false in
theorem soundness (hE : EnvWF E) (h₀ : EnvWF E₀) (hp : ValidPrefix ℓ pre) :
    (model ℓ pre).Sound := by
  intro _ _ _ _ _ he
  change (model ℓ pre).holds he
  induction he using Defeq.rec (motive_2 := @Interpretation.holdsChoice _ _ _ (model ℓ pre)) with
  | var =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, .var _, .var _⟩
  | symm _ ih =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (ih hΓ).right, (ih hΓ).left⟩
  | trans _ _ ih₁ ih₂ =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (ih₁ hΓ).left, (ih₂ hΓ).right⟩
  | sortDF =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, .sort _, .sort _⟩
  | @constDF _ _ kind Γ η ls _ _ ht =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have ht := (ht hΓ).left
    by_cases h : kind = .def
    · subst kind
      have hv := hp.value h₀ η ls
      have hc := hv.wkClosed.delta (ht.typed hE hΓ) (hv.typed hE .nil).wkClosed
      exact ⟨hd, hc, hc⟩
    have hc : E[Γ.map pre.sigs] ⊨ .const (η.map pre.sigs) ls :
        (E.get (η.map pre.sigs)).constType{ls}.wkClosed := by
      refine ⟨fun w => ?_⟩
      have ht := (ht.subst w).reducible hE w.target
      simp only [Expr.wkClosed_subst] at ht ⊢
      have ⟨_, hn⟩ := ht.normalises
      exact ht.reflect hE w.target (.const h ⟨_, hn.typed⟩)
    exact ⟨hd, hc, hc⟩
  | @indDF _ _ _ a₁ a₂ s is₁ is₂ hη hl _ _ _ ip ia ii =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have hb := hp.block h₀ a₁.head
    have ⟨ha₁, ha₂⟩ := ValidEq.indArgs (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs)
      hE hΓ hb (congrArg (Head.map pre.sigs) hη) hl (fun p => ip p hΓ) ia
    have ⟨_, _, hi, _, _, _, _⟩ := hb
    have ⟨_, hi₂⟩ := ValidEq.args (is₁ := Subst.map pre.sigs is₁) (is₂ := Subst.map pre.sigs is₂)
      (ps₁ := a₁.params.map pre.sigs) (ps₂ := a₂.params.map pre.sigs) hE
      (hi a₁.levels s) (fun p => ip p hΓ) (fun i => ii i hΓ)
    exact .of_valid hE hd
      (.ind (a := a₁.map pre.sigs) hE ha₁.block ha₁.params ha₁.inputs (fun i => (ii i hΓ).left))
      (.ind (a := a₂.map pre.sigs) hE ha₂.block ha₂.params ha₂.inputs (fun i => by
        rw [hη, hl] at hi₂
        exact hi₂ i))
  | @ctorDF _ _ _ a₁ a₂ s c _ _ _ _ _ _ hη hl _ _ _ _ _ _ _ ip ia jf jg jt ju =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have ⟨ha₁, ha₂⟩ := ValidEq.indArgs (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs)
      hE hΓ (hp.block h₀ a₁.head) (congrArg (Head.map pre.sigs) hη) hl (fun p => ip p hΓ) ia
    exact .of_valid hE hd
      (.ctor (a := a₁.map pre.sigs) hE ha₁.block ha₁.params ha₁.inputs
        (fun f => (jf f hΓ).left) (fun j => (jg j hΓ).left))
      (.ctor (a := a₂.map pre.sigs) hE ha₂.block ha₂.params ha₂.inputs
        (fun f => (jf f hΓ).conv hE (jt f hΓ)) (fun j => (jg j hΓ).conv hE (ju j hΓ)))
  | @projDF _ _ _ a₁ a₂ s _ f _ _ _ h hη hl _ _ _ _ ip ia im it =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have ⟨ha₁, ha₂⟩ := ValidEq.indArgs (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs)
      hE hΓ (hp.block h₀ a₁.head) (congrArg (Head.map pre.sigs) hη) hl (fun p => ip p hΓ) ia
    have hm₂ := Defeq.defeqDF
      (Defeq.indDF (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) (s := s)
        (is₁ := h.indices) (is₂ := h.indices) (congrArg (Head.map pre.sigs) hη) hl
        (fun p => (ip p hΓ).defeq) (fun i => (ia i (ha₁.inputCtx hΓ i)).defeq)
        h.no_indices.elim) (im hΓ).defeq.right
    have hT := Valid.ind (a := a₂.map pre.sigs) (s := s) (is := h.indices) hE
      ha₂.block ha₂.params ha₂.inputs h.no_indices.elim
    exact .of_valid hE hd
      (.projection hE ha₁.block ha₁.params ha₁.inputs h f (im hΓ).left (it hΓ).left)
      (.projection hE ha₂.block ha₂.params ha₂.inputs h f ((im hΓ).right.conv hE hT hm₂) (it hΓ).right)
  | projCtor _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (il hΓ).left, (ir hΓ).left⟩
  | @recrDF _ Γ ι F₁ F₂ s is₁ is₂ _ _ hη hl _ _ hv _ _ hu hr _ _ eq _ _ _ ip ha hP hs im ic hq ii ix =>
    refine validate _ fun hΓ hd => ?_
    have eq' t c j := (eq t c j).map pre
    map_rule pre, model
    have hb := hp.block h₀ F₁.args.head
    have hr := pre.allowed hr
    let Γ := Γ.map pre.sigs
    let F₁ := F₁.map pre.sigs
    let F₂ := F₂.map pre.sigs
    have hη : F₁.args.head = F₂.args.head := congrArg (Head.map pre.sigs) hη
    have hl : F₁.args.levels = F₂.args.levels := hl
    let is₁ := Subst.map pre.sigs is₁
    let is₂ := Subst.map pre.sigs is₂
    have hp := fun p => ip p hΓ
    have hm := fun t => im t hΓ
    have hc := fun t c => ic t c hΓ
    have hi := fun i => ii i hΓ
    have hx := ix hΓ
    have hΓ' := (hΓ.identity hE).target
    have ⟨_, _, _, _, hr₂, hm₂, hc₂, _, _, hx₂⟩ := Defeq.recr_typed (F := F₂) hE hΓ' hd.right
    have ⟨hA₁, hA₂⟩ := ValidEq.indArgs (a₁ := F₁.args) (a₂ := F₂.args) hE hΓ hb hη hl hp ha
    have hΞ (i : Fin ι.nnestables) :
        E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
          (F₁.args.inputs i)] ⊨ ok :=
      .snoc (hA₁.inputCtx hΓ i) ⟨_, hA₁.inputs i⟩
    have ep p := (hp p).defeq
    have ea i := (ha i (hA₁.inputCtx hΓ i)).defeq
    have hsec₂ := ValidEq.sections (F₁ := F₁) (F₂ := F₂) hE hΓ hA₁ ⟨hη, hl, ep, ea⟩ hv
      (fun i => hP i (hΞ i)) (fun i => hs i (hΞ i))
    have ⟨hF₁, hF₂⟩ := ValidEliminator.of_rel (F₁ := F₁) (F₂ := F₂) hE hΓ hΓ (.id hΓ') hA₁ hA₂
      (fun i => (hP i (hΞ i)).left) (fun i => (hsec₂ i).1) hr hr₂ hm hm₂ hc hc₂
      fun t c j => ValidChoice.of_rel (F₁ := F₁) (F₂ := F₂) hE hΓ' ⟨hη, hl, ep, ea⟩
        (fun i => ⟨ea i, congrFun hv i, (hP i (hΞ i)).defeq⟩) hu (fun t => (hm t).defeq)
        eq' t c j (hq t c j)
    have ⟨_, _, ht, _, _, _, _⟩ := hb
    have hi₂ := (ValidEq.args (is₁ := is₁) (is₂ := is₂) (ps₁ := F₁.args.params)
      (ps₂ := F₂.args.params) hE (ht F₁.args.levels s) hp hi).2
    have hi₂' (i) : E[Γ] ⊨ is₂ i :
        (E.get F₂.args.head).block.indexType F₂.args.levels s F₂.args.params is₂ i := by
      rw [← hη, ← hl]
      exact hi₂ i
    have hT := Valid.ind (a := F₂.args) hE hA₂.block hA₂.params hA₂.inputs hi₂'
    exact ValidEq.of_valid hE hd
      (Valid.recr hE hΓ hF₁ (fun i => (hs i (hΞ i)).left) (fun i => (hi i).left) hx.left)
      (Valid.recr hE hΓ hF₂ (fun i => (hsec₂ i).2) hi₂' (hx.right.conv hE hT hx₂))
  | appDF _ _ _ _ _ id ic iff ia =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have h := (id hΓ).left
    have hc := (ic (.snoc hΓ ⟨_, h⟩)).left
    exact .of_valid hE hd (.app hE h hc (iff hΓ).left (ia hΓ).left)
      (.app hE h hc (iff hΓ).right (ia hΓ).right)
  | lamDF _ _ _ _ _ id ic₁ ic₂ ie₁ ie₂ =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have h₁ := hΓ.snoc ⟨_, (id hΓ).left⟩
    have h₂ := hΓ.snoc ⟨_, (id hΓ).right⟩
    exact .of_valid hE hd (.lam hE (id hΓ).left (ic₁ h₁).left (ie₁ h₁).left)
      (.lam hE (id hΓ).right (ic₂ h₂).left (ie₂ h₂).right)
  | forallEDF _ _ _ id ic₁ ic₂ =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have h := id hΓ
    exact ⟨hd, .forallE hE h.left (ic₁ (hΓ.snoc ⟨_, h.left⟩)).left,
      .forallE hE h.right (ic₂ (hΓ.snoc ⟨_, h.right⟩)).right⟩
  | defeqDF _ _ it ia =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (ia hΓ).left.conv hE (it hΓ).right hd.left, (ia hΓ).right.conv hE (it hΓ).right hd.right⟩
  | beta _ _ _ _ _ _ id ic ie ia _ ih =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have h := (id hΓ).left
    have hΔ := hΓ.snoc ⟨_, h⟩
    have hc := (ic hΔ).left
    exact ⟨hd, .app hE h hc (.lam hE h hc (ie hΔ).left) (ia hΓ).left, (ih hΓ).left⟩
  | zeta _ _ _ _ _ _ _ ih =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    refine ⟨hd, (ih hΓ).left.expand hd ?_, (ih hΓ).left⟩
    intro m Δ σ
    rw [Expr.inst_subst]
    exact .zeta
  | @eta _ _ _ _ _ _ C _ _ _ _ _ id ic _ _ ih =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have ha := (id hΓ).left
    have hc := (ic (.snoc hΓ ⟨_, ha⟩)).left
    have hf := (ih hΓ).left
    refine ⟨hd, ha.lam hE hc ?_, hf⟩
    constructor
    intro m Δ σ w
    rw [← Subst.extend_wk_comp σ] at w ⊢
    have ⟨w', hx⟩ := w.of_snoc
    have ht := hc.subst w
    rw [← Expr.inst_subst_lift _ (C.map pre.sigs)] at ht
    simpa [Expr.wk_subst] using
      Computable.app hE w.target ((ha.forallE hE hc).subst w') ht (hf.subst w') hx
  | etaStruct _ _ _ _ _ _ _ ia ib =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (ib hΓ).left, (ia hΓ).left⟩
  | proofIrrel _ _ _ _ ia ib =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (ia hΓ).left, (ib hΓ).left⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ia ib =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (ia hΓ).left, (ib hΓ).left⟩
  | quotDF _ _ iα ir =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have hα := iα hΓ
    have hr := ir hΓ
    exact ⟨hd, .quot hE hα.left hr.left, .quot hE hα.right (hr.rel hE hα)⟩
  | quotMkDF _ _ _ iα ir ia =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have hα := iα hΓ
    have hr := ir hΓ
    have ha := ia hΓ
    exact .of_valid hE hd (.quotMk hE hα.left hr.left ha.left)
      (.quotMk hE hα.right (hr.rel hE hα) (ha.conv hE hα))
  | @quotLiftDF _ _ η _ v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iα ir iβ iff ih ia =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    have hD := hp.block h₀ (E₀.get η).eqHead
    rw [← Entry.eqHead_map, ← Env.get_map pre] at hD
    have hα := iα hΓ
    have hr := ir hΓ
    have hβ := iβ hΓ
    have hf := iff hΓ
    have he := hE.eqBlock (η.map pre.sigs)
    have hr' := hr.rel hE hα
    have hf' := hf.rightAt hE (hα.right.forallE hE (hβ.right.wk _))
      (.forallEDF hα.defeq (hβ.defeq.wk _) (hβ.defeq.wk _))
    have ht := Valid.compatType hE he hD hα.right hr' hβ.right hf'
    refine .of_valid hE hd (.quotLift hE hα.left hr.left hβ.left hf.left (ih hΓ).left (ia hΓ).left)
      (.quotLift hE hα.right hr' hβ.right hf' ?_ ?_)
    · exact (ih hΓ).rightAt hE ht (Quot.compatType_congr he hα.defeq hr.defeq hβ.defeq hf.defeq)
    exact (ia hΓ).rightAt hE (hα.right.quot hE hr') (.quotDF hα.defeq hr.defeq)
  | quotIndDF _ _ _ _ _ _ _ _ _ _ _ it =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, .of_proof hE hd.left (it hΓ).left, .of_proof hE hd.right (it hΓ).left⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ik =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, (il hΓ).left, (ik hΓ).left⟩
  | delta _ _ it ih =>
    refine validate _ fun hΓ hd => ?_
    map_rule pre, model
    exact ⟨hd, .delta (it hΓ).defeq (ih hΓ).defeq (ih hΓ).left, (ih hΓ).left⟩
  | skip => exact .skip
  | pi _ ih =>
    map_rule pre, model
    exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ie im ic iq =>
    map_rule pre, model
    exact .nested ie (pre.allowed hr) im ic iq

variable {Γ : Ctx ζ ℓ 0 n} {a A : Expr ζ ℓ n}

theorem validity (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a : A) :
    E[Γ] ⊨ a : A := by
  suffices Interpretation.Prefix (Valid E) Env.Prefix.refl by
    simpa using this.valid hΓ he
  apply Interpretation.Prefix.of_earlier hE
  intro ζ₀ E₀ pre h₀ hp
  refine ⟨?_, hp.block h₀⟩
  intro m Θ b B hΘ hb
  have hs := soundness hE h₀ hp
  refine (hs.term hb ?_).left
  unfold ValidCtx Ctx.map
  refine Tele.Forall.map _ ?_ hΘ
  exact fun _ ih ⟨u, ht⟩ => ⟨u, (hs.term ht ih).left⟩

theorem fundamental (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊩ a : A := by
  have hv : E[Γ] ⊨ ok := Tele.Forall.mono (fun hΓ ⟨u, ht⟩ => ⟨u, validity hE hΓ ht⟩) hΓ
  simpa using (validity hE hΓ ha).subst (hv.identity hE)

theorem normalisation (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    ∃ x, E[Γ] ⊢ a ⇓ x : A :=
  (fundamental hE hΓ ha).reify hE hΓ

end Normalisation

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ n}

theorem Defeq.normalises (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A) :
    ∃! x, E[Γ] ⊢ a ⇓ x : A ∧ E[Γ] ⊢ b ⇓ x : A := by
  have ⟨_, ha⟩ := normalisation hE hΓ he.left
  have ⟨_, hb⟩ := normalisation hE hΓ he.right
  obtain rfl := ha.eq_of_defeq hE hΓ he hb
  exact ⟨_, ⟨ha, hb⟩, fun _ h => h.1.unique ha⟩

theorem Normalisation.shape {B : Expr ζ ℓ n} {x : Nf E ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hw : E[Γ] ⊢ A whnf)
    (he : E[Γ] ⊢ A ≡ B typ) (hb : E[Γ] ⊢ B ⇓ x : .sort u) :
    E[Γ] ⊢ A ⇓ᵥ x : .sort u := by
  have ⟨_, hb', ha⟩ := ((he.symm.sortEq hE hΓ hb.typed).normalises hE hΓ).exists
  obtain rfl := hb'.unique hb
  exact ha.canonical_type hw

end Metalean
