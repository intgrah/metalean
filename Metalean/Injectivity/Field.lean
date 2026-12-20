/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.FieldFamily
public import Metalean.Injectivity.Formation

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ} {Θ : Ctx ζ ℓ 0 k}
  {ps : Subst ζ ℓ ι.nparams k} {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ k d}
  {ψ₁ ψ₂ : Subst ζ ℓ k m}

theorem Judgment.params_wkN {Ξ : Ctx ζ ℓ m (m + k)}
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (p : Fin ι.nparams) :
    let b₁ := a₁.subst (Subst.wkN k)
    let b₂ := a₂.subst (Subst.wkN k)
    Judgment E Δ (Γ ++ Ξ) (b₁.params p) (b₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels b₁.params p) := by
  have j := (hp p).wkN (Ξ := Ξ)
  simp only [Expr.wkN_eq_subst, Inductive.paramType_subst] at j
  exact j

theorem IndArgsJudgment.wkN (h : IndArgsJudgment E Δ Γ a₁ a₂)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (Ξ : Ctx ζ ℓ m (m + k)) :
    IndArgsJudgment E Δ (Γ ++ Ξ) (a₁.subst (Subst.wkN k)) (a₂.subst (Subst.wkN k)) :=
  ⟨h.head, h.levels, Judgment.params_wkN h.params,
    Judgment.inputs_wkN hE hΓ (fun p => (h.params p).eq.left) h.inputs⟩

structure FieldInstantiation (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level ℓ) (Θ : Ctx ζ ℓ 0 k) (ps : Subst ζ ℓ ι.nparams k)
    (Γ : Ctx ζ ℓ 0 m) (a₁ a₂ : IndArgs ζ ℓ m ι) (ψ₁ ψ₂ : Subst ζ ℓ k m) : Prop where
  block : (E.get a₁.head).block = I
  levels : a₁.levels = ls
  params₁ : ps.comp ψ₁ = a₁.params
  params₂ : ps.comp ψ₂ = a₂.params
  subst : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁)

theorem FieldInstantiation.liftN {p : Nat} {Ξ : Ctx ζ ℓ k (k + p)}
    (h : FieldInstantiation E Δ I ls Θ ps Γ a₁ a₂ ψ₁ ψ₂) (hw : TeleWF E (fun _ => True) Θ Ξ) :
    FieldInstantiation E Δ I ls (Θ ++ Ξ) (ps.comp (Subst.wkN p)) (Γ ++ Ξ.substN ψ₁ p)
      (a₁.subst (Subst.wkN p)) (a₂.subst (Subst.wkN p)) (ψ₁.liftN p) (ψ₂.liftN p) :=
  ⟨h.block, h.levels, Subst.comp_wkN_liftN h.params₁, Subst.comp_wkN_liftN h.params₂,
    Judgment.liftN hw h.subst⟩

def PreservesFormation (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι) : Prop :=
  ∀ {m} {Γ : Ctx ζ ℓ 0 m} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m},
  (E.get a₁.head).block = I →
  IndArgsJudgment E Δ Γ a₁ a₂ →
  (∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
    ((E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i)) →
  Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (E.get a₁.head).block.level{a₁.levels})

private def PreservesFormationApprox (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n) : Prop :=
  ∀ {ι m} {Γ : Ctx ζ ℓ 0 m} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m},
  E[Γ] ⊢ ok → Block E Δ (E.get a₁.head).block → a₁.head = a₂.head → a₁.levels = a₂.levels →
  (∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
    ((E.get a₁.head).block.paramType a₁.levels a₁.params p)) →
  (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
    a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
  (∀ i, Approximates E Δ r (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
    (a₁.inputs i) (a₂.inputs i)) →
  (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i) →
  Approximates E Δ r Γ (a₁.ind s is₁) (a₂.ind s is₂)

private theorem Approximates.inputs_wkN {r : Evaluation ζ ℓ n} {Ξ : Ctx ζ ℓ m (m + k)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, Approximates E Δ r (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i)) (i : Fin ι.nnestables) :
    let b₁ := a₁.subst (Subst.wkN k)
    let b₂ := a₂.subst (Subst.wkN k)
    Approximates E Δ r ((Γ ++ Ξ) ++ (E.get a₁.head).block.inputTele a₁.levels b₁.params i)
      (b₁.inputs i) (b₂.inputs i) := by
  intro b₁ b₂
  have hΘ := (hE.entryWF a₁.head).block.inputTele i hp
  have h := (ha i).substitution_eq (hΘ.appendCtxWF hΓ) (Judgment.liftN hΘ (Judgment.var_wkN hΓ Ξ))
  simpa [b₁, b₂] using h

private theorem FieldJudgment.approximates_type {r : Evaluation ζ ℓ n}
    (hE : EnvWF E) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hF : PreservesFormationApprox E Δ r) (h : FieldJudgment E Δ I ls Θ ps fd)
    (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hσ : FieldInstantiation E Δ I ls Θ ps Γ a₁ a₂ ψ₁ ψ₂)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (ha' : ∀ i, Approximates E Δ r (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i)) :
    (E[Γ] ⊢ (fd.subst ψ₁).type a₁ ≡ (fd.subst ψ₂).type a₂ : .sort (fd.level E I ls)) ∧
    Approximates E Δ r Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) := by
  induction h using FieldJudgment.rec (motive_1 := fun _ _ => True) generalizing m with
  | intro => trivial
  | const ht =>
    have h := ht.substitution_congr hΘ hσ.subst
    exact ⟨h.eq, h.approximates he⟩
  | @pi ι I ls k Θ ps d t u b ht _ ih =>
    have jt := ht.substitution_congr hΘ hσ.subst
    have hw : TeleWF E (fun _ => True) Θ (.snoc .nil t) := .snoc .nil ⟨u, trivial, ht.eq⟩
    have ⟨hb, hb'⟩ := ih j (.snoc hΘ ⟨u, ht⟩) (.snoc hΓ ⟨u, jt.eq.left⟩) (hσ.liftN hw)
      hη hl (Judgment.params_wkN (Ξ := .snoc .nil (t.subst ψ₁)) hp)
      (Defeq.inputs_wkN (Θ := .snoc .nil (t.subst ψ₁)) ha)
      (Approximates.inputs_wkN (Ξ := .snoc .nil (t.subst ψ₁)) hE hΓ (fun p => (hp p).eq.left) ha')
    exact ⟨.forallEDF jt.eq hb (jt.eq.snocConv hb), .forallE hr he jt hb hb'⟩
  | @leaf ι I ls k Θ ps t is hi =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    have hi' i : E[Γ] ⊢ is.comp ψ₁ i ≡ is.comp ψ₂ i :
        (E.get a₁.head).block.indexType a₁.levels t a₁.params (is.comp ψ₁) i := by
      simpa [← hp₁] using ((hi i).substitution_congr hΘ hψ).eq
    exact ⟨.indDF hη hl (fun p => (hp p).eq) ha hi', hF hΓ j hη hl hp ha ha' hi'⟩
  | @input ι I ls k Θ ps i xs hx =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    have ⟨_, ja, _, _, _, _, _⟩ := j
    have hu := (ja a₁.levels i).substN
      (((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr fun p => (hp p).left)
    have hx' q : Judgment E Δ Γ (xs.comp ψ₁ q) (xs.comp ψ₂ q)
        ((E.get a₁.head).block.inputType a₁.levels a₁.params i (xs.comp ψ₁) q) := by
      simpa [hp₁] using (hx q).substitution_congr hΘ hψ
    exact ⟨Defeq.input_apply hE (.id hΓ) (fun p => (hp p).eq.left) (ha i) (fun q => (hx' q).eq),
      .input_apply hΓ hu (ha' i) hx'⟩
  | @nested ι I ls k Θ ps κ fields t η ds args us qs is hB hq _ he' hi _ ih =>
    let b (a : IndArgs ζ ℓ m ι) (ψ : Subst ζ ℓ k m) :
        IndArgs ζ ℓ m ⟨κ, fields⟩ := ⟨η, us, qs.comp ψ,
      fun i => ((args i).subst (ψ.liftN _)).type (a.subst (Subst.wkN _))⟩
    have jq p : Judgment E Δ Γ (qs.comp ψ₁ p) (qs.comp ψ₂ p)
        ((E.get η).block.paramType us (qs.comp ψ₁) p) := by
      simpa using (hq p).substitution_congr hΘ hσ.subst
    have ja i :
        (E[Γ ++ (E.get η).block.inputTele us (qs.comp ψ₁) i] ⊢
          (b a₁ ψ₁).inputs i ≡ (b a₂ ψ₂).inputs i : .sort ((E.get η).block.inputLevels i){us}) ∧
        Approximates E Δ r (Γ ++ (E.get η).block.inputTele us (qs.comp ψ₁) i)
          ((b a₁ ψ₁).inputs i) ((b a₂ ψ₂).inputs i) := by
      have ⟨_, ji, _, _, _, _, _⟩ := hB
      have hu := (ji us i).substN (((E.get η).block.forall_paramSubst _ (Judgment E Δ Θ)).mpr hq)
      have hw := (hE.entryWF η).block.inputTele i (fun p => (hq p).eq)
      have hv := hσ.liftN hw
      rw [Inductive.inputTele_subst] at hv
      have hΞ := (hE.entryWF η).block.inputTele i (fun p => (jq p).eq.left)
      have hb := ih i j (hu.appendCtx hΘ) (hΞ.appendCtxWF hΓ) hv
        hη hl (Judgment.params_wkN hp) (Defeq.inputs_wkN ha)
        (Approximates.inputs_wkN hE hΓ (fun p => (hp p).eq.left) ha')
      rw [he' i] at hb
      exact hb
    have hi' i : E[Γ] ⊢ is.comp ψ₁ i ≡ is.comp ψ₂ i :
        (E.get η).block.indexType us t (qs.comp ψ₁) (is.comp ψ₁) i := by
      simpa using ((hi i).substitution_congr hΘ hσ.subst).eq
    exact ⟨.indDF (a₁ := b a₁ ψ₁) (a₂ := b a₂ ψ₂) rfl rfl
        (fun p => (jq p).eq) (fun i => (ja i).1) hi',
      hF (a₁ := b a₁ ψ₁) (a₂ := b a₂ ψ₂) hΓ hB rfl rfl jq
        (fun i => (ja i).1) (fun i => (ja i).2) hi'⟩

private theorem Block.approximates_fieldFamily {r : Evaluation ζ ℓ n}
    (hE : EnvWF E) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hF : PreservesFormationApprox E Δ r)
    (j : Block E Δ (E.get a₁.head).block) (hΓ : E[Γ] ⊢ ok)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (ha' : ∀ i, Approximates E Δ r (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i))
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    Approximates E Δ r Γ (fieldFamily E a₁ s c f) (fieldFamily E a₂ s c f) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hw := ((hE.entryWF a₁.head).block.ctors s c).ordinaryTele a₁.levels
  have hs := ((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp
  have hΞ := ((hE.entryWF a₁.head).block.ctors s c).ordinaryFieldTele (fun p => (hp p).eq.left)
  have hv := Judgment.liftN hw hs
  rw [← Ctx.instL_append] at hv
  have ⟨_, hb⟩ := (jr a₁.levels f).approximates_type hE hr he hF
    j (jo _ _ _) (hΞ.appendCtxWF hΓ) ⟨rfl, rfl, by simp, by simp, hv⟩
    hη hl (Judgment.params_wkN hp) (Defeq.inputs_wkN ha)
    (Approximates.inputs_wkN hE hΓ (fun p => (hp p).eq.left) ha')
  have h := jo a₁.levels s c
  rw [Ctx.instL_append] at h
  simpa [fieldFamily, IndArgs.recField, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, ← hη, ← hl] using
    h.approximates_lam hr he hs hb

private theorem preservesFormationApprox (hE : EnvWF E) :
    PreservesFormationApprox E Δ (fun _ => eval E Δ) := by
  apply ContinuousHom.leastFix_induction_le (evalStep E Δ) (P := PreservesFormationApprox E Δ)
  · intro ι m Γ a₁ a₂ s is₁ is₂ hΓ j hη hl hp ha ha' hi
    exact ⟨fun _ _ _ _ _ => ⟨bot_le, bot_le⟩⟩
  · intro r hr he hF ι m Γ a₁ a₂ s is₁ is₂ hΓ j hη hl hp ha ha' hi
    exact Approximates.ind_step he hE hη hl hp ha hi
      (j.approximates_fieldFamily hE hr he hF hΓ hη hl hp ha (fun i => (ha' i).mono hr))
  · intro c ih ι m Γ a₁ a₂ s is₁ is₂ hΓ j hη hl hp ha ha' hi
    constructor
    intro k ψ σ ρ τ xs w
    have h i := (ih i hΓ j hη hl hp ha (fun j => (ha' j).mono (le_ωSup c i)) hi).le ψ σ ρ w
    simp only [Pi.ωSup_apply, ContinuousHom.ωSup_def, ContinuousHom.ωSup_apply, ωSup_le_iff]
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem Block.ind (hE : EnvWF E) (j : Block E Δ I) : PreservesFormation E Δ I := by
  intro m Γ a₁ a₂ s is₁ is₂ hI ⟨hη, hl, hp, ha⟩ hi
  subst I
  apply Judgment.ofSort (.indDF hη hl (fun p => (hp p).eq) (fun i => (ha i).eq) (fun i => (hi i).eq))
  · intro σ τ ρ w
    exact (preservesFormationApprox hE w.left.source j hη hl hp (fun i => (ha i).eq)
      (fun i => (ha i).approximates le_rfl) (fun i => (hi i).eq)).agrees w
  · intro σ ρ _ hz
    rw [IndArgs.ind, eval_eq, evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict]
    simp [indArgsName, hz]

theorem FieldJudgment.type (hE : EnvWF E) (h : FieldJudgment E Δ I ls Θ ps fd)
    (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hσ : FieldInstantiation E Δ I ls Θ ps Γ a₁ a₂ ψ₁ ψ₂)
    (ha : IndArgsJudgment E Δ Γ a₁ a₂) :
    Judgment E Δ Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) (.sort (fd.level E I ls)) := by
  induction h using FieldJudgment.rec
    (motive_1 := fun _ _ => True) generalizing m with
  | intro => trivial
  | const ht => exact ht.substitution_congr hΘ hσ.subst
  | @pi ι I ls k Θ ps d t u b ht _ ih =>
    have jt := ht.substitution_congr hΘ hσ.subst
    have hw : TeleWF E (fun _ => True) Θ (.snoc .nil t) := .snoc .nil ⟨u, trivial, ht.eq⟩
    have jb := ih j (.snoc hΘ ⟨u, ht⟩) (.snoc hΓ ⟨u, jt.eq.left⟩)
      (hσ.liftN hw) (ha.wkN hE hΓ (.snoc .nil (t.subst ψ₁)))
    exact jt.pi jb (jt.eq.snocConv jb.eq)
  | @leaf ι I ls k Θ ps t is hi =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    apply j.ind hE rfl ha
    intro i
    simpa [← hp₁] using (hi i).substitution_congr hΘ hψ
  | @input ι I ls k Θ ps i xs hx =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    have ⟨_, ja, _, _, _, _, _⟩ := j
    have hu := (ja a₁.levels i).substN
      (((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr ha.left.params)
    apply Judgment.input_apply hΓ hu (ha.inputs i)
    intro f
    simpa [hp₁] using (hx f).substitution_congr hΘ hψ
  | @nested ι I ls k Θ ps κ fields t η ds args us qs is hB hq _ he hi _ ih =>
    let b (a : IndArgs ζ ℓ m ι) (ψ : Subst ζ ℓ k m) :
        IndArgs ζ ℓ m ⟨κ, fields⟩ := ⟨η, us, qs.comp ψ,
      fun i => ((args i).subst (ψ.liftN _)).type (a.subst (Subst.wkN _))⟩
    have jq p : Judgment E Δ Γ (qs.comp ψ₁ p) (qs.comp ψ₂ p)
        ((E.get η).block.paramType us (qs.comp ψ₁) p) := by
      simpa using (hq p).substitution_congr hΘ hσ.subst
    refine hB.ind hE (a₁ := b a₁ ψ₁) (a₂ := b a₂ ψ₂) rfl ⟨rfl, rfl, jq, ?_⟩ ?_
    · intro i
      have ⟨_, ja, _, _, _, _, _⟩ := hB
      have hu := (ja us i).substN
        (((E.get η).block.forall_paramSubst _ (Judgment E Δ Θ)).mpr hq)
      have hw := (hE.entryWF η).block.inputTele i (fun p => (hq p).eq)
      let Ξ := (E.get η).block.inputTele us (qs.comp ψ₁) i
      have hv := hσ.liftN hw
      rw [Inductive.inputTele_subst] at hv
      have hΞ := (hE.entryWF η).block.inputTele i (fun p => (jq p).eq.left)
      have hb := ih i j (hu.appendCtx hΘ) (hΞ.appendCtxWF hΓ) hv (ha.wkN hE hΓ Ξ)
      rw [he i] at hb
      exact hb
    intro i
    simpa [b] using (hi i).substitution_congr hΘ hσ.subst

namespace Block

variable (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
  (hΓ : E[Γ] ⊢ ok) (ha : IndArgsJudgment E Δ Γ a₁ a₂)

include hE j hΓ ha

theorem recField
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    Judgment E Δ (Γ ++ ((E.get a₁.head).block.ctors s c).ordinaryFieldTele a₁.levels a₁.params)
      ((a₁.recField E s c f).type (a₁.subst (Subst.wkN _)))
      ((a₂.recField E s c f).type (a₂.subst (Subst.wkN _)))
      (.sort ((((E.get a₁.head).block.ctors s c).recursive f).level E
        (E.get a₁.head).block Level.param){a₁.levels}) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hw := ((hE.entryWF a₁.head).block.ctors s c).ordinaryTele a₁.levels
  have hs := ((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr ha.params
  have hΞ := ((hE.entryWF a₁.head).block.ctors s c).ordinaryFieldTele (fun p => (ha.params p).eq.left)
  have hv := Judgment.liftN hw hs
  rw [← Ctx.instL_append] at hv
  have hb := (jr a₁.levels f).type
    hE j (jo _ _ _) (hΞ.appendCtxWF hΓ) ⟨rfl, rfl, by simp, by simp, hv⟩
    (ha.wkN hE hΓ _)
  simpa [IndArgs.recField, ← ha.head, ← ha.levels] using hb

theorem recursiveFieldExpr {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields m}
    (hf : ∀ i, Judgment E Δ Γ (fs₁ i) (fs₂ i)
      (((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ i))
    (f : Fin (ι.ctors s c).nrecFields) :
    letI C := (E.get a₁.head).block.ctors s c
    Judgment E Δ Γ (C.recursiveFieldExpr a₁ fs₁ f) (C.recursiveFieldExpr a₂ fs₂ f)
      (.sort ((C.recursive f).level E (E.get a₁.head).block Level.param){a₁.levels}) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hψ := Ctor.forall_ordinarySubst le_rfl ha.params hf
  have hb := (jr a₁.levels f).type
    hE j (jo _ _ _) hΓ ⟨rfl, rfl, by simp, by simp, hψ⟩ ha
  simpa [Ctor.recursiveFieldExpr, RecField.instantiatedType, ← ha.levels] using hb

end Block

end Metalean
