/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.FieldFamily
public import Metalean.Injectivity.Formation
public import Metalean.Injectivity.Input

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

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

def PreservesFormation (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι) : Prop :=
  ∀ {m} {Γ : Ctx ζ ℓ 0 m} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m},
  (E.get a₁.head).block = I → a₁.head = a₂.head → a₁.levels = a₂.levels →
  (∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
    ((E.get a₁.head).block.paramType a₁.levels a₁.params p)) →
  (∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
    (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels})) →
  (∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
    ((E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i)) →
  Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (E.get a₁.head).block.level{a₁.levels})

private theorem FieldJudgment.typeOf (hE : EnvWF E) (h : FieldJudgment E Δ I ls Θ ps fd)
    (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hI : (E.get a₁.head).block = I) (hl₁ : a₁.levels = ls)
    (hp₁ : ps.comp ψ₁ = a₁.params) (hp₂ : ps.comp ψ₂ = a₂.params)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hψ : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hd : ¬ d.Nonrecursive → PreservesFormation E Δ I) :
    Judgment E Δ Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) (.sort (fd.level E I ls)) := by
  induction h using FieldJudgment.rec
    (motive_1 := fun I _ => PreservesFormation E Δ I) generalizing m with
  | @intro ι I jp ja ji jt jo jr jf ih =>
    intro m Γ a₁ a₂ s is₁ is₂ hI hη hl hp ha hi
    subst I
    have j := Block.intro jp ja ji jt jo jr jf
    apply Judgment.ind_of_fields hE hη hl hp ha hi
    intro σ τ ρ w c f hn
    have hw := ((hE.entryWF a₁.head).block.ctors s c).ordinaryTele a₁.levels
    have hs := ((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp
    have hΞ := ((hE.entryWF a₁.head).block.ctors s c).ordinaryFieldTele (fun p => (hp p).eq.left)
    have hv := Judgment.liftN hw hs
    rw [← Ctx.instL_append] at hv
    have hb := ih a₁.levels f
      j (jo _ _ _) (hΞ.appendCtxWF w.left.source) rfl rfl (by simp; rfl) (by simp; rfl)
      hη hl (Judgment.params_wkN hp)
      (Judgment.inputs_wkN hE w.left.source (fun p => (hp p).eq.left) ha)
      hv (fun e => False.elim (e hn))
    exact j.fieldFamily_agrees hη hl hp c f
      (by simpa [IndArgs.recField, ← hη, ← hl] using hb) w
  | const ht => exact ht.substitution_congr hΘ hψ
  | @pi ι I ls k Θ ps d t u b ht _ ih =>
    have jt := ht.substitution_congr hΘ hψ
    have hw : TeleWF E (fun _ => True) Θ (.snoc .nil t) := .snoc .nil ⟨u, trivial, ht.eq⟩
    have jb := ih
      j (.snoc hΘ ⟨u, ht⟩) (.snoc hΓ ⟨u, jt.eq.left⟩) hI hl₁
      (Subst.comp_wkN_liftN hp₁) (Subst.comp_wkN_liftN hp₂)
      hη hl (Judgment.params_wkN (Ξ := .snoc .nil (t.subst ψ₁)) hp)
      (Judgment.inputs_wkN (Ξ := .snoc .nil (t.subst ψ₁)) hE hΓ (fun p => (hp p).eq.left) ha)
      (Judgment.liftN hw hψ) (fun hn => hd fun | .pi hb => hn hb)
    exact jt.pi jb (jt.eq.snocConv jb.eq)
  | @leaf ι I ls k Θ ps t is hi =>
    subst I ls
    apply hd (by nofun) rfl hη hl hp ha
    intro i
    simpa [← hp₁, Subst.comp] using (hi i).substitution_congr hΘ hψ
  | @input ι I ls k Θ ps i xs hx =>
    subst I ls
    have ⟨_, ja, _, _, _, _, _⟩ := j
    have hu := (ja a₁.levels i).substN
      (((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr fun p => (hp p).left)
    apply Judgment.input_apply hΓ hu (ha i)
    intro f
    simpa [hp₁] using (hx f).substitution_congr hΘ hψ
  | @nested ι I ls k Θ ps κ fields t η ds args us qs is hB hq _ he hi ib ih =>
    let b (a : IndArgs ζ ℓ m ι) (ψ : Subst ζ ℓ k m) :
        IndArgs ζ ℓ m ⟨κ, fields⟩ := ⟨η, us, qs.comp ψ,
      fun i => ((args i).subst (ψ.liftN _)).type (a.subst (Subst.wkN _))⟩
    have jq p : Judgment E Δ Γ (qs.comp ψ₁ p) (qs.comp ψ₂ p)
        ((E.get η).block.paramType us (qs.comp ψ₁) p) := by
      simpa [Subst.comp] using (hq p).substitution_congr hΘ hψ
    apply ib (a₁ := b a₁ ψ₁) (a₂ := b a₂ ψ₂) rfl rfl rfl jq
    · intro i
      have ⟨_, ja, _, _, _, _, _⟩ := hB
      have hu := (ja us i).substN
        (((E.get η).block.forall_paramSubst _ (Judgment E Δ Θ)).mpr hq)
      have hw := (hE.entryWF η).block.inputTele i (fun p => (hq p).eq)
      let Ξ := (E.get η).block.inputTele us (qs.comp ψ₁) i
      have hv := Judgment.liftN hw hψ
      rw [Inductive.inputTele_subst] at hv
      have hΞ := (hE.entryWF η).block.inputTele i (fun p => (jq p).eq.left)
      have hb := ih i
        j (hu.appendCtx hΘ) (hΞ.appendCtxWF hΓ) hI hl₁
        (Subst.comp_wkN_liftN hp₁) (Subst.comp_wkN_liftN hp₂)
        hη hl (Judgment.params_wkN hp)
        (Judgment.inputs_wkN hE hΓ (fun p => (hp p).eq.left) ha)
        hv (fun hn => hd fun | .nested ha => hn (ha i))
      rw [he i] at hb
      exact hb
    intro i
    simpa [b, Subst.comp] using (hi i).substitution_congr hΘ hψ

namespace Block

variable (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (hΓ : E[Γ] ⊢ ok)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))

include hE j hΓ hη hl hp ha in
private theorem recFieldOf
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields)
    (hd : ¬ (ι.fields s c f).Nonrecursive → PreservesFormation E Δ (E.get a₁.head).block) :
    Judgment E Δ (Γ ++ ((E.get a₁.head).block.ctors s c).ordinaryFieldTele a₁.levels a₁.params)
      ((a₁.recField E s c f).type (a₁.subst (Subst.wkN _)))
      ((a₂.recField E s c f).type (a₂.subst (Subst.wkN _)))
      (.sort ((((E.get a₁.head).block.ctors s c).recursive f).level E
        (E.get a₁.head).block Level.param){a₁.levels}) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hw := ((hE.entryWF a₁.head).block.ctors s c).ordinaryTele a₁.levels
  have hs := ((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp
  have hΞ := ((hE.entryWF a₁.head).block.ctors s c).ordinaryFieldTele (fun p => (hp p).eq.left)
  have hv := Judgment.liftN hw hs
  rw [← Ctx.instL_append] at hv
  have hb := (jr a₁.levels f).typeOf
    hE j (jo _ _ _) (hΞ.appendCtxWF hΓ) rfl rfl (by simp; rfl) (by simp; rfl)
    hη hl (Judgment.params_wkN hp)
    (Judgment.inputs_wkN hE hΓ (fun p => (hp p).eq.left) ha)
    hv hd
  simpa [IndArgs.recField, ← hη, ← hl] using hb

theorem ind (hE : EnvWF E) (j : Block E Δ I) : PreservesFormation E Δ I := by
  intro m Γ a₁ a₂ s is₁ is₂ hI hη hl hp ha hi
  subst I
  apply Judgment.ind_of_fields hE hη hl hp ha hi
  intro σ τ ρ w c f hn
  exact j.fieldFamily_agrees hη hl hp c f
    (j.recFieldOf hE w.left.source hη hl hp ha c f fun e => False.elim (e hn)) w

include hE j hΓ hη hl hp ha

theorem recField
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    Judgment E Δ (Γ ++ ((E.get a₁.head).block.ctors s c).ordinaryFieldTele a₁.levels a₁.params)
      ((a₁.recField E s c f).type (a₁.subst (Subst.wkN _)))
      ((a₂.recField E s c f).type (a₂.subst (Subst.wkN _)))
      (.sort ((((E.get a₁.head).block.ctors s c).recursive f).level E
        (E.get a₁.head).block Level.param){a₁.levels}) :=
  j.recFieldOf hE hΓ hη hl hp ha c f fun _ => j.ind hE

theorem recursiveFieldExpr {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields m}
    (hf : ∀ i, Judgment E Δ Γ (fs₁ i) (fs₂ i)
      (((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ i))
    (f : Fin (ι.ctors s c).nrecFields) :
    let C := (E.get a₁.head).block.ctors s c
    Judgment E Δ Γ (C.recursiveFieldExpr a₁ fs₁ f) (C.recursiveFieldExpr a₂ fs₂ f)
      (.sort ((C.recursive f).level E (E.get a₁.head).block Level.param){a₁.levels}) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hψ := Ctor.forall_ordinarySubst le_rfl hp hf
  have hb := (jr a₁.levels f).typeOf
    hE j (jo _ _ _) hΓ rfl rfl (by simp) (by simp) hη hl hp ha hψ
    (fun _ => j.ind hE)
  simpa [Ctor.recursiveFieldExpr, RecField.instantiatedType, ← hl] using hb

end Block

theorem FieldJudgment.type (hE : EnvWF E) (h : FieldJudgment E Δ I ls Θ ps fd)
    (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hI : (E.get a₁.head).block = I) (hl₁ : a₁.levels = ls)
    (hp₁ : ps.comp ψ₁ = a₁.params) (hp₂ : ps.comp ψ₂ = a₂.params)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hψ : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁)) :
    Judgment E Δ Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) (.sort (fd.level E I ls)) :=
  h.typeOf hE j hΘ hΓ hI hl₁ hp₁ hp₂ hη hl hp ha hψ fun _ => j.ind hE

end Metalean
