/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Elimination

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

private theorem Judgment.const_lifting {A₁ A₂ : Expr ζ ℓ m} {u : Level ℓ}
    (h : Judgment E Δ Γ A₁ A₂ (.sort u)) (hΓ : E[Γ] ⊢ ok) (he : r ≤ fun _ => eval E Δ) :
    LiftingEq E Γ u (.const A₁ u) (.const A₂ u) ∧
      Approximates E Δ r (Γ.snoc A₁) (Lifting.const A₁ u).value (Lifting.const A₂ u).value :=
  ⟨.const h.eq, (Judgment.id (hΓ.snoc ⟨_, h.eq.left⟩) (Fin.last m)).approximates he⟩

theorem FieldJudgment.interpret {k : Nat} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
    {Θ : Ctx ζ ℓ 0 k} {ps : Subst ζ ℓ ι.nparams k} {d : FieldSig ι.toIndArity}
    {fd : RecField ζ ℓ k d} {ψ₁ ψ₂ : Subst ζ ℓ k m} {q₁ q₂ : FieldElim ζ ℓ m d}
    (h : FieldJudgment E Δ I ls Θ ps fd)
    (hrec : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hI : (E.get F₁.args.head).block = I) (hl₁ : F₁.args.levels = ls)
    (hp₁ : ps.comp ψ₁ = F₁.args.params) (hp₂ : ps.comp ψ₂ = F₂.args.params)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (hψ : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hd : FieldElim.Rel E (fun {_} => Judgment E Δ) Γ F₁ F₂ (fd.subst ψ₁) (fd.subst ψ₂) q₁ q₂) :
    let b₁ := (fd.subst ψ₁).interpret E F₁ q₁
    let b₂ := (fd.subst ψ₂).interpret E F₂ q₂
    Judgment E Δ Γ b₁.type b₂.type (.sort (fd.level E I ls)) ∧
      LiftingEq E Γ (fd.level E I ls) b₁ b₂ ∧
      Approximates E Δ r (Γ.snoc b₁.type) b₁.value b₂.value := by
  have hfd := h
  induction h using FieldJudgment.rec (motive_1 := fun _ _ => True)
    (intro := by intros; trivial) generalizing m with
    (
      have ht := hfd.type hE j hΘ hΓ hI hl₁ hp₁ hp₂ hF.head hF.levels hF.params hF.inputs hψ
      cases hd
      case skip =>
        simpa [RecField.skip, ← hF.head, ← hF.levels, hI, hl₁] using! And.intro ht (ht.const_lifting hΓ he))
  | @pi ι I ls k Θ ps d t u b jt hb ih =>
    case pi hd =>
      let Ξ : Ctx ζ ℓ m (m + 1) := .snoc .nil (t.subst ψ₁)
      have hw : TeleWF E (fun _ => True) Θ (.snoc .nil t) := .snoc .nil ⟨_, trivial, jt.eq⟩
      have jt' := jt.substitution_congr hΘ hψ
      have ⟨jb, eb, ab⟩ := ih (F₁ := F₁.subst Subst.wk) (F₂ := F₂.subst Subst.wk)
        j (.snoc hΘ ⟨_, jt⟩) (.snoc hΓ ⟨_, jt'.eq.left⟩) hI hl₁
        (Subst.comp_wkN_liftN hp₁) (Subst.comp_wkN_liftN hp₂)
        (hF.wkN hE hΓ Ξ) (Judgment.liftN hw hψ) hd hb
      exact ⟨by simpa using! ht, .pi hΓ jt'.eq eb, .pi hstep he hΓ jt' jb.left ab⟩
  | @leaf ι I ls k Θ ps t is hi =>
    subst I ls
    exact ⟨ht, hrec.ofEliminator (s := t) (is₁ := is.comp ψ₁) (is₂ := is.comp ψ₂)
      hE hΓ j hF fun i => by
        simpa [← hp₁, Subst.comp] using (hi i).substitution_congr hΘ hψ⟩
  | @input ι I ls k Θ ps i xs hx =>
    subst I ls
    have ⟨_, ja, _, _, _, _, _⟩ := j
    have hΞ := (ja F₁.args.levels i).substN (ψ := F₁.args.params)
      (((E.get F₁.args.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr fun p => (hF.params p).left)
    have hj f : Judgment E Δ Γ (xs.comp ψ₁ f) (xs.comp ψ₂ f)
        ((E.get F₁.args.head).block.inputType F₁.args.levels F₁.args.params i (xs.comp ψ₁) f) := by
      simpa [hp₁] using (hx f).substitution_congr hΘ hψ
    exact ⟨ht, (LiftingEq.input (xs₁ := xs.comp ψ₁) (xs₂ := xs.comp ψ₂) hE hΓ
      (fun p => (hF.params p).eq.left) (hF.liftings i).toPredicateEq (fun f => (hj f).eq)).2
      (hF.sections i),
      Approximates.input (Ξ := (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
        (xs₁ := xs.comp ψ₁) (xs₂ := xs.comp ψ₂) hΓ hΞ (hF.inputs i).left (hF.approx i)
        fun f => by simpa using hj f⟩
  | @nested ι I ls k Θ ps κ fields t η ds args us qs is hB jq hj heq hi _ ih =>
    case nested u ms₁ ms₂ mins₁ mins₂ qs₁ qs₂ es₁ es₂ hr' hm' hc' hd hq' =>
      have jp p : Judgment E Δ Γ (qs.comp ψ₁ p) (qs.comp ψ₂ p)
          ((E.get η).block.paramType us (qs.comp ψ₁) p) := by
        simpa [Subst.comp] using (jq p).substitution_congr hΘ hψ
      have ⟨_, ja, _, _, _, _, _⟩ := hB
      have hargs (i : Fin κ.nnestables) := by
        have hinput := (ja us i).substN (ψ := qs)
          (((E.get η).block.forall_paramSubst _ (Judgment E Δ Θ)).mpr jq)
        have hw := (hE.entryWF η).block.inputTele i (fun p => (jq p).eq)
        have hv' := Judgment.liftN hw hψ
        rw [Inductive.inputTele_subst] at hv'
        let Ξ := (E.get η).block.inputTele us (qs.comp ψ₁) i
        have hΞ := (hE.entryWF η).block.inputTele i (fun p => (jp p).eq.left)
        exact ih i (F₁ := F₁.subst (Subst.wkN _)) (F₂ := F₂.subst (Subst.wkN _))
          j (hinput.appendCtx hΘ) (hΞ.appendCtxWF hΓ) hI hl₁
          (Subst.comp_wkN_liftN hp₁) (Subst.comp_wkN_liftN hp₂)
          (hF.wkN hE hΓ Ξ) hv' (hd i) (hj i)
      let G₁ := Eliminator.ofLiftings η us (qs.comp ψ₁)
        (fun i => ((args i).subst (ψ₁.liftN _)).interpret E
          (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, mins₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings η us (qs.comp ψ₂)
        (fun i => ((args i).subst (ψ₂.liftN _)).interpret E
          (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, mins₂, qs₂⟩
      have hv := hrec.ofEliminator (F₁ := G₁) (F₂ := G₂) (s := t)
        (is₁ := is.comp ψ₁) (is₂ := is.comp ψ₂) hE hΓ hB ⟨rfl, rfl, jp,
        (fun i => by
          have hi := (hargs i).1
          rw [heq i] at hi
          exact hi),
        funext (fun i => (hargs i).2.1.level), (fun i => (hargs i).2.1.predicate),
        (fun i => (hargs i).2.1.value), (fun i => (hargs i).2.2), rfl, hr', hm', hc', hq'⟩ fun i => by
          simpa [G₁, Eliminator.ofLiftings, Subst.comp] using! (hi i).substitution_congr hΘ hψ
      exact ⟨by simpa using! ht, hv⟩

theorem PreservesElimination.field
    (h : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :
    let I := (E.get F₁.args.head).block
    let C := I.ctors s c
    let Ξ := Γ ++ C.ordinaryFieldTele F₁.args.levels F₁.args.params
    LiftingEq E Ξ ((C.recursive f).level E I Level.param){F₁.args.levels}
      (F₁.field E s c f) (F₂.field E s c f) ∧
    Approximates E Δ r (Ξ.snoc (F₁.field E s c f).type)
      (F₁.field E s c f).value (F₂.field E s c f).value := by
  let I := (E.get F₁.args.head).block
  let C := I.ctors s c
  let Ξ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let G₁ := F₁.subst (Subst.wkN (ι.ctors s c).nfields)
  let G₂ := F₂.subst (Subst.wkN (ι.ctors s c).nfields)
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  have hΞ := hC.ordinaryFieldTele (fun p => (hF.params p).eq.left)
  have hΩ := hC.ordinaryTele F₁.args.levels
  have hψ := Judgment.liftN hΩ ((I.forall_paramSubst _ (Judgment E Δ Γ)).mpr hF.params)
  rw [← Ctx.instL_append] at hψ
  have hq' := hF.choices s c f
  simp only [Eliminator.field, IndArgs.recField, ← hF.head, ← hF.levels] at hq' ⊢
  simpa using! ((jr F₁.args.levels f).interpret (F₁ := G₁) (F₂ := G₂)
    h hstep he hE j (jo _ s c) (hΞ.appendCtxWF hΓ) rfl rfl
    (by simp [G₁, Eliminator.subst, IndArgs.subst]) (by simp [G₂, Eliminator.subst, IndArgs.subst])
    (hF.wkN hE hΓ Ξ) hψ hq').2

end Metalean
