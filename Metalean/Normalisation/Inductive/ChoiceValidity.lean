/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Choice
public import Metalean.Normalisation.Inductive.FieldSubstitution
public import Metalean.Normalisation.Inductive.Minor
public import Metalean.Normalisation.ValidEq
public import Metalean.Typing.Inductive.Choice

import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ m n} {ι : IndSig}
  {F₁ F₂ : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}
  {fd : RecField ζ ℓ m d} {ps : Subst ζ ℓ ι.nparams m}
  {fd₁ fd₂ : RecField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d}

theorem ValidEliminator.of_rel (hE : EnvWF E)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (w : ValidSubstEq E ((E.get F₁.args.head).block.params){F₁.args.levels} Γ₁ Γ₂
      F₁.args.params F₂.args.params)
    (hA₁ : ValidArgs E Γ₁ F₁.args) (hA₂ : ValidArgs E Γ₂ F₂.args)
    (hP₁ : ∀ i, E[(Γ₁ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)] ⊨ F₁.predicates i : .sort (F₁.predLevels i))
    (hP₂ : ∀ i, E[(Γ₂ ++ (E.get F₂.args.head).block.inputTele F₂.args.levels F₂.args.params i).snoc
      (F₂.args.inputs i)] ⊨ F₂.predicates i : .sort (F₂.predLevels i))
    (hr₁ : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hr₂ : (E.get F₂.args.head).block.RecAllowed E F₂.level)
    (hm : ∀ s, ValidEq E Γ₁ (F₁.motive s) (F₂.motive s) (F₁.motiveType s E))
    (hm₂ : ∀ s, E[Γ₂] ⊢ F₂.motive s : F₂.motiveType s E)
    (hc : ∀ s c, ValidEq E Γ₁ (F₁.minor s c) (F₂.minor s c) (F₁.caseFnType E s c))
    (hc₂ : ∀ s c, E[Γ₂] ⊢ F₂.minor s c : F₂.caseFnType E s c)
    (hq : ∀ s c j,
      let I := (E.get F₁.args.head).block
      let ls := F₁.args.levels
      let C := I.ctors s c
      let Ξ₁ := Γ₁ ++ C.ordinaryFieldTele ls F₁.args.params
      let Ξ₂ := Γ₂ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params
      let G₁ := F₁.subst (Subst.wkN _)
      let G₂ := F₂.subst (Subst.wkN _)
      ValidMotives E Ξ₁ G₁ →
      ValidMotives E Ξ₂ G₂ →
      ValidField E ℓ I ls (I.params ++ C.ordinaryTele){ls} (Subst.wkN _) (C.recursive j){ls} →
      ValidSubstEq E (I.params ++ C.ordinaryTele){ls} Ξ₁ Ξ₂ (F₁.args.params.liftN _) (F₂.args.params.liftN _) →
      ((C.recursive j){ls}).subst (F₂.args.params.liftN _) = F₂.args.recField E s c j →
      ValidChoice E Ξ₁ G₁ (F₁.args.recField E s c j) (F₁.choices s c j) ∧
      ValidChoice E Ξ₂ G₂ (F₂.args.recField E s c j) (F₂.choices s c j)) :
    ValidEliminator E Γ₁ F₁ ∧ ValidEliminator E Γ₂ F₂ := by
  have hM₁ : ValidMotives E Γ₁ F₁ := ⟨hA₁, hP₁, fun s => (hm s).left⟩
  have hM₂ : ValidMotives E Γ₂ F₂ := ⟨hA₂, hP₂, fun s => by
    have ⟨_, ht⟩ := hA₂.motiveType hE w.target₂ s
    exact (hm s).right.changeType hE w.target₁ w.conv ht (hm₂ s)⟩
  have .intro _ _ _ _ _ hf _ := hA₁.block
  have h s c j := hq s c j (hM₁.substitution .wkN) (hM₂.substitution .wkN) (hf F₁.args.levels j)
    (by rw [← hη, ← hl]; exact w.ordinary hE hA₁.block s c)
    (by simp [IndArgs.recField, ← hη, ← hl])
  exact ⟨.intro hM₁ hr₁ (fun s c => (hc s c).left) (fun s c j => (h s c j).1),
    .intro hM₂ hr₂ (fun s c => by
      have ⟨_, _, ht⟩ := hM₂.caseFnType hE w.target₂ fun j => (h s c j).2
      exact (hc s c).right.changeType hE w.target₁ w.conv ht (hc₂ s c))
      (fun s c j => (h s c j).2)⟩

theorem ValidChoice.of_rel (hE : EnvWF E)
    (h : FieldElim.Rel E (fun {_} Γ a b A => E[Γ] ⊨ ok → ValidEq E Γ a b A) Γ₁ F₁ F₂ fd₁ fd₂ q₁ q₂)
    (hF₁ : ValidMotives E Γ₁ F₁) (hF₂ : ValidMotives E Γ₂ F₂)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (hd : ValidField E ℓ (E.get F₁.args.head).block F₁.args.levels Δ ps fd)
    (w : ValidSubstEq E Δ Γ₁ Γ₂ σ₁ σ₂)
    (hp₁ : ps.comp σ₁ = F₁.args.params) (hp₂ : ps.comp σ₂ = F₂.args.params)
    (he₁ : fd.subst σ₁ = fd₁) (he₂ : fd.subst σ₂ = fd₂)
    (hr : ChoiceEq E Γ₂ F₂ F₂ fd₂ fd₂ q₂ q₂) :
    ValidChoice E Γ₁ F₁ fd₁ q₁ ∧ ValidChoice E Γ₂ F₂ fd₂ q₂ := by
  induction h generalizing m with
  | skip =>
    cases he₁
    cases he₂
    have h₁ := hd.type hE w.left rfl rfl hp₁ hF₁.args
    have h₂ := hd.type hE w.right (congrArg (fun η => (E.get η).block) hη.symm) hl.symm hp₂ hF₂.args
    exact ⟨.skip (by rw [RecField.level_subst]; exact h₁),
      .skip (by rw [RecField.level_subst, ← hη, ← hl]; exact h₂)⟩
  | leaf =>
    cases hd with
    | leaf hi =>
      cases he₁
      cases he₂
      exact ⟨.leaf fun i => by
        have h := (hi i).substitution w.left
        rw [Inductive.indexType_subst] at h
        rw [← hp₁]
        exact h, .leaf fun i => by
        have h := (hi i).substitution w.right
        rw [Inductive.indexType_subst] at h
        rw [← hp₂, ← hη, ← hl]
        exact h⟩
  | input =>
    cases hd with
    | input hx =>
      cases he₁
      cases he₂
      exact ⟨.input fun j => by
        have h := (hx j).substitution w.left
        rw [Inductive.inputType_subst, hp₁] at h
        exact h, .input fun j => by
        have h := (hx j).substitution w.right
        rw [Inductive.inputType_subst, hp₂, hη, hl] at h
        exact h⟩
  | @pi n Γ₁ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ _ ih =>
    cases hd with
    | @pi _ _ _ _ _ _ _ t _ _ ht hb =>
      cases he₁
      cases he₂
      have .pi hr := hr
      have w' := w.liftN (Θ := .snoc .nil t) hE (.snoc w.source ⟨_, ht⟩)
      have ⟨h₁, h₂⟩ := ih (hF₁.substitution (ValidSubst.wkN (Θ := .snoc .nil (t.subst σ₁))))
        (hF₂.substitution (ValidSubst.wkN (Θ := .snoc .nil (t.subst σ₂)))) hη hl hb w'
        (Subst.comp_wkN_liftN hp₁) (Subst.comp_wkN_liftN hp₂) rfl rfl hr
      exact ⟨.pi (ht.substitution w.left) h₁, .pi (ht.substitution w.right) h₂⟩
  | @nested n Γ₁ ι F₁ F₂ κ fields t η ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ cs₁ cs₂ qs₁ qs₂
      es₁ es₂ _ hal hm hc _ ie iq =>
    cases hd with
    | @nested _ _ _ _ _ _ _ _ _ _ _ args _ qs is hb hp ha hu hi =>
      cases he₁
      cases he₂
      have .nested he _ hm₂ hc₂ hq₂ := hr
      let G₁ := Eliminator.ofLiftings η ls (qs.comp σ₁)
        (fun i => ((args i).subst (σ₁.liftN _)).interpret E (F₁.subst (Subst.wkN _)) (es₁ i))
        ⟨u, ms₁, cs₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings η ls (qs.comp σ₂)
        (fun i => ((args i).subst (σ₂.liftN _)).interpret E (F₂.subst (Subst.wkN _)) (es₂ i))
        ⟨u, ms₂, cs₂, qs₂⟩
      have hps p : E[Γ₁] ⊢ (qs.comp σ₁) p ≡ (qs.comp σ₂) p :
          (E.get η).block.paramType ls (qs.comp σ₁) p := by
        have h := ((hp p).typed hE w.source).substitution_congr (w.source.identity hE).target w.eq
        rw [Inductive.paramType_subst] at h
        exact h
      have he' i := ie i (hF₁.substitution .wkN) (hF₂.substitution .wkN) hη hl (ha i)
        (w.inputs hE hb hp i) (Subst.comp_wkN_liftN hp₁) (Subst.comp_wkN_liftN hp₂) rfl rfl (he i)
      have hv₁ i := ((he' i).1).predicate hE (hF₁.substitution .wkN)
      have hv₂ i := ((he' i).2).predicate hE (hF₂.substitution .wkN)
      have hA₁ : ValidArgs E Γ₁ G₁.args := ⟨hb, fun p => by
        simpa [G₁, Eliminator.ofLiftings] using (hp p).substitution w.left, fun i => by
        have h := (hv₁ i).type
        change E[_] ⊨ _ : Expr.sort (((args i).subst (σ₁.liftN _)).level E
          (E.get F₁.args.head).block F₁.args.levels) at h
        rw [RecField.level_subst, hu i] at h
        exact h⟩
      have hA₂ : ValidArgs E Γ₂ G₂.args := ⟨hb, fun p => by
        simpa [G₂, Eliminator.ofLiftings] using (hp p).substitution w.right, fun i => by
        have h := (hv₂ i).type
        change E[_] ⊨ _ : Expr.sort (((args i).subst (σ₂.liftN _)).level E
          (E.get F₂.args.head).block F₂.args.levels) at h
        rw [RecField.level_subst, ← hη, ← hl, hu i] at h
        exact h⟩
      have wp := ValidSubstEq.params w.target₁ w.target₂ w.conv hb hps hA₁.params hA₂.params
      have ⟨hg₁, hg₂⟩ := ValidEliminator.of_rel (F₁ := G₁) (F₂ := G₂) hE rfl rfl wp hA₁ hA₂
        (fun i => (hv₁ i).predicate) (fun i => (hv₂ i).predicate) hal hal
        (fun s => hm s w.target₁) hm₂ (fun s c => hc s c w.target₁) hc₂
        fun s c j hM₁ hM₂ hf w' ef₂ =>
          iq s c j hM₁ hM₂ rfl rfl hf w' (Subst.wkN_comp_liftN _ _) (Subst.wkN_comp_liftN _ _)
            rfl ef₂ (hq₂ s c j)
      exact ⟨.nested (fun i => (he' i).1) hg₁ (fun i => by
        have h := (hi i).substitution w.left
        rw [Inductive.indexType_subst] at h
        exact h), .nested (fun i => (he' i).2) hg₂ (fun i => by
        have h := (hi i).substitution w.right
        rw [Inductive.indexType_subst] at h
        exact h)⟩

end Metalean.Normalisation
