/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Basic

import Metalean.Meta.Typing
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {a₁ a₂ : IndArgs ζ ℓ n ι}
  {F F₁ F₂ : Eliminator ζ ℓ n ι}

private theorem InductiveWF.indexVars {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Subst ζ ℓ ι.nparams n} (hB : InductiveWF E I) (s : Fin ι.nsorts)
    (hp : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) :
    ∀ i, E[Γ ++ I.indexTele ls s ps] ⊢ Expr.boundVars n (ι.nindices s) 0 i :
      I.indexType ls s (ps.comp (Subst.wkN _)) (Expr.boundVars n _ 0) i := by
  have hΔ := (hB.indices s).instLevel (Q := fun _ => True) ls fun _ => trivial
  have h := (paramSubstEq hp).liftN hΔ
  rw [Subst.liftN_eq_append, ← Ctx.instL_append] at h
  exact ((I.forall_argSubst ls (Defeq E _)).mp h).2

theorem InductiveWF.motiveTele (hB : InductiveWF E (E.get a₁.head).block)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) :
    TeleWF E (fun _ => True) Γ
      (((E.get a₁.head).block.indexTele a₁.levels s a₁.params).snoc
        ((a₁.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))) :=
  .snoc (hB.indexTele hp) ⟨_, trivial, .indDF rfl rfl
    (Defeq.params_wkN hp) (Defeq.inputs_wkN ha) (hB.indexVars s hp)⟩

theorem InductiveWF.motiveType (hB : InductiveWF E (E.get F.args.head).block)
    (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F.args.params p :
      (E.get F.args.head).block.paramType F.args.levels F.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) :
    E[Γ] ⊢ F.motiveType s E typ :=
  Ctx.pi_isType ((hB.motiveTele hp ha).appendCtxWF hΓ) .sortDF

theorem Inductive.motiveType_congr (hB : InductiveWF E (E.get F₁.args.head).block)
    (hu : F₁.level = F₂.level)
    (hη : F₁.args.head = F₂.args.head) (hls : F₁.args.levels = F₂.args.levels) :
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i ≡ F₂.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}) →
    E[Γ] ⊢ F₁.motiveType s E ≡ F₂.motiveType s E typ := by
  intro hp ha
  have hdom := Defeq.indDF
    (a₂ := F₂.args.subst (Subst.wkN _)) hη hls
    (Defeq.params_wkN hp)
    (Defeq.inputs_wkN ha)
    (hB.indexVars s fun p => (hp p).left)
  have hbody := Defeq.forallEDF hdom (Defeq.sortDF (l := F₁.level)) .sortDF
  have hi := (hB.indices s).instLevel (Q := fun _ => True) F₁.args.levels fun _ => trivial
  have ⟨_, ht⟩ := (hi.substN_congr (hB.paramClosedWF _) (paramSubstEq hp)).pi hbody
  simpa [Eliminator.motiveType, Inductive.indexTele, ← hη, ← hls, ← hu] using TypeEq.ofDefEq ht

@[typing_rule]
theorem Inductive.motiveResult_congr {m₁ m₂ maj₁ maj₂ : Expr ζ ℓ n}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n} :
    E[Γ] ⊢ m₁ ≡ m₂ : F.motiveType s E →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F.args.head).block.indexType F.args.levels s F.args.params is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : F.args.ind s is₁ →
    E[Γ] ⊢ motiveResult m₁ is₁ maj₁ ≡ motiveResult m₂ is₂ maj₂ : .sort F.level := by
  intro hm his hmaj
  change E[Γ] ⊢ m₁ ≡ m₂ :
    Ctx.pi (.forallE
      ((F.args.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0)) (.sort F.level))
      ((E.get F.args.head).block.indexTele F.args.levels s F.args.params) at hm
  rw [← Expr.subst_id (Ctx.pi ..)] at hm
  have hf := Ctx.pi_applyFamily hm fun i => by simpa using his i
  have hi : Subst.comp (Expr.boundVars n (ι.nindices s) 0)
      (Fin.append (n := ι.nindices s) Subst.id is₁) = is₁ := by
    funext i
    simp [Expr.boundVars, Subst.comp]
  simp [Expr.subst, hi] at hf
  simpa [motiveResult, Expr.inst] using hf.app hmaj

@[typing_rule]
theorem Defeq.recr {maj₁ maj₂ : Expr ζ ℓ n} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n} :
    F₁.args.head = F₂.args.head →
    F₁.args.levels = F₂.args.levels →
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i ≡ F₂.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}) →
    F₁.predLevels = F₂.predLevels →
    (∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊢ F₁.predicates i ≡ F₂.predicates i : .sort (F₁.predLevels i)) →
    (∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i) →
    F₁.level = F₂.level →
    (E.get F₁.args.head).block.RecAllowed E F₁.level →
    (∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E) →
    (∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j)) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : F₁.args.ind s is₁ →
    E[Γ] ⊢ F₁.apply s is₁ maj₁ ≡ F₂.apply s is₂ maj₂ :
      motiveResult (F₁.motive s) is₁ maj₁ := by
  intro hη hl hp ha hv hP hh hu hr hm hc hq hi hmaj
  exact .recrDF hη hl hp ha hv hP hh hu hr hm hc hq hi hmaj
    (motiveResult_congr (hm s) hi hmaj)

end Metalean
