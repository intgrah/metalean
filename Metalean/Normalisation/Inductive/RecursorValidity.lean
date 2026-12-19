/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.ChoiceValidity
public import Metalean.Normalisation.Inductive.Elimination
public import Metalean.Normalisation.Inductive.Parameters

import Metalean.Typing.Env
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ n ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n} {x₁ x₂ : Expr ζ ℓ n}

theorem ValidEq.recr (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (hb : ValidBlock E ℓ (E.get F₁.args.head).block)
    (hd : E[Γ] ⊢ F₁.apply s is₁ x₁ ≡ F₂.apply s is₂ x₂ :
      motiveResult (F₁.motive s) is₁ x₁)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (hp : ∀ p, ValidEq E Γ (F₁.args.params p) (F₂.args.params p)
      ((E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p))
    (ha : ∀ i,
      let Ξ := Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i
      E[Ξ] ⊨ ok → ValidEq E Ξ (F₁.args.inputs i) (F₂.args.inputs i)
        (.sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}))
    (hv : F₁.predLevels = F₂.predLevels)
    (hP : ∀ i,
      let Ξ := (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)
      E[Ξ] ⊨ ok → ValidEq E Ξ (F₁.predicates i) (F₂.predicates i) (.sort (F₁.predLevels i)))
    (hs : ∀ i,
      let Ξ := (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)
      E[Ξ] ⊨ ok → ValidEq E Ξ (F₁.sections i) (F₂.sections i) (F₁.predicates i))
    (hr : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hm : ∀ t, ValidEq E Γ (F₁.motive t) (F₂.motive t) (F₁.motiveType t E))
    (hc : ∀ t c, ValidEq E Γ (F₁.minor t c) (F₂.minor t c) (F₁.caseFnType E t c))
    (hq : ∀ t c j, FieldElim.Rel E (fun {_} Γ a b A => E[Γ] ⊨ ok → ValidEq E Γ a b A)
      (Γ ++ ((E.get F₁.args.head).block.ctors t c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E t c j) (F₂.args.recField E t c j) (F₁.choices t c j) (F₂.choices t c j))
    (hi : ∀ i, ValidEq E Γ (is₁ i) (is₂ i)
      ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i))
    (hx : ValidEq E Γ x₁ x₂ (F₁.args.ind s is₁)) :
    ValidEq E Γ (F₁.apply s is₁ x₁) (F₂.apply s is₂ x₂) (motiveResult (F₁.motive s) is₁ x₁) := by
  have hΓ' := (hΓ.identity hE).target
  have ⟨_, _, _, _, hr₂, hm₂, hc₂, hq₂, _, hx₂⟩ := Defeq.recr_typed (F := F₂) hE hΓ' hd.right
  have ⟨hA₁, hA₂⟩ := ValidEq.indArgs hE hΓ hb hη hl hp ha
  have hΞ (i : Fin ι.nnestables) :
      E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
        (F₁.args.inputs i)] ⊨ ok :=
    .snoc (hA₁.inputCtx hΓ i) ⟨_, hA₁.inputs i⟩
  have ep p := (hp p).defeq
  have ea i := (ha i (hA₁.inputCtx hΓ i)).defeq
  have hsec₂ := ValidEq.sections hE hΓ hA₁ hη hl ep ea hv
    (fun i => hP i (hΞ i)) (fun i => hs i (hΞ i))
  have wp := ValidSubstEq.params hΓ hΓ (.id hΓ') hb ep hA₁.params
    (fun p => by simpa [← hη, ← hl] using hA₂.params p)
  have ⟨hF₁, hF₂⟩ := ValidEliminator.of_rel hE hη hl wp hA₁ hA₂
    (fun i => (hP i (hΞ i)).left) (fun i => (hsec₂ i).1) hr hr₂ hm hm₂ hc hc₂
    fun t c j hM₁ hM₂ hf w ef₂ =>
      ValidChoice.of_rel hE (hq t c j) hM₁ hM₂ hη hl hf w
        (Subst.wkN_comp_liftN _ _) (Subst.wkN_comp_liftN _ _) rfl ef₂ (hq₂ t c j)
  have .intro _ _ ht _ _ _ _ := hb
  have hi₂ := (ValidEq.args hE (ht F₁.args.levels s) hp hi).2
  have hi₂' (i) : E[Γ] ⊨ is₂ i :
      (E.get F₂.args.head).block.indexType F₂.args.levels s F₂.args.params is₂ i := by
    rw [← hη, ← hl]
    exact hi₂ i
  have hT := Valid.ind (a := F₂.args) hE hA₂.block hA₂.params hA₂.inputs hi₂'
  exact ValidEq.of_valid hE hd
    (Valid.recr hE hΓ hF₁ (fun i => (hs i (hΞ i)).left) (fun i => (hi i).left) hx.left)
    (Valid.recr hE hΓ hF₂ (fun i => (hsec₂ i).2) hi₂' (hx.right.conv hE hT hx₂))

end Metalean.Normalisation
