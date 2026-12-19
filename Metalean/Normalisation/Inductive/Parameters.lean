/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Substitution
public import Metalean.Normalisation.ValidEq

import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ n ι} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem ValidEq.indArgs (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (hb : ValidBlock E ℓ (E.get a₁.head).block)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, ValidEq E Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i,
      let Ξ := Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i
      E[Ξ] ⊨ ok → ValidEq E Ξ (a₁.inputs i) (a₂.inputs i)
        (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels})) :
    ValidArgs E Γ a₁ ∧ ValidArgs E Γ a₂ := by
  have .intro hp₀ hi₀ _ _ _ _ _ := hb
  have hp₁ p := (hp p).left
  have hp₂ := ValidEq.params hE (hp₀ a₁.levels) hp
  have hΞ i := (hi₀ a₁.levels i).substN hΓ (.params hp₁)
  have h₁ : ValidArgs E Γ a₁ := ⟨hb, hp₁, fun i => (ha i (hΞ i)).left⟩
  have hB := (hE.entryWF a₁.head).block
  have ha₂ (i : Fin ι.nnestables) :
      E[Γ ++ (E.get a₂.head).block.inputTele a₂.levels a₂.params i] ⊨ a₂.inputs i :
        .sort ((E.get a₂.head).block.inputLevels i){a₂.levels} := by
    have hσ := hB.inputTele_congr i (.id (hΓ.identity hE).target)
      (Inductive.paramSubstEq fun p => (hp p).defeq)
    rw [← hη, ← hl]
    exact (ha i (hΞ i)).right.changeCtx hE (hΞ i) hσ.2
  exact ⟨h₁, ⟨hη ▸ hb, fun p => by simpa [← hη, ← hl] using hp₂ p, ha₂⟩⟩

theorem ValidEq.sections (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (h₁ : ValidArgs E Γ F₁.args)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i ≡ F₂.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels})
    (hv : F₁.predLevels = F₂.predLevels)
    (hP : ∀ i, ValidEq E
      ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
      (F₁.predicates i) (F₂.predicates i) (.sort (F₁.predLevels i)))
    (hs : ∀ i, ValidEq E
      ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
      (F₁.sections i) (F₂.sections i) (F₁.predicates i)) (i : Fin ι.nnestables) :
    let Ξ := (Γ ++ (E.get F₂.args.head).block.inputTele F₂.args.levels F₂.args.params i).snoc (F₂.args.inputs i)
    E[Ξ] ⊨ F₂.predicates i : .sort (F₂.predLevels i) ∧ E[Ξ] ⊨ F₂.sections i : F₂.predicates i := by
  let Δ₁ := Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i
  have hΔ₁ := h₁.inputCtx hΓ i
  have hB := (hE.entryWF F₁.args.head).block
  have ⟨e₁, e₂⟩ := hB.inputTele_congr i (.id (hΓ.identity hE).target) (Inductive.paramSubstEq hp)
  have hτ := (e₁.snoc_congr_id e₂ (ha i)).2
  have hΞ : E[Δ₁.snoc (F₁.args.inputs i)] ⊨ ok := .snoc hΔ₁ ⟨_, h₁.inputs i⟩
  have hP₂ := (hP i).right.changeCtx hE hΞ hτ
  have hs₂ := ((hs i).conv hE (hP i)).changeCtx hE hΞ hτ
  simpa [← hη, ← hl, ← hv] using And.intro hP₂ hs₂

end Metalean.Normalisation
