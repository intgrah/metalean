/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Block

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

theorem Judgment.ind_of_fields (hE : EnvWF E)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i))
    (hg : ∀ {σ τ ρ}, Related E Δ Γ σ τ ρ → ∀ c j, (ι.fields s c j).Nonrecursive →
      eval E Δ (fieldFamily E a₁ s c j) σ ρ = eval E Δ (fieldFamily E a₂ s c j) τ ρ) :
    Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (E.get a₁.head).block.level{a₁.levels}) := by
  apply Judgment.ofSort (.indDF hη hl (fun p => (hp p).eq) (fun i => (ha i).eq) (fun i => (hi i).eq))
  · intro σ τ ρ w
    let b₁ := a₁.subst σ
    let b₂ := a₂.subst τ
    let js₁ := is₁.comp σ
    let js₂ := is₂.comp τ
    have hη' : b₁.head = b₂.head := hη
    have hl' : b₁.levels = b₂.levels := hl
    have hb := indArgsName_subst_eq (a₁ := a₁) (a₂ := a₂) hE w.left.source w.left.target
      w.eq hη hl (fun p => (hp p).eq) (fun i => (ha i).eq)
    have hj : indexNames E Δ b₁ s js₁ = indexNames E Δ b₂ s js₂ := by
      apply indexNames_eq hE hη' hl'
      · intro p
        simpa using! w.sub (hp p).eq
      · intro i
        simpa using! w.sub (hi i).eq
    have hv : (fun p => eval E Δ (a₁.params p) σ ρ) = fun p => eval E Δ (a₂.params p) τ ρ :=
      funext fun p => (hp p).agrees w
    simp only [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate, inductiveCode]
    congr 2
    · funext c i ts
      ext ys : 1
      simp only [OmegaCompletePartialOrder.ContinuousHom.ofFun_apply]
      rw [hb, hv, hη', hl']
    · funext c j ts
      by_cases h : (ι.fields s c j).Nonrecursive
      · rw [ite_eq_left h, ite_eq_left h]
        ext ys : 1
        exact congrArg (fun d => apps d ts ys) (hg w c j h)
      · simp [h]
  · intro σ ρ _ hz
    rw [IndArgs.ind, eval_eq, evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict]
    simp [indArgsName, IndArgs.subst, hz]

end Metalean
