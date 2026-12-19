/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Structure

import Metalean.Typing.Env
import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields m}
  {gs₁ gs₂ : Subst ζ ℓ (ι.ctors s c).nrecFields m}

theorem Judgment.ctor {us : Fin (ι.ctors s c).nfields → Level ℓ}
    {vs : Fin (ι.ctors s c).nrecFields → Level ℓ}
    (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hf : ∀ f, Judgment E Δ Γ (fs₁ f) (fs₂ f)
      (((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ f))
    (hg : ∀ f, Judgment E Δ Γ (gs₁ f) (gs₂ f)
      (((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fs₁ f))
    (ht : ∀ f, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ f ≡
      ((E.get a₂.head).block.ctors s c).ordinaryFieldExpr a₂.levels a₂.params fs₂ f : .sort (us f))
    (hu : ∀ f, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fs₁ f ≡
      ((E.get a₂.head).block.ctors s c).recursiveFieldExpr a₂ fs₂ f : .sort (vs f))
    (hi : E[Γ] ⊢ a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs₁) ≡
      a₂.ind s (((E.get a₂.head).block.ctors s c).targetIndex a₂.levels a₂.params fs₂) :
      .sort (E.get a₁.head).block.level{a₁.levels}) :
    Judgment E Δ Γ (a₁.ctor s c fs₁ gs₁) (a₂.ctor s c fs₂ gs₂)
      (a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs₁)) := by
  have h := Defeq.ctorDF (a₁ := a₁) (a₂ := a₂) hη hl (fun p => (hp p).eq) (fun i => (ha i).eq)
    (fun f => (hf f).eq) (fun f => (hg f).eq) ht hu hi
  refine ⟨h, ?_, ?_⟩
  · intro σ τ ρ w
    let b₁ := a₁.subst σ
    let b₂ := a₂.subst τ
    let C₁ := (E.get b₁.head).block.ctors s c
    let C₂ := (E.get b₂.head).block.ctors s c
    have hη' : b₁.head = b₂.head := hη
    have hl' : b₁.levels = b₂.levels := hl
    have hb := indArgsName_subst_eq (a₁ := a₁) (a₂ := a₂) hE w.left.source w.left.target
      w.eq hη hl (fun p => (hp p).eq) (fun i => (ha i).eq)
    have ef f : name E Δ (C₁.ordinaryFieldExpr b₁.levels b₁.params (fs₁.comp σ) f) (fs₁.comp σ f) =
        name E Δ (C₂.ordinaryFieldExpr b₂.levels b₂.params (fs₂.comp τ) f) (fs₂.comp τ f) := by
      have h := name_eq (w.type (ht f)) (w.sub (hf f).eq)
      rw [Ctor.ordinaryFieldExpr_subst, Ctor.ordinaryFieldExpr_subst] at h
      exact h
    have eg f : name E Δ (C₁.recursiveFieldExpr b₁ (fs₁.comp σ) f) (gs₁.comp σ f) =
        name E Δ (C₂.recursiveFieldExpr b₂ (fs₂.comp τ) f) (gs₂.comp τ f) := by
      have h := name_eq (w.type (hu f)) (w.sub (hg f).eq)
      rw [Ctor.recursiveFieldExpr_subst, Ctor.recursiveFieldExpr_subst] at h
      exact h
    have hlev : (E.get b₁.head).block.level{b₁.levels} = (E.get b₂.head).block.level{b₂.levels} := by
      rw [hη', hl']
    simp only [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue]
    rw [hlev]
    congr 1
    exact congr(pack (Layer.ctor $hb s c $(funext ef) $(funext eg)
      $(funext fun i => (hf i).agrees w) $(funext fun i => (hg i).agrees w)))
  · intro σ ρ w
    let b := a₁.subst σ
    let d := indArgsName E Δ b
    by_cases hs : (E.get a₁.head).block.level{a₁.levels}.rel ∧ (E.get a₁.head).block.IsStructure E s c
    · exact record_fixed hE j hs.2 hs.1 w (fun p => (hp p).left) (fun i => (ha i).left)
        (fun f => (hf f).left) (fun f => (hg f).left) h.left
    rw [IndArgs.ind, IndArgs.ctor, eval_eq E Δ (.ind ..), evaluate,
      eval_eq E Δ (.ctor ..), evaluate, project_unfold, next, inductiveCode, unpack_pack, reflect]
    by_cases hl : (E.get a₁.head).block.level{a₁.levels}.rel
    · have hn : ¬ ∃ c, (E.get d.head).block.IsStructure E s c :=
        fun hd => hd.elim fun _ hd => hs ⟨hl, (hd.ctor_unique c).symm ▸ hd⟩
      have hl' : (E.get d.head).block.level{d.levels}.rel := hl
      rw [ite_eq_left hl', dite_eq_right hn]
    · have hl' : ¬ (E.get d.head).block.level{d.levels}.rel := hl
      have hl'' : ¬ (E.get b.head).block.level{b.levels}.rel := hl
      rw [ite_eq_right hl', constructorValue, ite_eq_right hl'']

end Metalean
