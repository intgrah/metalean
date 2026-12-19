/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Substitution

import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {Γ Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ σ₁ σ₂ : Subst ζ ℓ m n}
  {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Subst ζ ℓ ι.nparams m} {ps₁ ps₂ : Subst ζ ℓ ι.nparams n}

theorem ValidField.type {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ m d}
    {a : IndArgs ζ ℓ n ι} (hE : EnvWF E)
    (h : ValidField E ℓ I ls Δ ps fd)
    (w : ValidSubst E Δ Γ σ) (he : (E.get a.head).block = I)
    (hl : a.levels = ls) (hp : ps.comp σ = a.params) (ha : ValidArgs E Γ a) :
    E[Γ] ⊨ (fd.subst σ).type a : .sort (fd.level E I ls) := by
  constructor
  intro k Θ τ hτ
  rw [RecField.type_subst, RecField.subst_subst]
  have hps : ps.comp (σ.comp τ) = (a.subst τ).params := by
    rw [← Subst.comp_assoc, hp]
    rfl
  exact h.computable hE (w.comp hτ) he hl hps (.of_valid hτ ha.params ha.inputs)
    fun _ {_ _ b _ _} hb hΓ hB hi => by
      rw [← hb] at hi ⊢
      exact Computable.ind hE hΓ (hb.symm ▸ he ▸ ha.block) hB hi

theorem ValidSubstEq.inputs (hE : EnvWF E) (h : ValidSubstEq E Δ Γ₁ Γ₂ σ₁ σ₂)
    (hb : ValidBlock E ℓ I) (hp : ∀ p, E[Δ] ⊨ ps p : I.paramType ls ps p)
    (i : Fin ι.nnestables) :
    ValidSubstEq E (Δ ++ I.inputTele ls ps i)
      (Γ₁ ++ I.inputTele ls (ps.comp σ₁) i) (Γ₂ ++ I.inputTele ls (ps.comp σ₂) i)
      (σ₁.liftN _) (σ₂.liftN _) := by
  have .intro _ ha _ _ _ _ _ := hb
  have hΘ : E[Δ ++ I.inputTele ls ps i] ⊨ ok :=
    (ha ls i).substN h.source (.params hp)
  simpa using h.liftN hE hΘ

theorem ValidSubstEq.ordinary (hE : EnvWF E)
    (h : ValidSubstEq E I.params{ls} Γ₁ Γ₂ ps₁ ps₂)
    (hb : ValidBlock E ℓ I) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let C := I.ctors s c
    ValidSubstEq E (I.params ++ C.ordinaryTele){ls}
      (Γ₁ ++ C.ordinaryFieldTele ls ps₁) (Γ₂ ++ C.ordinaryFieldTele ls ps₂)
      (ps₁.liftN _) (ps₂.liftN _) := by
  intro C
  have .intro _ _ _ _ ho _ _ := hb
  have hΘ := ho ls s c
  rw [Ctx.instL_append] at hΘ ⊢
  exact h.liftN hE hΘ

end Metalean.Normalisation
