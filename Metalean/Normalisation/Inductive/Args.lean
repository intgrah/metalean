/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Positive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {a : IndArgs ζ ℓ n ι}

structure ComputableArgs (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) : Prop where
  params : ∀ p, E[Γ] ⊩ a.params p : (E.get a.head).block.paramType a.levels a.params p
  inputs : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get a.head).block.inputType a.levels (a.params.comp σ) i xs j) →
    E[Δ] ⊩ (a.inputs i).subst (Fin.append σ xs) : .sort ((E.get a.head).block.inputLevels i){a.levels}

namespace ComputableArgs

theorem map (hσ : Embedding E Γ Δ σ) (h : ComputableArgs E Γ a) :
    ComputableArgs E Δ (a.subst σ) := by
  constructor
  · intro p
    have hp := (h.params p).map hσ
    rw [Inductive.paramType_subst] at hp
    exact hp
  · intro i k Θ τ hτ xs hx
    have hh := h.inputs i (hσ.comp hτ) xs (fun j => by
      simpa [Subst.comp_assoc] using hx j)
    rw [← Subst.liftN_comp_append, ← Expr.subst_subst] at hh
    exact hh

theorem input (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (h : ComputableArgs E Γ a) (i : Fin ι.nnestables) :
    E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊩ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels} := by
  have ⟨hΔ, hx⟩ := hb.inputArgs hE hΓ h.params i
  have hh := h.inputs i (.wkN hΔ) _ hx
  simpa using hh

theorem typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (h : ComputableArgs E Γ a) : IndArgsEq E Γ a a :=
  ⟨rfl, rfl, fun p => (h.params p).typed, fun i => (h.input hE hΓ hb i).typed⟩

theorem reify (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (h : ComputableArgs E Γ a) :
    ∃ (ps : Fin ι.nparams → Nf E ℓ n)
      (as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)),
    (∀ p, E[Γ] ⊢ a.params p ⇓ ps p : (E.get a.head).block.paramType a.levels a.params p) ∧
    ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢ a.inputs i ⇓ as i :
      .sort ((E.get a.head).block.inputLevels i){a.levels} := by
  have ⟨ps, hp⟩ := Fin.exists_forall fun p => (h.params p).reify hE hΓ
  have ⟨as, ha⟩ := Fin.exists_forall fun i =>
    (h.input hE hΓ hb i).reify hE (hb.inputArgs hE hΓ h.params i).1
  exact ⟨ps, as, hp, ha⟩

theorem of_valid (w : ComputableSubst E Γ Δ σ)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels}) :
    ComputableArgs E Δ (a.subst σ) := by
  constructor
  · intro p
    have h := (hp p).subst w
    rw [Inductive.paramType_subst] at h
    exact h
  · intro i k Θ τ hτ xs hx
    have v := (w.map hτ).extendFamily
      (Δ := (E.get a.head).block.inputTele a.levels a.params i) (xs := xs) fun j => by
      rw [Inductive.inputTele_proj_subst]
      simpa [Subst.comp_assoc] using hx j
    have hh := (ha i).subst v
    rw [← Subst.liftN_comp_append] at hh
    simpa using hh

end ComputableArgs

end Metalean.Normalisation
