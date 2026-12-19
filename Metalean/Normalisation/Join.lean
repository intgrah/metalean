/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Stability
public import Metalean.Typing.Env.Defs

import Metalean.Injectivity.Inversion
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u v : Level ℓ} {A B : Expr ζ ℓ n} {R S : Candidates ζ ℓ n}

theorem Terms.conv (ht : E[Γ] ⊢ A ≡ B typ) : Terms E Γ A R = Terms E Γ B R := by
  funext a
  apply propext
  exact ⟨fun h => ⟨ht.conv h.typed, h.rel⟩, fun h => ⟨ht.symm.conv h.typed, h.rel⟩⟩

theorem FunctionTerms.congr {P₁ P₂ : Domain E Γ} {Q₁ Q₂ : Codomain E Γ}
    (hd : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
      P₁ hσ = P₂ hσ)
    (hc : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      (a : Expr ζ ℓ m), P₁ hσ a → P₂ hσ a → Q₁ hσ a = Q₂ hσ a) :
    FunctionTerms P₁ Q₁ = FunctionTerms P₂ Q₂ := by
  obtain rfl : @P₁ = @P₂ := by funext m Δ σ hσ; exact hd hσ
  funext f
  apply propext
  exact ⟨fun h => ⟨h.head, fun {_ _ _} hσ {_} ha => (hc hσ _ ha ha) ▸ h.app hσ ha⟩,
    fun h => ⟨h.head, fun {_ _ _} hσ {_} ha => (hc hσ _ ha ha).symm ▸ h.app hσ ha⟩⟩

private theorem Shape.proof_eq {k : Nat} {L : Lower ζ ℓ k} {x : Form E ℓ n .normal}
    (h : Shape E k L Γ u A x R) (hu : u = .zero) : R = fun _ => True := by
  cases h with
  | proof => rfl
  | neutral hv | ind hv => exact (hv hu).elim
  | sort => exact (Level.succ_ne_zero _ hu).elim
  | pi hv => exact (hv ((Level.imax_eq_zero_iff _ _).mp hu)).elim
  | quot => exact (Level.max_one_ne_zero _ hu).elim

private theorem CandidateFamily.amalgamate {D₁ D₂ : TypeFamily ζ ℓ}
    {P₁ P₂ : CandidateFamily ζ ℓ}
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A B u v},
      E[Δ] ⊢ ok → D₁ Δ A u → D₂ Δ B v → E[Δ] ⊢ A ≡ B typ →
      P₁.atType E Δ A = P₂.atType E Δ B)
    (ht : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A u}, E[Δ] ⊢ ok → D₁ Δ A u → E[Δ] ⊢ A typ)
    (ht' : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A u}, E[Δ] ⊢ ok → D₂ Δ A u → E[Δ] ⊢ A typ) :
    ∃ Q : CandidateFamily ζ ℓ,
      (∀ {m} {Δ : Ctx ζ ℓ 0 m} {A u}, E[Δ] ⊢ ok → D₁ Δ A u → Q.atType E Δ A = P₁.atType E Δ A) ∧
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A u}, E[Δ] ⊢ ok → D₂ Δ A u → Q.atType E Δ A = P₂.atType E Δ A := by
  classical
  let Q : CandidateFamily ζ ℓ := fun Γ x =>
    if ∃ A u, D₁ Γ A u ∧ typeName E Γ A = x then P₁ Γ x else P₂ Γ x
  refine ⟨Q, fun {_ _ A u} _ hd => ite_eq_left (show ∃ B w, D₁ _ B w ∧ typeName E _ B =
    typeName E _ A from ⟨A, u, hd, rfl⟩), ?_⟩
  intro m Δ B v hΔ hd
  dsimp only [atType, Q]
  split
  next h =>
    have ⟨A, u, hd', eq⟩ := h
    have h₁ := eq_typeName (ht hΔ hd')
    rw [eq] at h₁
    have e := he hΔ hd' hd (h₁.trans (eq_typeName (ht' hΔ hd)).symm)
    simpa [atType, eq] using e
  next => rfl

theorem Layer.unique {k : Nat} {L : Lower ζ ℓ k} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k L Γ u A R) (h₂ : Layer E k L Γ v B S) : R = S := by
  induction h₁ using Layer.rec
    (motive_2 := fun Γ u A x R _ => ∀ {v B S}, E[Γ] ⊢ ok → u = v →
      (E[Γ] ⊢ A ≡ B typ) → Shape E k L Γ v B x S → R = S) generalizing v with
  | intro hr hc _ ih =>
    have .intro hr' hc' hs := h₂
    have ht := hr.normal_type hc
    have ht' := hr'.normal_type hc'
    obtain rfl := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) ht'
    obtain rfl := he.level_eq hE hΓ ht.typed ht'.typed
    have e := (TypeEq.ofDefEq hr.defeq.symm).trans (he.trans (.ofDefEq hr'.defeq))
    rw [Terms.conv he, ih hΓ rfl e hs]
  | proof _ he _ hs => exact (hs.proof_eq he.symm).symm
  | neutral hu _ he _ hs =>
    cases hs with
    | proof => exact (hu he).elim
    | neutral => rfl
  | sort _ _ he _ hs =>
    cases hs with
    | proof => exact (Level.succ_ne_zero _ he).elim
    | sort => rfl
  | pi hv _ _ ihd ihc hΓ he ht hs =>
    cases hs with
    | proof => exact (hv ((Level.imax_eq_zero_iff _ _).mp he)).elim
    | pi _ hd hc =>
      have ⟨hed, _, hec⟩ := ht.forallE_inj hE hΓ
      refine FunctionTerms.congr (fun hσ => ihd hσ hσ.target (hed.substitution hσ.typed) (hd hσ)) ?_
      intro m Δ σ hσ a ha₁ ha₂
      exact ihc hσ a ha₁ hσ.target (hec.substitution (SubstEq.extend ((hd hσ).typed ha₂) hσ.typed))
        (hc hσ a ha₂)
  | quot _ ih hΓ he ht hs =>
    cases hs with
    | proof => exact (Level.max_one_ne_zero _ he).elim
    | quot hp =>
      have ⟨_, he, _⟩ := ht.quot_inj hE hΓ
      rw [ih hΓ (.ofDefEq he) hp]
  | @ind n Γ ι η s ls ps as is qs₁ bs₁ js₁ D₁ P₁ hu _ hd₁ he₁ _ ih _ _ _ hΓ he ht hs =>
    cases hs with
    | proof => exact (hu he).elim
    | @ind _ _ _ _ _ _ _ _ _ qs₂ bs₂ js₂ D₂ P₂ _ _ hd₂ he₂ =>
      have ⟨Q, h₁, h₂⟩ := CandidateFamily.amalgamate (D₁ := D₁) (D₂ := D₂) (P₁ := P₁) (P₂ := P₂)
        (E := E) (fun hw h₁ h₂ e => ih hw h₁ hw e (hd₂ hw h₂))
        (fun hw h => ⟨_, (hd₁ hw h).typeNorm.choose_spec.typed⟩)
        (fun hw h => ⟨_, (hd₂ hw h).typeNorm.choose_spec.typed⟩)
      simpa [Embedding.id, Extension.id] using (he₁ Q h₁ (.id hΓ)).trans (he₂ Q h₂ (.id hΓ)).symm

theorem Layer.transport {k₁ k₂ : Nat} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k₁ (Normalisation.below E k₁) Γ u A R)
    (h₂ : Layer E k₂ (Normalisation.below E k₂) Γ v B S) : R = S :=
  (h₁.mono (le_max_left _ k₂)).unique hE hΓ he (h₂.mono (le_max_right _ _))

end Metalean.Normalisation
