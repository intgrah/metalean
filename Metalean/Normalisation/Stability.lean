/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Reducibility

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a A : Expr ζ ℓ n} {u v : Level ℓ}
  {k : Nat} {L : Lower ζ ℓ k} {R : Candidates ζ ℓ n}

theorem NeutralTerms.map (hσ : Embedding E Γ Δ σ) (h : NeutralTerms E Γ a) :
    NeutralTerms E Δ (a.subst σ) := by
  have .intro ha hz := h
  exact .intro (ha.map hσ) (hz.map hσ)

theorem QuotTerms.map {η : Head ζ .quot} {T : Candidates ζ ℓ m}
    {α r : Form E ℓ n .normal}
    (hσ : Embedding E Γ Δ σ) (ht : ∀ {a}, R a → T (a.subst σ))
    (h : QuotTerms E Γ η u α r R a) :
    QuotTerms E Δ η u (α.rename hσ.index) (r.rename hσ.index) T (a.subst σ) := by
  cases h with
  | neutral h => exact .neutral (h.map hσ)
  | mk ha hd hr hb hp =>
    have hr := hr.map hσ
    simp only [Expr.subst, Expr.wk_subst_lift] at hr
    exact .mk (ha.map hσ) (hd.map hσ) hr (hb.map hσ) (ht hp)

theorem Layer.map
    (hl : ∀ {n m} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
      {v : Level ℓ} {a} (hv : rank v < k), Embedding E Γ Δ σ →
      L Γ v hv a → L Δ v hv (a.subst σ))
    (hσ : Embedding E Γ Δ σ) (h : Layer E k L Γ u A R) :
    ∃ T, Layer E k L Δ u (A.subst σ) T ∧ ∀ {a}, R a → T (a.subst σ) := by
  induction h using Layer.rec
    (motive_2 := fun {n} Γ u A x R _ => ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      ∀ hσ : Embedding E Γ Δ σ,
      ∃ T, Shape E k L Δ u (A.subst σ) (x.rename hσ.index) T ∧ ∀ {a}, R a → T (a.subst σ))
    (motive_3 := fun {_} _ _ {_} _ {_} _ _ _ => True) generalizing m with
  | nil | snoc => trivial
  | intro ht _ ih =>
    have ⟨_, hs, hm⟩ := ih hσ
    exact ⟨_, .intro (ht.map hσ) hs, fun ha => ⟨ha.typed.substitution hσ.typed, hm ha.rel⟩⟩
  | proof => exact ⟨_, .proof, fun h => h⟩
  | neutral hu hσ => exact ⟨_, .neutral hu, fun ha => ha.map hσ⟩
  | sort hv ha hσ =>
    exact ⟨_, .sort hv (ha.map hσ), fun ha => hl hv hσ ha⟩
  | @pi _ _ _ _ _ _ _ _ _ P Q hv ha hd hc _ _ _ Δ _ hσ =>
    let P' : Domain E Δ := fun hτ => P (hσ.comp hτ)
    let Q' : Codomain E Δ := fun hτ => Q (hσ.comp hτ)
    refine ⟨_, .pi (P := P') (Q := Q') hv (ha.map hσ) ?_ ?_, ?_⟩
    · intro l Θ τ hτ
      simpa using hd (hσ.comp hτ)
    · intro l Θ τ hτ a ha
      simpa using hc (hσ.comp hτ) a ha
    · intro f hf
      have ⟨_, hh⟩ := hf.head
      refine ⟨⟨_, hh.map hσ⟩, ?_⟩
      intro l Θ τ hτ a ha
      simpa using hf.app (hσ.comp hτ) ha
  | quot ha _ ih hσ =>
    have ⟨_, hd, hm⟩ := ih hσ
    exact ⟨_, .quot (ha.map hσ) hd, fun ha => ha.map hσ hm⟩
  | @ind _ _ _ _ _ _ _ _ _ W qs hu hp ho hr hv _ _ _ Δ σ hσ =>
    refine ⟨_, .ind (W := W.map hσ) (qs := Subst.comp qs σ) hu (fun p => ?_) ?_ ?_
      (fun hs => ⟨?_⟩), fun ha => ha.map hσ⟩
    · simpa [Subst.comp] using (hp p).map hσ
    · intro l Θ τ hτ t c
      rw [Subst.comp_assoc]
      exact ho (hσ.comp hτ) t c
    · intro l Θ τ hτ t c fs hf r p Ξ hΞ
      rw [Subst.comp_assoc]
      exact hr (hσ.comp hτ) t c fs hf r Ξ hΞ
    intro l Θ τ hτ a ha
    simpa using (hv hs).atExt (hσ.comp hτ) (a := a) (by simpa using ha)

namespace Reducible

theorem below_map (hv : rank v < k) (hσ : Embedding E Γ Δ σ)
    (h : below E k Γ v hv A) : below E k Δ v hv (A.subst σ) := by
  induction k using Nat.strong_induction_on generalizing n m v with
  | ind k ih =>
    rw [below_eq] at h ⊢
    have ⟨_, hr⟩ := h
    have ⟨_, ht, _⟩ := hr.map (fun hw => ih _ hv hw) hσ
    exact ⟨_, ht⟩

theorem map (hσ : Embedding E Γ Δ σ) (h : Reducible E Γ u A R) :
    ∃ T, Reducible E Δ u (A.subst σ) T ∧ ∀ {a}, R a → T (a.subst σ) :=
  Layer.map below_map hσ h

end Reducible

end Metalean.Normalisation
