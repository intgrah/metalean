/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Stability
public import Metalean.Typing.Env.Defs
import Metalean.Typing.Inductive
import Metalean.Injectivity.Inversion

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

theorem Domains.typed {k : Nat} {L : Lower ζ ℓ k} {m p j : Nat} {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)}
    {σ τ : Subst ζ ℓ m n} {P : Args ζ ℓ n p}
    {xs : Subst ζ ℓ p n} (hστ : E[Γ] ⊢ σ ≡ τ ⊣ Θ)
    (h : Domains E k L Γ j σ Ξ P) (hx : P xs) :
    E[Γ] ⊢ Fin.append σ xs ≡ Fin.append τ xs ⊣ Θ ++ Ξ := by
  induction h using Domains.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True) with
  | nil => simpa using hστ
  | snoc _ _ hd hr ih =>
    cases xs using Fin.snocCases with
    | snoc xs a =>
      have ⟨hx, ha⟩ := (hr xs a).mp hx
      rw [Fin.append_snoc, Fin.append_snoc, ← Subst.extend, ← Subst.extend]
      exact SubstEq.extend ((hd xs hx).typed ha) (ih hστ hx)
  | _ => trivial

theorem Layer.unique {k : Nat} {L : Lower ζ ℓ k} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k L Γ u A R) (h₂ : Layer E k L Γ v B S) : R = S := by
  induction h₁ using Layer.rec
    (motive_2 := fun Γ u A x R _ => ∀ {v B S}, E[Γ] ⊢ ok → u = v →
      (E[Γ] ⊢ A ≡ B typ) → Shape E k L Γ v B x S → R = S)
    (motive_3 := fun {n} Γ j {m} σ {p} Ξ P _ =>
      ∀ {Θ : Ctx ζ ℓ 0 m} {τ : Subst ζ ℓ m n} {Q : Args ζ ℓ n p},
      E[Γ] ⊢ ok → E[Θ] ⊢ ok → E[Γ] ⊢ σ ≡ τ ⊣ Θ →
      TeleWF E (fun u => rank u ≤ j) Θ Ξ →
      Domains E k L Γ j τ Ξ Q → P = Q) generalizing v with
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
  | @ind n Γ ι η s ls ps is qs₁ _ W₁ hu hd₁ _ iho ihr _ _ _ hΓ he ht hs =>
    cases hs with
    | proof => exact (hu he).elim
    | @ind _ _ _ _ _ _ _ _ qs₂ _ W₂ _ hd₂ hr₂ =>
      have hd := (hE.entryWF η).block
      have hΘ := hd.paramClosedWF ls
      have hp : E[Γ] ⊢ qs₁ ≡ qs₂ ⊣ (E.get η).block.params{ls} :=
        Inductive.paramSubstEq (ht.ind_inj hE hΓ).2.1
      suffices W₁ = W₂ by rw [this]
      cases W₁
      cases W₂
      congr 1
      funext m Δ σ hσ t c
      have hστ := hp.comp hΓ hσ.typed
      refine ConstructorDomains.ext (iho hσ t c hσ.target hΘ hστ
        ((hd.ctors t c).ordinaryBound hu) (hd₂ hσ t c)) ?_
      intro fs hf₁ hf₂ r p Ξ hΞ
      have ht := ((hd.ctors t c).ordinaryBound hu).appendCtxWF hΘ
      have hw := (hd₁ hσ t c).typed hστ hf₁
      rw [← Ctx.instL_append] at ht hw
      exact ihr hσ t c fs hf₁ r hΞ hσ.target ht hw
        (hΞ.restrict ((hd.ctors t c).recursiveBound hu r)) (hr₂ hσ t c fs hf₂ r hΞ)
  | nil hp _ _ _ _ h₂ =>
    have .nil hq := h₂
    exact funext fun xs => propext (iff_of_true (hp xs) (hq xs))
  | snoc _ hp _ hr ih ihd hΓ hΘ hστ ht h₂ =>
    have .snoc ht ⟨_, _, hA⟩ := ht
    have .snoc _ hp' hd' hr' := h₂
    obtain rfl := ih hΓ hΘ hστ ht hp'
    funext xs
    cases xs using Fin.snocCases with
    | snoc xs a =>
      apply propext
      rw [hr, hr']
      apply and_congr_right
      intro hx
      have he := hA.substitution_congr (TeleWF.appendCtxWF ht hΘ) (hp.typed hστ hx)
      rw [ihd xs hx hΓ (.ofDefEq he) (hd' xs hx)]

theorem Layer.transport {k₁ k₂ : Nat} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k₁ (Normalisation.below E k₁) Γ u A R)
    (h₂ : Layer E k₂ (Normalisation.below E k₂) Γ v B S) : R = S :=
  (h₁.mono (le_max_left _ k₂)).unique hE hΓ he (h₂.mono (le_max_right _ _))

end Metalean.Normalisation
