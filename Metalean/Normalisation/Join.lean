/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Readback
public import Metalean.Typing.Env.Defs
import Metalean.Normalisation.Inductive.Model.FieldBounds
import Metalean.Typing.Inductive
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u v : Level ℓ} {A B C D : Expr ζ ℓ n} {R S : Candidates ζ ℓ n}

private theorem TypeNorm.heads {x : Form E ℓ n .normal} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : TypeNorm Γ A B u x) (ha : E[Γ] ⊢ A ↠ C) (hb : E[Γ] ⊢ B ↠ D) :
    E[Γ] ⊢ C ≡ D typ := by
  have h₁ := (ha.type_inv ht.left).1
  have h₂ := (hb.type_inv ht.right).1
  exact .ofDefEq ((h₁.defeq.symm.trans (ht.defeq hE hΓ)).trans h₂.defeq)

theorem Terms.conv (ht : E[Γ] ⊢ A ≡ B typ) : Terms E Γ A R = Terms E Γ B R := by
  funext a
  apply propext
  exact ⟨fun h => ⟨ht.conv h.typed, h.rel⟩, fun h => ⟨ht.symm.conv h.typed, h.rel⟩⟩

theorem FunctionTerms.congr {P₁ P₂ : Domain E Γ} {Q₁ Q₂ : Codomain E Γ}
    (hd : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
      P₁ hσ = P₂ hσ)
    (hc : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      (a : Expr ζ ℓ m), P₁ hσ a → Q₁ hσ a = Q₂ hσ a) :
    FunctionTerms P₁ Q₁ = FunctionTerms P₂ Q₂ := by
  obtain rfl : @P₁ = @P₂ := by funext m Δ σ hσ; exact hd hσ
  funext f
  apply propext
  exact ⟨fun h => ⟨h.head, fun {_ _ _} hσ {_} ha => (hc hσ _ ha) ▸ h.app hσ ha⟩,
    fun h => ⟨h.head, fun {_ _ _} hσ {_} ha => (hc hσ _ ha).symm ▸ h.app hσ ha⟩⟩

private theorem Shape.proof_eq {k : Nat} {L : Lower ζ ℓ k} {x : Form E ℓ n .normal}
    (h : Shape E k L Γ u A x R) (hu : u = .zero) : R = fun _ => True := by
  cases h with
  | proof => rfl
  | neutral hv | ind hv => exact (hv hu).elim
  | sort => exact (Level.succ_ne_zero _ hu).elim
  | pi hv => exact (hv ((Level.imax_eq_zero_iff _ _).mp hu)).elim
  | quot => exact (Level.max_one_ne_zero _ hu).elim

theorem Initial.typed {m p : Nat} {Ξ : Ctx ζ ℓ m (m + p)} {Δ : Ctx ζ ℓ m n}
    {Θ : Ctx ζ ℓ 0 m} {P : Level ℓ → Prop} (h : Initial Ξ Δ)
    (ht : TeleWF E P Θ Δ) : TeleWF E P Θ Ξ := by
  induction h with
  | refl => exact ht
  | snoc _ ih =>
    have .snoc ht _ := ht
    exact ih ht

theorem Domains.typed {k : Nat} {L : Lower ζ ℓ k} {m p j : Nat} {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)}
    {σ τ : Subst ζ ℓ m n} {P : Args ζ ℓ n p}
    {xs : Subst ζ ℓ p n} (hστ : E[Γ] ⊢ σ ≡ τ ⊣ Θ)
    (h : Domains E k L Γ j σ Ξ P) (hx : P xs) :
    E[Γ] ⊢ Fin.append σ xs ≡ Fin.append τ xs ⊣ Θ ++ Ξ := by
  induction h using Domains.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
  case nil => simpa using hστ
  case snoc _ _ hd hr ih _ =>
    cases xs using Fin.snocCases with
    | snoc xs a =>
      have ⟨hx, ha⟩ := (hr xs a).mp hx
      rw [Fin.append_snoc, Fin.append_snoc, ← Subst.extend, ← Subst.extend]
      exact SubstEq.extend ((hd xs hx).typed ha) (ih hστ hx)
  all_goals trivial

theorem Layer.unique {k : Nat} {L : Lower ζ ℓ k} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k L Γ u A R) (h₂ : Layer E k L Γ v B S) : R = S := by
  induction h₁ using Layer.rec
    (motive_2 := fun Γ u A x R _ => ∀ {v B S}, E[Γ] ⊢ ok → u = v →
      TypeNorm Γ A B u x → Shape E k L Γ v B x S → R = S)
    (motive_3 := fun {n} Γ j {m} σ {p} Ξ P _ =>
      ∀ {Θ : Ctx ζ ℓ 0 m} {τ : Subst ζ ℓ m n} {Q : Args ζ ℓ n p},
      E[Γ] ⊢ ok → E[Θ] ⊢ ok → E[Γ] ⊢ σ ≡ τ ⊣ Θ →
      TeleWF E (fun u => rank u ≤ j) Θ Ξ →
      Domains E k L Γ j τ Ξ Q → P = Q) generalizing v
  case intro ht _ ih =>
    have .intro ht' hs := h₂
    obtain rfl := ht.eq_of_typeEq hE hΓ (.id hΓ) he ht'
    obtain rfl := he.level_eq hE hΓ ht.typed ht'.typed
    rw [Terms.conv he, ih hΓ rfl ⟨ht, ht'⟩ hs]
  case proof he _ hs => exact (hs.proof_eq he.symm).symm
  case neutral hu _ _ _ _ he _ hs =>
    cases hs with
    | proof => exact (hu he).elim
    | neutral => rfl
  case sort he _ hs =>
    cases hs with
    | proof => exact (Level.succ_ne_zero _ he).elim
    | sort => rfl
  case pi hv ha _ _ ihd ihc _ _ _ hΓ he ht hs =>
    cases hs with
    | proof => exact (hv ((Level.imax_eq_zero_iff _ _).mp he)).elim
    | pi _ hb hd hc =>
      have ⟨hed, _, hec⟩ := (ht.heads hE hΓ ha hb).forallE_inj hE hΓ
      refine FunctionTerms.congr (fun hσ => ihd hσ hσ.target (hed.substitution hσ.typed) (hd hσ)) ?_
      intro m Δ σ hσ a ha
      apply ihc hσ a ha hσ.target
      · rw [ihd hσ hσ.target (hed.substitution hσ.typed) (hd hσ)] at ha
        exact hec.substitution (SubstEq.extend ((hd hσ).typed ha) hσ.typed)
      · rw [ihd hσ hσ.target (hed.substitution hσ.typed) (hd hσ)] at ha
        exact hc hσ a ha
  case quot ha _ ih _ _ _ hΓ he ht hs =>
    cases hs with
    | proof => exact (Level.max_one_ne_zero _ he).elim
    | quot hb hp =>
      have ⟨_, he, _⟩ := (ht.heads hE hΓ ha hb).quot_inj hE hΓ
      rw [ih hΓ (.ofDefEq he) hp]
  case ind n Γ ι η s ls ps is A W₁ qs₁ hu hp₁ hd₁ _ _ iho ihr _ _ _ hΓ he ht hs =>
    cases hs with
    | proof => exact (hu he).elim
    | @ind _ _ _ _ _ _ _ _ _ W₂ qs₂ _ hp₂ hd₂ hr₂ _ =>
      have hd := (hE.entryWF η).block
      have hΘ := hd.paramClosedWF ls
      have hp : E[Γ] ⊢ qs₁ ≡ qs₂ ⊣ (E.get η).block.params{ls} :=
        Inductive.paramSubstEq fun p => (hp₁ p).defeq hE hΓ (hp₂ p)
      have ho {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) (t c) :=
        iho hσ t c hσ.target hΘ (hp.comp hΓ hσ.typed)
          ((hd.ctors t c).ordinaryBound hu) (hd₂ hσ t c)
      have hw : W₁.Agree W₂ η ls := by
        refine ⟨ho, ?_⟩
        intro m Δ σ hσ t c fs hf r p Ξ hΞ
        have ht := ((hd.ctors t c).ordinaryBound hu).appendCtxWF hΘ
        have hw := (hd₁ hσ t c).typed (hp.comp hΓ hσ.typed) hf
        rw [← Ctx.instL_append] at ht hw
        have hf' := hf
        rw [ho hσ t c] at hf'
        exact ihr hσ t c fs hf r Ξ hΞ hσ.target ht hw
          (hΞ.typed ((hd.ctors t c).recursiveBound hu r)) (hr₂ hσ t c fs hf' r Ξ hΞ)
      have hacc : Accessible E η ls W₁ ps s = Accessible E η ls W₂ ps s :=
        funext fun a => propext ⟨Accessible.congr hw, Accessible.congr hw.symm⟩
      rw [hacc]
  case nil hp _ _ _ _ _ _ _ h₂ =>
    have .nil hq := h₂
    exact funext fun xs => propext (iff_of_true (hp xs) (hq xs))
  case snoc _ hp _ hr ih ihd _ _ _ hΓ hΘ hστ ht h₂ =>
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
    (h₁ : Layer E k₁ (Normalisation.below E k₁) Γ u A R)
    (h₂ : Layer E k₂ (Normalisation.below E k₂) Γ v A S) : R = S := by
  have ⟨_, ht⟩ := h₁.typeNorm
  exact (h₁.mono (le_max_left _ k₂)).unique hE hΓ (.ofDefEq ht.typed)
    (h₂.mono (le_max_right _ _))

end Metalean.Normalisation
