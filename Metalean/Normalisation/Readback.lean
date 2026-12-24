/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Denotation
public import Metalean.NormalForm.Evaluation
public import Metalean.Normalisation.Reducibility
public import Metalean.Typing.Env.Defs

import Metalean.SubjectReduction
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Normalisation

section Stability

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a A : Expr ζ ℓ n} {u v : Level ℓ}
  {k : Nat} {L : Lower ζ ℓ k} {R : Expr ζ ℓ n → Prop}

theorem NeutralTerms.map (hσ : Embedding E Γ Δ σ) :
    NeutralTerms E Γ a → NeutralTerms E Δ (a.subst σ)
  | ⟨ha, hz⟩ => ⟨ha.map hσ, hz.map hσ⟩

theorem QuotTerms.map {η : Head ζ .init_quot} {T : Expr ζ ℓ m → Prop}
    {α r : Nf E ℓ n}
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
      ∃ T, Shape E k L Δ u (A.subst σ) (x.rename hσ.index) T ∧ ∀ {a}, R a → T (a.subst σ)) generalizing m with
  | intro hr hc _ ih =>
    have ⟨_, hs, hm⟩ := ih hσ
    exact ⟨_, ⟨hr.map hσ, hc.map hσ, hs⟩, fun ha => ⟨ha.typed.substitution hσ.typed, hm ha.rel⟩⟩
  | proof => exact ⟨_, .proof, fun h => h⟩
  | neutral hu hσ => exact ⟨_, .neutral hu, fun ha => ha.map hσ⟩
  | sort hv hσ => exact ⟨_, .sort hv, fun ha => hl hv hσ ha⟩
  | @pi _ _ _ _ _ _ _ _ P Q hv hd hc _ _ _ Δ _ hσ =>
    let P' : Domain E Δ := fun hτ => P (hσ.comp hτ)
    let Q' : Codomain E Δ := fun hτ => Q (hσ.comp hτ)
    refine ⟨_, .pi (P := P') (Q := Q') hv ?_ ?_, ?_⟩
    · intro l Θ τ hτ
      simpa using hd (hσ.comp hτ)
    · intro l Θ τ hτ a ha
      simpa using hc (hσ.comp hτ) a ha
    · intro f hf
      have ⟨_, hh⟩ := hf.head
      refine ⟨⟨_, hh.map hσ⟩, ?_⟩
      intro l Θ τ hτ a ha
      simpa using hf.app (hσ.comp hτ) ha
  | quot _ ih hσ =>
    have ⟨_, hd, hm⟩ := ih hσ
    exact ⟨_, .quot hd, fun ha => ha.map hσ hm⟩
  | ind hu hb hd hc _ hσ =>
    refine ⟨_, .ind hu hb hd ?_, fun ha => ha.map hσ⟩
    intro l Θ τ hτ
    simpa [Extension.comp, Expr.subst] using hc (hσ.comp hτ)

namespace Reducible

theorem below_map (hv : rank v < k) (hσ : Embedding E Γ Δ σ)
    (h : below E k Γ v hv A) : below E k Δ v hv (A.subst σ) := by
  induction k using Nat.strong_induction_on generalizing n m v with
  | ind k ih =>
    rw [below_eq] at h ⊢
    have ⟨_, hr⟩ := h
    have ⟨_, ht, _⟩ := hr.map (fun hw => ih _ hv hw) hσ
    exact ⟨_, ht⟩

theorem map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊩ A : .sort u ∣ R) :
    ∃ T, E[Δ] ⊩ A.subst σ : .sort u ∣ T ∧ ∀ {a}, R a → T (a.subst σ) :=
  Layer.map below_map hσ h

end Reducible

variable {a' A' : Expr ζ ℓ n}

theorem NeutralTerms.expand (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A) :
    NeutralTerms E Γ a' → NeutralTerms E Γ a
  | ⟨ha, hz⟩ => ⟨.step hs he ha, hz⟩

theorem QuotTerms.expand {η : Head ζ .init_quot} {α r : Nf E ℓ n}
    (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A)
    (h : QuotTerms E Γ η u α r R a') : QuotTerms E Γ η u α r R a := by
  cases h with
  | neutral h => exact .neutral (h.expand hs he)
  | mk ha hd hr hb hp => exact .mk (.step hs he ha) hd hr hb hp

theorem Reducible.expand (hs : E[Γ] ⊢ A ↝ A') (he : E[Γ] ⊢ A ≡ A' : .sort u) :
    E[Γ] ⊩ A' : .sort u ∣ R → ∃ S, E[Γ] ⊩ A : .sort u ∣ S
  | ⟨hr, hc, hs'⟩ => ⟨_, .step hs he hr, hc, hs'⟩

theorem Layer.expand (h : Layer E k (Normalisation.below E k) Γ u A R)
    (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A) (ha : R a') : R a := by
  induction h using Layer.rec
    (motive_2 := fun Γ _ A _ R _ =>
      ∀ {a a'}, E[Γ] ⊢ a ↝ a' → E[Γ] ⊢ a ≡ a' : A → R a' → R a) with
  | intro hr _ _ ih => exact ⟨he.left, ih hs (.defeqDF hr.defeq he) ha.rel⟩
  | proof => trivial
  | neutral _ hs he ha | quot _ _ hs he ha | ind _ _ _ _ _ hs he ha => exact ha.expand hs he
  | sort _ hs he ha =>
    rw [below_eq] at ha ⊢
    have ⟨_, hr⟩ := ha
    exact hr.expand hs he
  | pi _ hd _ _ ih hs he hf =>
    have ⟨_, hh⟩ := hf.head
    refine ⟨⟨_, .step hs he hh⟩, ?_⟩
    intro m Δ σ hσ a ha
    have happ := (he.substitution hσ.typed).app ((hd hσ).typed ha)
    rw [Expr.inst_subst_lift] at happ
    exact ih hσ a ha (.app (hs.map hσ)) happ (hf.app hσ ha)

end Stability

section Join

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u v : Level ℓ} {A B : Expr ζ ℓ n} {R S : Expr ζ ℓ n → Prop}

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

private theorem Shape.proof_eq {k : Nat} {L : Lower ζ ℓ k} {x : Nf E ℓ n}
    (h : Shape E k L Γ u A x R) (hu : u = .zero) : R = fun _ => True := by
  cases h with
  | proof => rfl
  | neutral hv | ind hv => exact (hv hu).elim
  | sort => exact (Level.succ_ne_zero _ hu).elim
  | pi hv => exact (hv ((Level.imax_eq_zero_iff _ _).mp hu)).elim
  | quot => exact (Level.max_one_ne_zero _ hu).elim

private theorem CandidateFamily.amalgamate {D₁ D₂ : TypeFamily ζ ℓ}
    {P₁ P₂ : CandidateFamily ζ ℓ} (hE : EnvWF E)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A B u v},
      E[Δ] ⊢ ok → D₁ Δ A u → D₂ Δ B v → E[Δ] ⊢ A ≡ B typ →
      Terms E Δ A (P₁ Δ) = Terms E Δ B (P₂ Δ)) :
    ∃ Q : CandidateFamily ζ ℓ,
      (∀ {m} {Δ : Ctx ζ ℓ 0 m} {A u}, E[Δ] ⊢ ok → D₁ Δ A u → Terms E Δ A (Q Δ) = Terms E Δ A (P₁ Δ)) ∧
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A u}, E[Δ] ⊢ ok → D₂ Δ A u → Terms E Δ A (Q Δ) = Terms E Δ A (P₂ Δ) := by
  let Q : CandidateFamily ζ ℓ := fun Γ a =>
    (∃ A u, D₁ Γ A u ∧ Terms E Γ A (P₁ Γ) a) ∨
    (∃ B v, D₂ Γ B v ∧ Terms E Γ B (P₂ Γ) a)
  refine ⟨Q, ?_, ?_⟩
  · intro m Δ A u hΔ hd
    ext a
    refine ⟨fun h => ?_, fun h => ⟨h.typed, .inl ⟨A, u, hd, h⟩⟩⟩
    rcases h.rel with ⟨_, _, _, ha⟩ | ⟨_, _, hd', ha⟩
    · exact ⟨h.typed, ha.rel⟩
    · rw [he hΔ hd hd' (Defeq.uniqTy hE hΔ h.typed ha.typed)]
      exact ha
  · intro m Δ B v hΔ hd
    ext a
    refine ⟨fun h => ?_, fun h => ⟨h.typed, .inr ⟨B, v, hd, h⟩⟩⟩
    rcases h.rel with ⟨_, _, hd', ha⟩ | ⟨_, _, _, ha⟩
    · rw [← he hΔ hd' hd (Defeq.uniqTy hE hΔ ha.typed h.typed)]
      exact ha
    · exact ⟨h.typed, ha.rel⟩

theorem InductiveCandidate.unique {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Nf E ℓ n}
    {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
    {D₁ D₂ : TypeFamily ζ ℓ} {P₁ P₂ : CandidateFamily ζ ℓ} (hE : EnvWF E)
    (h₁ : InductiveCandidate E P₁ D₁ Γ A η s ls ps as)
    (h₂ : InductiveCandidate E P₂ D₂ Γ B η s ls ps as)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A B u v},
      E[Δ] ⊢ ok → D₁ Δ A u → D₂ Δ B v → E[Δ] ⊢ A ≡ B typ →
      Terms E Δ A (P₁ Δ) = Terms E Δ B (P₂ Δ)) :
    Accessible E P₁ Γ η s ls ps as = Accessible E P₂ Γ η s ls ps as := by
  have ⟨Q, ha, hb⟩ := CandidateFamily.amalgamate (D₁ := D₁) (D₂ := D₂) (P₁ := P₁) (P₂ := P₂) hE he
  exact (h₁.independent (Q := Q) ha).trans (h₂.independent (Q := Q) hb).symm

theorem Layer.unique {k : Nat} {L : Lower ζ ℓ k} (hE : EnvWF E)
    (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k L Γ u A R) (h₂ : Layer E k L Γ v B S) : R = S := by
  induction h₁ using Layer.rec
    (motive_2 := fun Γ u A x R _ => ∀ {v B S}, E[Γ] ⊢ ok → u = v →
      (E[Γ] ⊢ A ≡ B typ) → Shape E k L Γ v B x S → R = S) generalizing v with
  | intro hr hc _ ih =>
    have ⟨hr', hc', hs⟩ := h₂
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
  | ind hu _ _ hc₁ ih hΓ he ht hs =>
    cases hs with
    | proof => exact (hu he).elim
    | ind _ _ hd₂ hc₂ =>
      simpa [Embedding.id, Extension.id] using
        (hc₁ (.id hΓ)).unique hE (hc₂ (.id hΓ)) (fun hw h₁ h₂ e => ih hw h₁ hw e (hd₂ hw h₂))

theorem Layer.transport {k₁ k₂ : Nat} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : Layer E k₁ (Normalisation.below E k₁) Γ u A R)
    (h₂ : Layer E k₂ (Normalisation.below E k₂) Γ v B S) : R = S :=
  (h₁.mono (le_max_left _ k₂)).unique hE hΓ he (h₂.mono (le_max_right _ _))

theorem Layer.terms_eq {k : Nat} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : Layer E k (Normalisation.below E k) Γ u A R) :
    Terms E Γ A (fun a => ∃ B, E[Γ] ⊩ a : B) = R := by
  ext a
  refine ⟨fun ha => ?_, fun ha => ⟨h.typed ha, A, h.reducible, ha⟩⟩
  have ⟨_, hb, hx⟩ := ha.rel
  rw [h.transport hE hΓ (Defeq.uniqTy hE hΓ ha.typed (hb.typed hx)) hb]
  exact hx

end Join

section Iota

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {xs : Fin (ι.nindices s) → Nf E ℓ n}

theorem Represents.indices
    (hΓ : E[Γ] ⊢ ok) (hI : InductiveWF E (E.get η).block)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hi₁ : ∀ i, Represents Γ (is₁ i) ((E.get η).block.indexType ls s ps is₁ i) (xs i))
    (hi₂ : ∀ i, Represents Γ (is₂ i) ((E.get η).block.indexType ls s ps is₂ i) (xs i))
    (i : Fin (ι.nindices s)) :
    E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps is₁ i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ht := Inductive.indexType_congrLt hI i hp
      (fun j => ((hi₁ j).sound (.id hΓ)).left) ih
    exact (hi₁ i).defeq hΓ ((hi₂ i).conv ht.symm)

variable {F : Eliminator ζ ℓ n ι} {c : Fin (ι.nctors s)}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ n}
  {a : Expr ζ ℓ n}

theorem iota {A : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ F.apply s is₁ a : A)
    (ha : E[Γ] ⊢ a ≡ F.args.ctor s c fs rs : F.args.ind s is₁) :
    E[Γ] ⊢ F.apply s is₁ a ≡ F.iotaRhs E s c fs rs : A := by
  have ⟨hp, hi, hP, hh, hr, hm, hc, hq, hj, _⟩ := Defeq.recr_typed (F := F) hE hΓ ht
  have he := Defeq.recr (F₁ := F) (F₂ := F) ⟨rfl, rfl, hp, hi⟩ rfl hP hh rfl hr hm hc hq hj ha
  have he' := ht.recr_result.symm.conv he
  exact he'.trans (WHRed.iota_defeq (F := F) hE hΓ he'.right)

theorem transport {A : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hz : (E.get F.args.head).block.level{F.args.levels} = .zero)
    (ht : E[Γ] ⊢ F.apply s is₁ a : A)
    (hi : ∀ i, Represents Γ (is₁ i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params is₁ i) (xs i))
    (hj : ∀ i, Represents Γ (F.targetIndices E s c fs i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params
        (F.targetIndices E s c fs) i) (xs i))
    (hc : E[Γ] ⊢ F.args.ctor s c fs rs : F.args.ind s (F.targetIndices E s c fs)) :
    E[Γ] ⊢ F.apply s is₁ a ≡ F.iotaRhs E s c fs rs : A := by
  have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := Defeq.recr_typed (F := F) hE hΓ ht
  have he := Represents.indices hΓ (hE.entryWF F.args.head).block hp hi hj
  have h := Defeq.indDF (a₁ := F.args) (a₂ := F.args) rfl rfl hp ha he
  have hp' := h.left
  rw [hz] at hp'
  exact iota (F := F) hE hΓ ht (.proofIrrel hp' hm (.defeqDF h.symm hc))

end Iota

section Readback

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A T f f₀ : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u v : Level ℓ}
  {d : Nf E ℓ n} {c f' : Nf E ℓ (n + 1)}

theorem Heads.readback {a b : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ d : .sort u)
    (ha : E[Γ] ⊢ a : A) (hh : E[Γ] ⊢ a ↠ b)
    (hc : E[Γ] ⊢ b : T → ∃ y, E[Γ] ⊢ b ⇓ᵥ y : T) :
    ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have hb := (hh.here hE hΓ ha).conv (.ofDefEq et.defeq)
  have ⟨_, hy⟩ := hc hb.defeq.right
  exact ⟨_, .term hu et ct hb hy⟩

theorem Normalises.eta {w : Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ T ↠ .forallE A B : .sort u)
    (ct : E[Γ] ⊢ .forallE A B ⇓ᵥ .forallE d c : .sort u)
    (hd : E[Γ] ⊢ A ⇓ d : .sort w)
    (hf : E[Γ] ⊢ f : T) (hf₀ : E[Γ] ⊢ f ↠ f₀)
    (hb : E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ⇓ f' : B) :
    E[Γ] ⊢ f ⇓ .lam d f' : T := by
  have hA : E[Γ] ⊢ A typ := ⟨w, hd.typed⟩
  have ef := (hf₀.here hE hΓ hf).conv (.ofDefEq et.defeq)
  have hw := ef.defeq.right.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  have ha := hw.app (CtxWF.varLast (hΓ.snoc hA))
  rw [Expr.inst_wkFrom_last] at ha
  have hs := (hf₀.map (.wk hΓ hA)).reduct.1
  simp only [Expr.subst_wk] at hs
  refine .term hu et ct ef (.lam ef.defeq.right ef.reduct.2 hd (hb.tail ?_ ha))
  exact hs.lift (fun g => Expr.app g (.var (Fin.last n))) (fun _ _ => Step.app)

theorem Neutral.projection {ι : IndSig} {b : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {is : Subst ζ ℓ (ι.nindices s) n}
    {a : Expr ζ ℓ n} {z : Neu E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Projectible ι s c) (f : (ι.ctors s c).Field)
    (ht : E[Γ] ⊢ A ↠ b.ind s is : .sort u) (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ .proj f.index a ⇓ₙₑ .proj f.index z : h.projectionType E b f a := by
  rw [h.indices_eq is] at ht
  have ⟨hp, hi, _⟩ := Defeq.ind_typed (a := b) hE hΓ ht.defeq.right
  have hd := h.projection_congr hE (.id hΓ) f ⟨rfl, rfl, hp, hi⟩ (.defeqDF ht.defeq (ha.typed hE hΓ))
  exact .proj h rfl ha ht hd.regular

structure Readback (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (P : Expr ζ ℓ n → Prop) : Prop where
  reify : ∀ {a}, P a → ∃ x : Nf E ℓ n, E[Γ] ⊢ a ⇓ x : A
  reflectAt : ∀ {a z B}, E[Γ] ⊢ a : A → E[Γ] ⊢ a ⇓ₙₑ z : B →
    B = A ∨ ElimTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ B → P a

end Readback

section Reflection

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a A T : Expr ζ ℓ n}
  {z : Neu E ℓ n} {x : Nf E ℓ n} {u v : Level ℓ}

namespace Neutral

theorem heads (h : E[Γ] ⊢ a ⇓ₙₑ z : A) : E[Γ] ⊢ a ↠ a :=
  .refl (.ne h.whne)

theorem neutral (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : NeutralTerms E Γ a :=
  ⟨ha.heads, ha⟩

theorem sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hs : E[Γ] ⊢ A ↠ .sort v : .sort (.succ v))
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : E[Γ] ⊢ a ⇓ .ne z : .sort v := by
  refine normal_type (.defeqDF hs.defeq (ha.typed hE hΓ)) (.ne ha.whne) ?_
  exact .ne .sort (by intro _ _ h; cases h) (by intros; contradiction) ha.whne ha
    (.ofDefEq hs.defeq) (by intro u hu; cases hu; exact hs)

end Neutral

theorem Rigid.canonical {Γ : Ctx ζ ℓ 0 n} (h : Rigid x) (hc : E[Γ] ⊢ T ⇓ᵥ x : .sort u)
    (he : E[Γ] ⊢ a ⇓ₙₑ z : A) (ht : E[Γ] ⊢ A ≡ T typ) :
    E[Γ] ⊢ a ⇓ᵥ .ne z : T := by
  have hw := he.whne
  cases h with
  | ne =>
    cases hc with
    | ne _ _ _ hn =>
      exact .ne (.ne hn) (by intro _ _ h; subst T; cases hn)
        (by intros; subst T; cases hn) hw he ht (by intros; subst T; cases hn)
  | quot =>
    cases hc
    exact .ne .quot nofun nofun hw he ht nofun
  | ind hs =>
    cases hc
    exact .ne .ind nofun (by intros; cases ‹Expr.ind .. = _›; apply hs)
      hw he ht nofun

theorem NeutralTerms.readback (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (hx : Rigid x) (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ x : .sort u)
    (ha : E[Γ] ⊢ a : A) (hn : NeutralTerms E Γ a) : ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have ⟨hh, hz⟩ := hn
  exact hh.readback hE hΓ hu et ct ha fun hb =>
    ⟨_, hx.canonical ct hz (Defeq.uniqTy hE hΓ (hz.typed hE hΓ) hb)⟩

variable {k : Nat} {P : Expr ζ ℓ n → Prop}

private theorem Readback.reflect (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : Readback (E := E) Γ A P) (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : P a :=
  h.reflectAt (ha.typed hE hΓ) ha (.inl rfl)

private theorem Readback.terms (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ A ⇓ x : .sort u)
    (hr : ∀ {a}, Terms E Γ A P a → ∃ y : Nf E ℓ n, E[Γ] ⊢ a ⇓ y : A)
    (hf : ∀ {a z B}, E[Γ] ⊢ a : A → E[Γ] ⊢ a ⇓ₙₑ z : B → E[Γ] ⊢ B ⇓ x : .sort u →
      B = A ∨ ElimTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ B → P a) :
    Readback (E := E) Γ A (Terms E Γ A P) := by
  refine ⟨hr, fun ha hn hb => ⟨ha, hf ha hn ?_ hb⟩⟩
  rcases hb with rfl | hb
  · exact ht
  have ⟨_, _, hm⟩ := ElimType.closed.normal hΓ hb
  have he := Defeq.uniqTy hE hΓ ha (hn.typed hE hΓ)
  obtain ⟨rfl, hy⟩ := ht.of_typeEq hE hΓ he ⟨_, hm⟩
  exact hy

variable (hE : EnvWF E)
include hE

private theorem Layer.readback (h : Layer E k (Normalisation.below E k) Γ u A P)
    (hΓ : E[Γ] ⊢ ok) : Readback (E := E) Γ A P := by
  induction h using Layer.rec
    (motive_2 := fun Γ u T x P _ => ∀ {A}, E[Γ] ⊢ ok → E[Γ] ⊢ A ↠ T : .sort u →
      E[Γ] ⊢ T ⇓ᵥ x : .sort u → Readback (E := E) Γ A (Terms E Γ A P)) with
  | intro et ct _ ih => exact ih hΓ et ct
  | proof hΓ et ct =>
    exact .terms hE hΓ (et.normal_type ct) (fun ha => ⟨_, .proof ha.typed et ct⟩)
      (fun _ _ _ _ => trivial)
  | neutral hu hΓ et ct =>
    exact .terms hE hΓ (et.normal_type ct) (fun ha => ha.rel.readback hE hΓ hu .ne et ct ha.typed)
      (fun _ ha _ _ => ha.neutral)
  | quot _ _ hΓ et ct =>
    refine .terms hE hΓ (et.normal_type ct) (fun ha => ?_) fun _ ha _ _ => .neutral ha.neutral
    cases ha.rel with
    | neutral hn => exact hn.readback hE hΓ (Level.max_one_ne_zero _) .quot et ct ha.typed
    | mk hh hα hr hb =>
      exact hh.readback hE hΓ (Level.max_one_ne_zero _) et ct ha.typed fun hm =>
        ⟨_, .quotMk hα hr hb hm⟩
  | ind hu hb hd hi _ hΓ et ct =>
    have hc := hi (.id hΓ)
    simp [Embedding.id, Extension.id] at hc
    apply Readback.terms hE hΓ (et.normal_type ct)
    · intro a ha
      have ⟨_, hh⟩ := ha.rel.head
      exact hh.readback hE hΓ hu et ct ha.typed fun ht =>
        hc.canonical ht hh.reduct.2 (ha.rel.heads hh)
    intro a z B ht hn hm hB
    rcases hB with rfl | hB
    · have hs := hc.elim.mono (D' := fun _ _ _ => True) (fun _ _ => trivial) (fun _ _ => rfl)
      exact .neutral hn.heads hm hn (fun _ => ⟨_, _, et, .refl .ind et.defeq.right, hs⟩)
    have ⟨_, hr, _⟩ := hm.type_inv
    rw [hc.independent (Q := fun Γ a => ∃ A, E[Γ] ⊩ a : A) (fun hw h => (hd hw h).terms_eq hE hw)]
    exact .neutral hn.heads hm hn (fun _ => ⟨_, _, hr, hr, hB⟩)
  | sort _ hΓ et ct =>
    rw [below_eq]
    apply Readback.terms hE hΓ (et.normal_type ct)
    · intro a ha
      have ⟨_, hr, hc, _⟩ := ha.rel
      exact ⟨_, .term (Level.succ_ne_zero _) et ct hr hc⟩
    intro a z B ht hn hm _
    have ⟨_, hr, hc⟩ := hm.type_inv
    cases hc with
    | sort => exact Reducible.neutral (hn.sort hE hΓ hr)
  | @pi n Γ u v A B d c P Q hv hd _ ihd ihc T hΓ et ct =>
    apply Readback.terms hE hΓ (et.normal_type ct)
    · intro f hf
      have hu := (Level.imax_eq_zero_iff u v).not.mpr hv
      generalize Level.imax u v = w at hu et ct
      cases ct with
      | pi ha hB =>
        let hw := Embedding.wk hΓ ⟨_, ha.typed⟩
        have hx := (ihd hw hw.target).reflect hE hw.target (a := .var (Fin.last n)) (z := .var (Fin.last n))
          (by simpa [Expr.subst_wk] using Neutral.var (hw.target.get (Fin.last n)))
        have ⟨_, hb⟩ := (ihc hw _ hx hw.target).reify (hf.rel.app hw hx)
        have ⟨_, hh⟩ := hf.rel.head
        exact ⟨_, .eta hE hΓ hu et (.pi ha hB) ha hf.typed hh (by simpa [Expr.subst_wk] using hb)⟩
    intro f z U ht hf hm hu
    refine ⟨⟨_, hf.heads⟩, fun {_ Δ σ} hσ {a} ha => ?_⟩
    have hx := (hd hσ).typed ha
    have hfa := ((TypeEq.ofDefEq et.defeq).conv ht).substitution hσ.typed
    rw [Expr.subst] at hfa
    have hfa' := hfa.app hx
    rw [Expr.inst_subst_lift] at hfa'
    have ⟨_, hr, hc⟩ := hm.type_inv
    have hz := (Level.imax_eq_zero_iff u v).not.mpr hv
    generalize Level.imax u v = w at hr hc hz et
    cases hc with
    | @pi _ _ A' B' _ _ _ _ _ _ =>
      have hr' := hr.map hσ
      rw [Expr.subst] at hr'
      have harg : (∃ y, E[Δ] ⊢ a ⇓ y : A'.subst σ) ∧
          ((B'.subst σ.lift).inst a = B.subst (σ.extend a) ∨
            ElimTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Δ ((B'.subst σ.lift).inst a)) := by
        rcases hu with rfl | hu
        · cases hr.unique et
          exact ⟨(ihd hσ hσ.target).reify ha, .inl (Expr.inst_subst_lift ..)⟩
        have he := Defeq.uniqTy hE hΓ ht (hf.typed hE hΓ)
        have he' := (TypeEq.ofDefEq et.defeq.symm).trans (he.trans (.ofDefEq hr.defeq))
        have hd' := (he'.forallE_inj hE hΓ).1.substitution hσ.typed
        have ⟨_, happ⟩ := ElimType.closed.app hσ.target (ElimType.closed.map hσ hu) hr' hz
        exact (happ a ⟨hd'.conv hx, _, (hd hσ).reducible, ha⟩).imp_right Or.inr
      have ⟨⟨_, hn⟩, hb⟩ := harg
      have ⟨_, _, _, hc, _⟩ := hr'.defeq.right.forallE_ty_inv
      have he := Neutral.app (hf.map hσ) hr' hn
        ⟨_, hc.substitution (SubstEq.extend (by simpa using hn.typed) (SubstWF.id hσ.target))⟩
      exact (ihc hσ a ha hσ.target).reflectAt hfa' he hb

theorem Layer.reify (hΓ : E[Γ] ⊢ ok)
    (h : Layer E k (Normalisation.below E k) Γ u A P) (ha : P a) :
    ∃ x : Nf E ℓ n, E[Γ] ⊢ a ⇓ x : A :=
  (h.readback hE hΓ).reify ha

theorem Layer.reflect (hΓ : E[Γ] ⊢ ok) (h : Layer E k (Normalisation.below E k) Γ u A P)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : P a :=
  (h.readback hE hΓ).reflect hE hΓ ha

theorem Layer.reflectAt {B : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (h : Layer E k (Normalisation.below E k) Γ u A P) (ht : E[Γ] ⊢ a : A)
    (hn : E[Γ] ⊢ a ⇓ₙₑ z : B)
    (hb : ElimTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ B) : P a :=
  (h.readback hE hΓ).reflectAt ht hn (.inr hb)

end Reflection

end Metalean.Normalisation
