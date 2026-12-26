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

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}

section Stability

variable {σ : Subst ζ ℓ n m} {a A : Expr ζ ℓ n} {u v : Level ℓ}
  {k : Nat} {L : LowerUniverses ζ ℓ k} {R : Expr ζ ℓ n → Prop}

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

theorem ReducibleAt.map
    (hl : ∀ {n m} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
      {v : Level ℓ} {a} (hv : rank v < k), Embedding E Γ Δ σ →
      L Γ v hv a → L Δ v hv (a.subst σ))
    (hσ : Embedding E Γ Δ σ) (h : ReducibleAt E k L Γ u A R) :
    ∃ T, ReducibleAt E k L Δ u (A.subst σ) T ∧ ∀ {a}, R a → T (a.subst σ) := by
  induction h generalizing m with
  | proof ht hc =>
    exact ⟨_, .proof (ht.map hσ) (hc.map hσ), fun ha =>
      ⟨ha.typed.substitution hσ.typed, trivial⟩⟩
  | neutral ht hc hu =>
    exact ⟨_, .neutral (ht.map hσ) (hc.map hσ) hu, fun ha =>
      ⟨ha.typed.substitution hσ.typed, ha.rel.map hσ⟩⟩
  | sort hv ht =>
    exact ⟨_, .sort hv (ht.map hσ), fun ha => ⟨ha.typed.substitution hσ.typed, hl hv hσ ha.rel⟩⟩
  | @pi _ _ _ _ _ _ _ _ _ P Q ht hn hv hd hc _ _ =>
    let P' : DomainCandidate E Δ := fun hτ => P (hσ.comp hτ)
    let Q' : CodomainCandidate E Δ := fun hτ => Q (hσ.comp hτ)
    refine ⟨_, .pi (P := P') (Q := Q') (ht.map hσ) (hn.map hσ) hv ?_ ?_, ?_⟩
    · intro l Θ τ hτ
      simpa using hd (hσ.comp hτ)
    · intro l Θ τ hτ a ha
      simpa using hc (hσ.comp hτ) a ha
    · intro f hf
      have ⟨_, hh⟩ := hf.rel.head
      refine ⟨hf.typed.substitution hσ.typed, ⟨_, hh.map hσ⟩, ?_⟩
      intro l Θ τ hτ a ha
      simpa using hf.rel.app (hσ.comp hτ) ha
  | quot ht hc _ ih =>
    have ⟨_, hd, hm⟩ := ih hσ
    exact ⟨_, .quot (ht.map hσ) (hc.map hσ) hd, fun ha =>
      ⟨ha.typed.substitution hσ.typed, ha.rel.map hσ hm⟩⟩
  | ind ht hn hu hb hd hc _ =>
    refine ⟨_, .ind (ht.map hσ) (hn.map hσ) hu hb hd ?_, fun ha =>
      ⟨ha.typed.substitution hσ.typed, ha.rel.map hσ⟩⟩
    intro l Θ τ hτ
    simpa [Extension.comp, Expr.subst] using hc (hσ.comp hτ)

namespace Reducible

theorem lowerUniverses_map (hv : rank v < k) (hσ : Embedding E Γ Δ σ)
    (h : lowerUniverses E k Γ v hv A) : lowerUniverses E k Δ v hv (A.subst σ) := by
  induction k using Nat.strong_induction_on generalizing n m v with
  | ind k ih =>
    rw [lowerUniverses_eq] at h ⊢
    have ⟨_, hr⟩ := h
    have ⟨_, ht, _⟩ := hr.map (fun hw => ih _ hv hw) hσ
    exact ⟨_, ht⟩

theorem map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊩ A : .sort u ∣ R) :
    ∃ T, E[Δ] ⊩ A.subst σ : .sort u ∣ T ∧ ∀ {a}, R a → T (a.subst σ) :=
  ReducibleAt.map lowerUniverses_map hσ h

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

theorem Reducible.expand (hs : E[Γ] ⊢ A ↝ A') (he : E[Γ] ⊢ A ≡ A' : .sort u)
    (h : E[Γ] ⊩ A' : .sort u ∣ R) : ∃ S, E[Γ] ⊩ A : .sort u ∣ S := by
  cases h with
  | proof ht hc => exact ⟨_, ReducibleAt.proof (.step hs he ht) hc⟩
  | neutral ht hc hu => exact ⟨_, ReducibleAt.neutral (.step hs he ht) hc hu⟩
  | sort hv ht => exact ⟨_, ReducibleAt.sort hv (.step hs he ht)⟩
  | pi ht hc hv hd hb => exact ⟨_, ReducibleAt.pi (.step hs he ht) hc hv hd hb⟩
  | quot ht hc hd => exact ⟨_, ReducibleAt.quot (.step hs he ht) hc hd⟩
  | ind ht hc hu hb hd hi => exact ⟨_, ReducibleAt.ind (.step hs he ht) hc hu hb hd hi⟩

theorem ReducibleAt.expand (h : ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A R)
    (hs : E[Γ] ⊢ a ↝ a') (he : E[Γ] ⊢ a ≡ a' : A) (ha : R a') : R a := by
  induction h with
  | proof => exact ⟨he.left, trivial⟩
  | neutral | quot | ind => exact ⟨he.left, ha.rel.expand hs he⟩
  | sort _ ht =>
    have hb := ha.rel
    rw [lowerUniverses_eq] at hb
    have ⟨_, hr⟩ := hb
    rw [lowerUniverses_eq]
    exact ⟨he.left, hr.expand hs (.defeqDF ht.defeq he)⟩
  | pi ht _ _ hd _ _ ih =>
    have ⟨_, hh⟩ := ha.rel.head
    refine ⟨he.left, ⟨_, .step hs he hh⟩, ?_⟩
    intro m Δ σ hσ a hx
    have happ := ((Defeq.defeqDF ht.defeq he).substitution hσ.typed).app ((hd hσ).typed hx)
    rw [Expr.inst_subst_lift] at happ
    exact ih hσ a hx (.app (hs.map hσ)) happ (ha.rel.app hσ hx)

end Stability

section Join

variable {u v : Level ℓ} {A B : Expr ζ ℓ n} {R S : Expr ζ ℓ n → Prop}

theorem FunctionTerms.congr {P₁ P₂ : DomainCandidate E Γ} {Q₁ Q₂ : CodomainCandidate E Γ}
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

theorem InductiveCandidate.unique {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Nf E ℓ n}
    {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
    {D₁ D₂ : TypeFamily ζ ℓ} {P₁ P₂ : CandidateFamily ζ ℓ} (hE : E ⊢ ok)
    (h₁ : InductiveCandidate E P₁ D₁ Γ A η s ls ps as)
    (h₂ : InductiveCandidate E P₂ D₂ Γ B η s ls ps as)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A B u v},
      E[Δ] ⊢ ok → D₁ Δ A u → D₂ Δ B v → E[Δ] ⊢ A ≡ B typ →
      TypedTerms E Δ A (P₁ Δ) = TypedTerms E Δ B (P₂ Δ)) :
    AccessibleInductive E P₁ Γ η s ls ps as = AccessibleInductive E P₂ Γ η s ls ps as := by
  let Q : CandidateFamily ζ ℓ := fun Γ a =>
    (∀ {A u}, D₁ Γ A u → E[Γ] ⊢ a : A → P₁ Γ a) ∧
    (∀ {B v}, D₂ Γ B v → E[Γ] ⊢ a : B → P₂ Γ a)
  refine (h₁.independent (Q := Q) ?_).trans (h₂.independent (Q := Q) ?_).symm
  · intro m Δ A u hΔ hd a
    refine ⟨fun h => ⟨h.typed, h.rel.1 hd h.typed⟩,
      fun h => ⟨h.typed, fun _ _ => h.rel, fun {_ _} hd' ht => ?_⟩⟩
    exact ((congrFun (he hΔ hd hd' (Defeq.uniqTy hE hΔ h.typed ht)) a).mp h).rel
  · intro m Δ B v hΔ hd a
    refine ⟨fun h => ⟨h.typed, h.rel.2 hd h.typed⟩,
      fun h => ⟨h.typed, fun {_ _} hd' ht => ?_, fun _ _ => h.rel⟩⟩
    exact ((congrFun (he hΔ hd' hd (Defeq.uniqTy hE hΔ ht h.typed)) a).mpr h).rel

theorem ReducibleAt.unique {k₁ k₂ : Nat} {L₁ : LowerUniverses ζ ℓ k₁}
    {L₂ : LowerUniverses ζ ℓ k₂} (hE : E ⊢ ok)
    (hl : ∀ {m} (Δ : Ctx ζ ℓ 0 m) (w : Level ℓ) (h₁ : rank w < k₁) (h₂ : rank w < k₂),
      L₁ Δ w h₁ = L₂ Δ w h₂)
    (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : ReducibleAt E k₁ L₁ Γ u A R) (h₂ : ReducibleAt E k₂ L₂ Γ v B S) : R = S := by
  induction h₁ generalizing v <;> rw [TypedTerms.conv he]
  case proof ht _ =>
    have ⟨_, hb⟩ := h₂.normalises
    have hu := he.level_eq hE hΓ ht.defeq.left hb.typed
    cases h₂ with
    | proof => rfl
    | neutral _ _ hv | ind _ _ hv => exact (hv hu.symm).elim
    | sort => exact (Level.succ_ne_zero _ hu.symm).elim
    | pi _ _ hv => exact (hv ((Level.imax_eq_zero_iff _ _).mp hu.symm)).elim
    | quot => exact (Level.max_one_ne_zero _ hu.symm).elim
  case' neutral ht hc hz => have ha := ht.normal_type hc
  case' sort w _ ht =>
    have ha := ht.normal_type .sort
    have hz := Level.succ_ne_zero w
  case' pi u w _ _ _ _ _ _ ht hc hw _ _ ihd ihc =>
    have ha := ht.normal_type hc
    have hz := mt (Level.imax_eq_zero_iff u w).mp hw
  case' quot u _ ht hc _ ih =>
    have ha := ht.normal_type hc
    have hz := Level.max_one_ne_zero u
  case' ind ht hc hz _ _ hi ih => have ha := ht.normal_type hc
  all_goals
    cases h₂
    case proof hr => exact (hz (he.level_eq hE hΓ ha.typed hr.defeq.left)).elim
    case' neutral cr hr => cases (ha.typeEq_iff hE hΓ (hr.normal_type cr)).mp he
    case' sort hr => cases (ha.typeEq_iff hE hΓ (hr.normal_type .sort)).mp he
    case' pi cr hd hb hr => cases (ha.typeEq_iff hE hΓ (hr.normal_type cr)).mp he
    case' quot cr hp hr => cases (ha.typeEq_iff hE hΓ (hr.normal_type cr)).mp he
    case' ind hd _ _ _ _ _ _ cr hi' hr => cases (ha.typeEq_iff hE hΓ (hr.normal_type cr)).mp he
  case neutral.neutral => rfl
  case sort.sort => exact congrArg _ (hl _ _ _ _)
  case pi.pi =>
    have e := (TypeEq.ofDefEq ht.defeq.symm).trans (he.trans (.ofDefEq hr.defeq))
    have ⟨hed, _, hec⟩ := e.forallE_inj hE hΓ
    apply congrArg
    refine FunctionTerms.congr (fun hσ => ihd hσ hσ.target (hed.substitution hσ.typed) (hd hσ)) ?_
    intro m Δ σ hσ a ha₁ ha₂
    exact ihc hσ a ha₁ hσ.target (hec.substitution (SubstEq.extend ((hd hσ).typed ha₂) hσ.typed))
      (hb hσ a ha₂)
  case quot.quot =>
    have e := (TypeEq.ofDefEq ht.defeq.symm).trans (he.trans (.ofDefEq hr.defeq))
    have ⟨_, ea, _⟩ := e.quot_inj hE hΓ
    rw [ih hΓ (.ofDefEq ea) hp]
  case ind.ind =>
    apply congrArg
    simpa [Embedding.id, Extension.id] using
      (hi (.id hΓ)).unique hE (hi' (.id hΓ)) (fun hw h₁ h₂ e => ih hw h₁ hw e (hd hw h₂))

theorem ReducibleAt.transport {k₁ k₂ : Nat} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (he : E[Γ] ⊢ A ≡ B typ)
    (h₁ : ReducibleAt E k₁ (Normalisation.lowerUniverses E k₁) Γ u A R)
    (h₂ : ReducibleAt E k₂ (Normalisation.lowerUniverses E k₂) Γ v B S) : R = S :=
  h₁.unique hE (fun _ _ _ _ => by rw [lowerUniverses_eq, lowerUniverses_eq]) hΓ he h₂

theorem ReducibleAt.terms_iff {k : Nat} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A R) (a : Expr ζ ℓ n) :
    TypedTerms E Γ A (fun a => ∃ B, E[Γ] ⊩ a : B) a ↔ R a := by
  refine ⟨fun ha => ?_, fun ha => ⟨h.typed ha, A, h.reducible, ha⟩⟩
  have ⟨_, hb, hx⟩ := ha.rel
  rw [h.transport hE hΓ (Defeq.uniqTy hE hΓ ha.typed (hb.typed hx)) hb]
  exact hx

end Join

section Iota

variable {ι : IndSig} {s : Fin ι.nsorts}
  {is₁ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {xs : Fin (ι.nindices s) → Nf E ℓ n}
  {F : Eliminator ζ ℓ n ι} {c : Fin (ι.nctors s)}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ n}
  {a : Expr ζ ℓ n}

theorem iota {A : Expr ζ ℓ n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ F.apply s is₁ a : A)
    (ha : E[Γ] ⊢ a ≡ F.args.ctor s c fs rs : F.args.ind s is₁) :
    E[Γ] ⊢ F.apply s is₁ a ≡ F.iotaRhs E s c fs rs : A := by
  have ⟨hp, hi, hP, hh, hr, hm, hc, hq, hj, _⟩ := Defeq.recr_typed hE hΓ ht
  have he := Defeq.recr ⟨rfl, rfl, hp, hi⟩ rfl hP hh rfl hr hm hc hq hj ha
  have he' := ht.recr_result.symm.conv he
  exact he'.trans (WHRed.iota_defeq hE hΓ he'.right)

theorem transport {A : Expr ζ ℓ n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hz : (E.get F.args.head).block.level{F.args.levels} = .zero)
    (ht : E[Γ] ⊢ F.apply s is₁ a : A)
    (hi : ∀ i, Represents Γ (is₁ i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params is₁ i) (xs i))
    (hj : ∀ i, Represents Γ (F.targetIndices E s c fs i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params
        (F.targetIndices E s c fs) i) (xs i))
    (hc : E[Γ] ⊢ F.args.ctor s c fs rs : F.args.ind s (F.targetIndices E s c fs)) :
    E[Γ] ⊢ F.apply s is₁ a ≡ F.iotaRhs E s c fs rs : A := by
  have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := Defeq.recr_typed hE hΓ ht
  have h := Defeq.indDF rfl rfl hp ha (fun i => (hi i).defeqAt hE hΓ (hj i))
  have hp' := h.left
  rw [hz] at hp'
  exact iota hE hΓ ht (.proofIrrel hp' hm (.defeqDF h.symm hc))

end Iota

section Readback

variable {A T f f₀ : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {u v : Level ℓ}
  {d : Nf E ℓ n} {c f' : Nf E ℓ (n + 1)}

theorem Heads.readback {a b : Expr ζ ℓ n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ d : .sort u)
    (ha : E[Γ] ⊢ a : A) (hh : E[Γ] ⊢ a ↠ b)
    (hc : E[Γ] ⊢ b : T → ∃ y, E[Γ] ⊢ b ⇓ᵥ y : T) :
    ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have hb := (hh.typed hE hΓ ha).conv (.ofDefEq et.defeq)
  have ⟨_, hy⟩ := hc hb.defeq.right
  exact ⟨_, .term hu et ct hb hy⟩

theorem Normalises.eta {w : Level ℓ} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (et : E[Γ] ⊢ T ↠ .forallE A B : .sort u)
    (ct : E[Γ] ⊢ .forallE A B ⇓ᵥ .forallE d c : .sort u)
    (hd : E[Γ] ⊢ A ⇓ d : .sort w)
    (hf : E[Γ] ⊢ f : T) (hf₀ : E[Γ] ⊢ f ↠ f₀)
    (hb : E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ⇓ f' : B) :
    E[Γ] ⊢ f ⇓ .lam d f' : T := by
  have hA : E[Γ] ⊢ A typ := ⟨w, hd.typed⟩
  have ef := (hf₀.typed hE hΓ hf).conv (.ofDefEq et.defeq)
  have hw := ef.defeq.right.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n)] at hw
  have ha := hw.app (CtxWF.varLast (hΓ.snoc hA))
  rw [Expr.inst_wkFrom_last] at ha
  have hs := (hf₀.map (.wk hΓ hA)).reduct.1
  simp only [Expr.subst_wk] at hs
  refine .term hu et ct ef (.lam ef.defeq.right ef.reduct.2 hd (hb.tail ?_ ha))
  exact hs.lift (fun g => Expr.app g (.var (Fin.last n))) (fun _ _ => Step.app)

structure Readback (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (P : Expr ζ ℓ n → Prop) : Prop where
  reify : ∀ {a}, P a → ∃ x : Nf E ℓ n, E[Γ] ⊢ a ⇓ x : A
  reflectAt : ∀ {a z B}, E[Γ] ⊢ A ≡ B typ → E[Γ] ⊢ a ⇓ₙₑ z : B →
    B = A ∨ EliminationTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ B → P a

end Readback

section Reflection

variable {a A T : Expr ζ ℓ n}
  {z : Neu E ℓ n} {x : Nf E ℓ n} {u v : Level ℓ}

namespace Neutral

theorem heads (h : E[Γ] ⊢ a ⇓ₙₑ z : A) : E[Γ] ⊢ a ↠ a :=
  .refl (.ne h.whne)

theorem neutral (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : NeutralTerms E Γ a :=
  ⟨ha.heads, ha⟩

theorem sort (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hs : E[Γ] ⊢ A ↠ .sort v : .sort (.succ v))
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : E[Γ] ⊢ a ⇓ .ne z : .sort v := by
  refine normal_type (.defeqDF hs.defeq (ha.typed hE hΓ)) (.ne ha.whne) ?_
  exact .ne .sort (by intro _ _ h; cases h) (by intros; contradiction) ha.whne ha
    (.ofDefEq hs.defeq) (by intro u hu; cases hu; exact hs)

end Neutral

theorem Rigid.canonical (h : Rigid x) (hc : E[Γ] ⊢ T ⇓ᵥ x : .sort u)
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

theorem NeutralTerms.readback (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (hx : Rigid x) (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ x : .sort u)
    (ha : E[Γ] ⊢ a : A) (hn : NeutralTerms E Γ a) : ∃ y, E[Γ] ⊢ a ⇓ y : A := by
  have ⟨hh, hz⟩ := hn
  exact hh.readback hE hΓ hu et ct ha fun hb =>
    ⟨_, hx.canonical ct hz (Defeq.uniqTy hE hΓ (hz.typed hE hΓ) hb)⟩

variable {k : Nat} {P : Expr ζ ℓ n → Prop}

private theorem Readback.reflect (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : Readback (E := E) Γ A P) (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : P a :=
  h.reflectAt (IsType.typeEq (ha.typed hE hΓ).regular) ha (.inl rfl)

private theorem Readback.terms (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (et : E[Γ] ⊢ A ↠ T : .sort u) (ct : E[Γ] ⊢ T ⇓ᵥ x : .sort u)
    (hr : ∀ {a}, TypedTerms E Γ A P a → ∃ y : Nf E ℓ n, E[Γ] ⊢ a ⇓ y : A)
    (hf : ∀ {a z B U}, E[Γ] ⊢ a ⇓ₙₑ z : B →
      E[Γ] ⊢ B ↠ U : .sort u → E[Γ] ⊢ U ⇓ᵥ x : .sort u → E[Γ] ⊢ T ≡ U typ →
      U = T ∨ EliminationTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ B → P a) :
    Readback (E := E) Γ A (TypedTerms E Γ A P) := by
  refine ⟨hr, fun he hn hb => ⟨he.symm.conv (hn.typed hE hΓ), ?_⟩⟩
  rcases hb with rfl | hb
  · exact hf hn et ct (.ofDefEq et.defeq.right) (.inl rfl)
  have ⟨_, hr, _, hc, he⟩ := (et.normal_type ct).related_heads hE hΓ he
    (EliminationType.closed.normal hΓ hb) et
  exact hf hn hr hc he (.inr hb)

variable (hE : E ⊢ ok)
include hE

private theorem ReducibleAt.readback (h :
    ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A P)
    (hΓ : E[Γ] ⊢ ok) : Readback (E := E) Γ A P := by
  induction h with
  | proof et ct =>
    exact .terms hE hΓ et ct (fun ha => ⟨_, .proof ha.typed et ct⟩) fun _ _ _ _ _ => trivial
  | neutral et ct hu =>
    exact .terms hE hΓ et ct (fun ha => ha.rel.readback hE hΓ hu .ne et ct ha.typed)
      fun ha _ _ _ _ => ha.neutral
  | quot et ct _ _ =>
    refine .terms hE hΓ et ct (fun ha => ?_) fun ha _ _ _ _ => .neutral ha.neutral
    cases ha.rel with
    | neutral hn => exact hn.readback hE hΓ (Level.max_one_ne_zero _) .quot et ct ha.typed
    | mk hh hα hr hb =>
      exact hh.readback hE hΓ (Level.max_one_ne_zero _) et ct ha.typed fun hm =>
        ⟨_, .quotMk hα hr hb hm⟩
  | ind et ct hu hb hd hi _ =>
    have hc := hi (.id hΓ)
    simp [Embedding.id, Extension.id] at hc
    apply Readback.terms hE hΓ et ct
    · intro a ha
      have ⟨_, hh⟩ := ha.rel.head
      exact hh.readback hE hΓ hu et ct ha.typed fun ht =>
        hc.canonical ht hh.reduct.2 (ha.rel.heads hh)
    intro a z B U hn hr hc' _ hB
    have .ind hq ha hj := hc'
    rcases hB with heq | hB
    · have hs := hc.elim.mono (fun _ _ => trivial) (fun _ _ _ => Iff.rfl)
      rw [← heq] at hs
      exact .neutral hn.heads hn hr (.ind hq ha hj) (fun _ => ⟨_, .refl .ind hr.defeq.right, hs⟩)
    rw [hc.independent (fun hw h => (hd hw h).terms_iff hE hw)]
    exact .neutral hn.heads hn hr (.ind hq ha hj) (fun _ => ⟨_, hr, hB⟩)
  | sort _ et =>
    rw [lowerUniverses_eq]
    apply Readback.terms hE hΓ et .sort
    · intro a ha
      have ⟨_, hr⟩ := ha.rel
      have ⟨_, hn⟩ := hr.normalises
      have ⟨_, ht, hc⟩ := hn.type_inv
      exact ⟨_, .term (Level.succ_ne_zero _) et .sort ht hc⟩
    intro a z B U hn hr hc _ _
    cases hc with
    | sort => exact Reducible.neutral (hn.sort hE hΓ hr)
  | @pi n Γ T u v A B d c P Q et ct hv hd _ ihd ihc =>
    apply Readback.terms hE hΓ et ct
    · intro f hf
      have hu := (Level.imax_eq_zero_iff u v).not.mpr hv
      generalize Level.imax u v = w at hu et ct
      cases ct with
      | pi ha hB =>
        let hw := Embedding.wk hΓ ⟨_, ha.typed⟩
        have hx := (ihd hw hw.target).reflect hE hw.target
          (by simpa [Expr.subst_wk] using Neutral.var (hw.target.get (Fin.last n)))
        have ⟨_, hb⟩ := (ihc hw _ hx hw.target).reify (hf.rel.app hw hx)
        have ⟨_, hh⟩ := hf.rel.head
        exact ⟨_, .eta hE hΓ hu et (.pi ha hB) ha hf.typed hh (by simpa [Expr.subst_wk] using hb)⟩
    intro f z U V hf hr hc he hu
    have hz := (Level.imax_eq_zero_iff u v).not.mpr hv
    generalize Level.imax u v = w at hr hc hz
    cases hc with
    | @pi _ _ A' B' _ _ _ _ _ _ =>
      have ⟨hd', hc', _⟩ := he.forallE_inj hE hΓ
      refine ⟨⟨_, hf.heads⟩, fun {_ Δ σ} hσ {a} ha => ?_⟩
      have hx := (hd hσ).typed ha
      have he' := hc'.substitution (SubstEq.extend hx hσ.typed)
      rw [← Expr.inst_subst_lift σ B'] at he'
      have hr' := hr.map hσ
      rw [Expr.subst] at hr'
      have app {x} (hn : E[Δ] ⊢ a ⇓ x : A'.subst σ) :=
        (ihc hσ a ha hσ.target).reflectAt he' (.app (hf.map hσ) hr' hn he'.right)
      rcases hu with heq | hu
      · cases heq
        have ⟨_, hn⟩ := (ihd hσ hσ.target).reify ha
        exact app hn (.inl (Expr.inst_subst_lift ..))
      have ⟨_, happ⟩ := EliminationType.closed.app hσ.target
        (EliminationType.closed.map hσ hu) hr' hz
      have ⟨⟨_, hn⟩, hb⟩ :=
        happ a ⟨(hd'.substitution hσ.typed).conv hx, _, (hd hσ).reducible, ha⟩
      exact app hn (.inr hb)

theorem ReducibleAt.reify (hΓ : E[Γ] ⊢ ok)
    (h : ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A P) (ha : P a) :
    ∃ x : Nf E ℓ n, E[Γ] ⊢ a ⇓ x : A :=
  (h.readback hE hΓ).reify ha

theorem ReducibleAt.reflect (hΓ : E[Γ] ⊢ ok) (h :
    ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A P)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) : P a :=
  (h.readback hE hΓ).reflect hE hΓ ha

theorem ReducibleAt.reflectAt {B : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (h : ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A P) (ht : E[Γ] ⊢ A ≡ B typ)
    (hn : E[Γ] ⊢ a ⇓ₙₑ z : B)
    (hb : EliminationTypeAt E (fun Γ a => ∃ A, E[Γ] ⊩ a : A) Γ B) : P a :=
  (h.readback hE hΓ).reflectAt ht hn (.inr hb)

end Reflection

end Metalean.Normalisation
