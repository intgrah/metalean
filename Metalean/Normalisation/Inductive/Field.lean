/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Validity

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {P : CandidateFamily ζ ℓ} {k : Nat} {u : Level ℓ} {A a : Expr ζ ℓ n}
  {R : Candidates ζ ℓ n}

judgement ComputableAt (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Candidates ζ ℓ n where

  E[Γ] ⊢ A ≡ B typ
  E[Γ] ⊩ a : B
  ──────────────────── intro {A B a}
  ComputableAt E Γ A a

structure Computes (E : Env ζ) (P : CandidateFamily ζ ℓ) (k : Nat) : Prop where
  eq : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {u A},
    E[Γ] ⊢ ok → rank u ≤ k → E[Γ] ⊩ A : .sort u → P.atType E Γ A = Computable E Γ A

theorem Computes.computable (hE : EnvWF E) (k : Nat) :
    Computes (ℓ := ℓ) E (fun Γ => ComputableAt E Γ) k := by
  constructor
  intro n Γ u A hΓ _ hA
  have ht := eq_typeName (A := A) (E := E) (Γ := Γ) ⟨_, hA.typed⟩
  ext a
  constructor
  · intro h
    have .intro he ha := h
    exact ha.conv hE hΓ hA ((ht.trans he).symm.conv ha.typed)
  · exact fun ha => .intro ht.symm ha

theorem Computes.layer {j : Nat} (hE : EnvWF E) (hw : Computes E P k) (hΓ : E[Γ] ⊢ ok)
    (hu : rank u ≤ k) (hr : Layer E j (Normalisation.below E j) Γ u A R) :
    P.atType E Γ A = R :=
  (hw.eq hΓ hu (.universe hr.reducible)).trans (hr.eq_computable hE hΓ)

theorem Layer.reflectAt {j : Nat} {B : Expr ζ ℓ n} {z : Form E ℓ n .neutral}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hr : Layer E j (Normalisation.below E j) Γ u A R) (ht : E[Γ] ⊢ a : A)
    (hn : E[Γ] ⊢ a ⇓ₙₑ z : B)
    (hb : ElimTypeAt E (fun Γ => ComputableAt E Γ) Γ B) : R a := by
  have align {m : Nat} {Δ : Ctx ζ ℓ 0 m} {A B : Expr ζ ℓ m} {v : Level ℓ}
      {x : Form E ℓ m .normal} (hΔ : E[Δ] ⊢ ok) (he : E[Δ] ⊢ A ≡ B typ)
      (ha : E[Δ] ⊢ A ⇓ x : .sort v) (hb : ElimTypeAt E (fun Γ => ComputableAt E Γ) Δ B) :
      E[Δ] ⊢ B ⇓ x : .sort v := by
    have ⟨_, _, hn⟩ := ElimType.closed.normal hΔ hb
    obtain rfl := he.level_eq hE hΔ ha.typed hn.typed
    obtain rfl := ha.eq_of_defeq hE hΔ (he.sortEq hE hΔ ha.typed) hn
    exact hn
  induction hr using Layer.rec
    (motive_2 := fun Γ v T x S _ => ∀ {A B a z}, E[Γ] ⊢ ok →
      E[Γ] ⊢ A ↠ T : .sort v → E[Γ] ⊢ T ⇓ᵥ x : .sort v → E[Γ] ⊢ a : A →
      E[Γ] ⊢ a ⇓ₙₑ z : B → ElimTypeAt E (fun Γ => ComputableAt E Γ) Γ B →
      Terms E Γ A S a) with
  | intro hr hc _ ih => exact ih hΓ hr hc ht hn hb
  | proof _ _ _ ht _ _ => exact ⟨ht, trivial⟩
  | neutral _ _ _ _ ht hn _ => exact ⟨ht, hn.neutral⟩
  | quot _ _ _ _ _ ht hn _ => exact ⟨ht, .neutral hn.neutral⟩
  | sort _ hΓ hr hc ht hn hb =>
    have he := Defeq.uniqTy hE hΓ ht (hn.typed hE hΓ)
    have ⟨_, hbr, hbc⟩ := (align hΓ he (hr.normal_type hc) hb).type_inv
    cases hbc with
    | sort =>
      rw [below_eq]
      exact ⟨ht, Reducible.neutral (hn.sort hE hΓ hbr)⟩
  | @ind _ _ _ _ _ _ _ _ _ _ _ _ D P _ hu hd he _ hT _ _ _ _ _ hΓ hr hc ht hn hb =>
    have hAB := Defeq.uniqTy hE hΓ ht (hn.typed hE hΓ)
    have hnB := align hΓ hAB (hr.normal_type hc) hb
    have hcomp {m : Nat} {Δ : Ctx ζ ℓ 0 m} {T : Expr ζ ℓ m} {v : Level ℓ}
        (hΔ : E[Δ] ⊢ ok) (h : D Δ T v) :
        CandidateFamily.atType (fun Γ => ComputableAt E Γ) E Δ T = P.atType E Δ T :=
      (Computes.computable hE _).layer hE hΔ (hu h) (hd hΔ h)
    have hb' := hb.transfer hE hΓ hT (hAB.symm.trans (.ofDefEq hr.defeq)) hcomp
    have ha := Accessible.neutral hn.heads hnB hn hb'
    have h := he (fun Γ => ComputableAt E Γ) hcomp (.id hΓ)
    simp [Embedding.id, Extension.id] at h
    exact ⟨ht, h.symm ▸ ha⟩
  | @pi n Γ u v D C d c S Q hv hd _ _ ih A B a z hΓ hr hc ht hn hb =>
    have hAB := Defeq.uniqTy hE hΓ ht (hn.typed hE hΓ)
    have ⟨_, hbr, hbc⟩ := (align hΓ hAB (hr.normal_type hc) hb).type_inv
    have hz := (Level.imax_eq_zero_iff u v).not.mpr hv
    generalize Level.imax u v = w at hbr hbc hz
    cases hbc with
    | @pi _ _ D' C' _ _ _ _ _ _ =>
      have he := (TypeEq.ofDefEq hr.defeq.symm).trans (hAB.trans (.ofDefEq hbr.defeq))
      have hed := (he.forallE_inj hE hΓ).1
      refine ⟨ht, ⟨⟨_, hn.heads⟩, fun {_ Δ σ} hσ {x} hx => ?_⟩⟩
      have hΔ := hσ.target
      have htx := (hd hσ).typed hx
      have he' := hed.substitution hσ.typed
      have htx' := he'.conv htx
      have hp : ComputableAt E Δ (typeName E Δ (D'.subst σ)) x :=
        .intro ((eq_typeName he'.right).symm.trans he'.symm) (.intro (hd hσ).reducible hx)
      have hr' := hbr.map hσ
      rw [Expr.subst] at hr'
      have ⟨_, happ⟩ := ElimType.closed.app hΔ (ElimType.closed.map hσ hb)
        hr' hz
      have ⟨⟨_, hx'⟩, hb'⟩ := happ x htx' hp
      have ⟨_, _, _, hC, _⟩ := hr'.defeq.right.forallE_ty_inv
      have hn' := Neutral.app (hn.map hσ) hr' hx' ⟨_, hC.inst_congr htx'⟩
      have hfa := ((TypeEq.ofDefEq hr.defeq).conv ht).substitution hσ.typed
      rw [Expr.subst] at hfa
      have hfa' := hfa.app htx
      rw [Expr.inst_subst_lift] at hfa'
      exact ih hσ x hx hΔ hfa' hn' hb'

theorem Layer.fieldAccessible {j : Nat} (hE : EnvWF E) (hw : Computes E P k)
    (hΓ : E[Γ] ⊢ ok) (hu : rank u ≤ k) (hr : Layer E j (Normalisation.below E j) Γ u A R) :
    R a ↔ E[Γ] ⊢ a : A ∧ FieldAccessible E P Γ A a := by
  have atom {m : Nat} {Δ : Ctx ζ ℓ 0 m} {v : Level ℓ} {B T b : Expr ζ ℓ m}
      {x : Form E ℓ m .normal} {S : Candidates ζ ℓ m}
      (hΔ : E[Δ] ⊢ ok) (hv : rank v ≤ k) (ht : E[Δ] ⊢ B ↠ T : .sort v)
      (hc : E[Δ] ⊢ T ⇓ᵥ x : .sort v) (hs : Shape E j (Normalisation.below E j) Δ v T x S)
      (hx : Atomic v x) :
      Terms E Δ B S b ↔ E[Δ] ⊢ b : B ∧ FieldAccessible E P Δ B b := by
    rw [FieldAccessible.atom_iff hE hΔ (ht.normal_type hc) hx, hw.layer hE hΔ hv (.intro ht hc hs)]
    exact ⟨fun h => ⟨h.typed, h⟩, And.right⟩
  induction hr using Layer.rec
    (motive_2 := fun Γ u T x R _ => ∀ {A a}, E[Γ] ⊢ ok → rank u ≤ k →
      E[Γ] ⊢ A ↠ T : .sort u → E[Γ] ⊢ T ⇓ᵥ x : .sort u →
      (Terms E Γ A R a ↔ E[Γ] ⊢ a : A ∧ FieldAccessible E P Γ A a)) with
  | intro ht hc _ ih => exact ih hΓ hu ht hc
  | proof hΓ hu ht hc => exact atom hΓ hu ht hc .proof .proof
  | neutral hz hΓ hu ht hc => exact atom hΓ hu ht hc (.neutral hz) .neutral
  | sort hl hΓ hu ht hc => exact atom hΓ hu ht hc (.sort hl) .sort
  | quot hd _ hΓ hu ht hc => exact atom hΓ hu ht hc (.quot hd) .quot
  | @pi n Γ u v D B d c S Q hv hd _ _ ih A a hΓ hu ht hc =>
    have hz := (Level.imax_eq_zero_iff u v).not.mpr hv
    have hmax := (rank_imax u hv).symm ▸ hu
    have hd' {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) :
        P.atType E Δ (D.subst σ) = S hσ :=
      hw.layer hE hσ.target ((le_max_left _ _).trans hmax) (hd hσ)
    have hp {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
        (x : Expr ζ ℓ m) (hx : P.atType E Δ (D.subst σ) x) : E[Δ] ⊢ x : D.subst σ :=
      (hd hσ).typed (hd' hσ ▸ hx)
    have hf := FieldAccessible.pi_iff (a := a) hE hΓ hz
      ((HeadReduces.refl .pi ht.defeq.right).normal_type hc) hp
    have he := TypeEq.ofDefEq ht.defeq
    have hvc : rank v ≤ k := (le_max_right _ _).trans hmax
    constructor
    · intro h
      exact ⟨h.typed, (hf.mpr ⟨h.rel.head, fun hσ x hx =>
        ((ih hσ x (hd' hσ ▸ hx) hσ.target hvc).mp (h.rel.app hσ (hd' hσ ▸ hx))).2⟩).conv he.symm⟩
    · intro h
      have hh := hf.mp (h.2.conv he)
      exact ⟨h.1, ⟨hh.1, fun {_ _ _} hσ {x} hx => by
        have ha := (he.conv h.1).substitution hσ.typed
        have hb := Defeq.app ha (hp hσ x ((hd' hσ).symm ▸ hx))
        rw [Expr.inst_subst_lift] at hb
        exact (ih hσ x hx hσ.target hvc).mpr ⟨hb, hh.2 hσ x ((hd' hσ).symm ▸ hx)⟩⟩⟩
  | ind hz hb hd he _ _ _ hΓ hu ht hc =>
    rw [FieldAccessible.ind_iff hE hΓ hz (ht.normal_type hc)]
    have e := he P (fun hΔ h => hw.layer hE hΔ ((hb h).trans hu) (hd hΔ h)) (.id hΓ)
    simp [Embedding.id, Extension.id] at e
    exact ⟨fun h => ⟨h.typed, e ▸ h.rel⟩, fun h => ⟨h.1, e.symm ▸ h.2⟩⟩

end Metalean.Normalisation
