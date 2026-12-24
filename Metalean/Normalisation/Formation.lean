/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Model.Map
public import Metalean.Model.Block
public import Metalean.Normalisation.Validity

import Metalean.Meta.Judgement
import Metalean.SubjectReduction

@[expose] public section

namespace Metalean.Normalisation

section Block

variable {ζ : Sigs}

/-- The block's typing premises are valid in the normalisation model. -/
abbrev ValidBlock (E : Env ζ) (ℓ : Nat) :=
  @Interpretation.Block ζ ℓ E (fun {_} Γ => Valid E Γ)

/-- The positive field's typing premises are valid in the normalisation model. -/
abbrev ValidField (E : Env ζ) (ℓ : Nat) :=
  @Interpretation.FieldJudgment ζ ℓ E (fun {_} Γ => Valid E Γ)

abbrev Earlier {ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} (ℓ : Nat) (pre : Env.Prefix E₀ E) :=
  Interpretation.Earlier (ℓ := ℓ) (fun Γ => Valid E Γ) pre

end Block

section Field

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {P : CandidateFamily ζ ℓ} {k : Nat} {u : Level ℓ} {A a : Expr ζ ℓ n}
  {R : Expr ζ ℓ n → Prop}

/-- `a` is computable at some type definitionally equal to `A`. -/
judgement ComputableAt (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ A ≡ B typ
  E[Γ] ⊩ a : B
  ──────────────────── intro {A B a}
  ComputableAt E Γ A a

/-- The candidate family agrees with computability on computable types of rank at most `k`. -/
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

theorem Layer.reflectAt {j : Nat} {B : Expr ζ ℓ n} {z : Neu E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hr : Layer E j (Normalisation.below E j) Γ u A R) (ht : E[Γ] ⊢ a : A)
    (hn : E[Γ] ⊢ a ⇓ₙₑ z : B)
    (hb : ElimTypeAt E (fun Γ => ComputableAt E Γ) Γ B) : R a := by
  have align {m : Nat} {Δ : Ctx ζ ℓ 0 m} {A B : Expr ζ ℓ m} {v : Level ℓ}
      {x : Nf E ℓ m} (hΔ : E[Δ] ⊢ ok) (he : E[Δ] ⊢ A ≡ B typ)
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
  | @ind _ _ _ _ _ _ _ _ _ _ _ _ D P _ hu hd he _ _ _ _ _ _ _ hΓ hr hc ht hn hb =>
    have hAB := Defeq.uniqTy hE hΓ ht (hn.typed hE hΓ)
    have hnB := align hΓ hAB (hr.normal_type hc) hb
    have ⟨_, hbr, _⟩ := hnB.type_inv
    have h := he (fun Γ => ComputableAt E Γ)
      (fun hΔ h => (Computes.computable hE _).layer hE hΔ (hu h) (hd hΔ h)) (.id hΓ)
    simp [Embedding.id, Extension.id] at h
    rw [h]
    exact ⟨ht, .neutral hn.heads hnB hn (fun _ => ⟨_, _, hbr, hbr, hb⟩)⟩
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
      have hn' := Neutral.app (hn.map hσ) hr' hx'
        ⟨_, hC.substitution (SubstEq.extend (by simpa using htx') (SubstWF.id hΔ))⟩
      have hfa := ((TypeEq.ofDefEq hr.defeq).conv ht).substitution hσ.typed
      rw [Expr.subst] at hfa
      have hfa' := hfa.app htx
      rw [Expr.inst_subst_lift] at hfa'
      exact ih hσ x hx hΔ hfa' hn' hb'

theorem Layer.fieldAccessible {j : Nat} (hE : EnvWF E) (hw : Computes E P k)
    (hΓ : E[Γ] ⊢ ok) (hu : rank u ≤ k) (hr : Layer E j (Normalisation.below E j) Γ u A R) :
    R a ↔ E[Γ] ⊢ a : A ∧ FieldAccessible E P Γ A a := by
  have atom {m : Nat} {Δ : Ctx ζ ℓ 0 m} {v : Level ℓ} {B T b : Expr ζ ℓ m}
      {x : Nf E ℓ m} {S : Expr ζ ℓ m → Prop}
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

end Field

section Ordinary

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps qs : Subst ζ ℓ ι.nparams n}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n}

theorem Normalises.inputs_defeq
    {as bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {xs : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
    (hE : EnvWF E) (hI : InductiveWF E I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ qs p : I.paramType ls ps p)
    (ha : ∀ i, E[Γ ++ I.inputTele ls ps i] ⊢ as i ⇓ xs i : .sort (I.inputLevels i){ls})
    (hb : ∀ i, E[Γ ++ I.inputTele ls qs i] ⊢ bs i ⇓ xs i : .sort (I.inputLevels i){ls})
    (i : Fin ι.nnestables) :
    E[Γ ++ I.inputTele ls ps i] ⊢ as i ≡ bs i : .sort (I.inputLevels i){ls} := by
  have hΓ₁ := (hI.inputTele i (fun p => (hp p).left)).appendCtxWF hΓ
  have hΓ₂ := (hI.inputTele i (fun p => Inductive.paramType_conv hI p hp)).appendCtxWF hΓ
  have hσ := hI.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
  have w := (Extension.id hΓ₂).conv hΓ₁ hσ.1
  exact ((ha i).represents hE hΓ₁).defeq hΓ₁ (by simpa using (((hb i).read hE).atExt w).2)

theorem ValidBlock.fieldTypeAt (h : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p) (f : Fin (ι.ctors s c).nfields)
    (hf : ∀ g < f, E[Γ] ⊩ fs g : (I.ctors s c).ordinaryFieldExpr ls ps fs g) :
    let C := I.ctors s c
    E[Γ] ⊩ C.ordinaryFieldExpr ls ps fs f : .sort (C.ordinary f).level{ls} := by
  have .intro _ _ _ _ _ _ ht := h
  exact (ht ls f).2.subst ⟨hΓ, Ctor.forall_ordinarySubst (motive := fun a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (fds₁ := fun g => fs (g.castLE f.isLt.le))
    (fds₂ := fun g => fs (g.castLE f.isLt.le))
    f.isLt.le hp (fun g => hf (g.castLE f.isLt.le) g.isLt)⟩

theorem Computes.ordinary {P Q : CandidateFamily ζ ℓ}
    (hI : InductiveWF E I) (h : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hz : I.level{ls} ≠ .zero) (hu : rank I.level{ls} ≤ k)
    (hP : Computes E P k) (hQ : Computes E Q k)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p)
    (he : ∀ p, E[Γ] ⊢ ps p ≡ qs p : I.paramType ls ps p)
    (f : Fin (ι.ctors s c).nfields)
    (hf : ∀ g ≤ f, P.atType E Γ ((I.ctors s c).ordinaryFieldExpr ls qs fs g) (fs g)) :
    E[Γ] ⊩ fs f : (I.ctors s c).ordinaryFieldExpr ls ps fs f ∧
    Q.atType E Γ ((I.ctors s c).ordinaryFieldExpr ls qs fs f) (fs f) := by
  induction f using WellFoundedLT.induction with
  | ind f ih =>
    have hC := hI.ctors s c
    have hr := (hC.ordinary f).levelOK.inst_le hz (fun _ => 1)
    have hfs g (hg : g < f) := (ih g hg fun i hi => hf i (hi.trans hg.le)).1
    have ht := h.fieldTypeAt (s := s) (c := c) (fs := fs) hΓ hp f hfs
    have he' := TypeEq.ofDefEq (hC.ordinaryFieldExpr_congr hI.params f he
      (fds₁ := fs) (fds₂ := fs) fun g hg => (hfs g hg).typed)
    have ep := (P.conv he').symm.trans (hP.eq hΓ (hr.trans hu) ht)
    have eq := (Q.conv he').symm.trans (hQ.eq hΓ (hr.trans hu) ht)
    have hf' := ep ▸ hf f le_rfl
    exact ⟨hf', eq.symm ▸ hf'⟩

end Ordinary

section Positive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {s : Fin ι.nsorts} {j : Fin (ι.nctors s)} {ps : Subst ζ ℓ ι.nparams n}

theorem ComputableSubst.ofParams
    (D : Inductive ζ ι) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p) :
    ComputableSubst E D.params{ls} Γ ps :=
  ⟨hΓ, (D.forall_paramSubst ls (ps₂ := ps) (fun a _ A => E[Γ] ⊩ a : A)).mpr hp⟩

theorem ComputableSubst.ofOrdinary
    {fs : Fin (ι.ctors s j).nfields → Expr ζ ℓ n}
    (D : Inductive ζ ι) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : (D.ctors s j).ordinaryFieldExpr ls ps fs f) :
    ComputableSubst E (D.params ++ (D.ctors s j).ordinaryTele){ls} Γ (Fin.append ps fs) :=
  ⟨hΓ, Ctor.forall_ordinarySubst (motive := fun a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (fds₂ := fs) le_rfl hp hf⟩

theorem ComputableSubst.extendInput {k : Nat} {Θ : Ctx ζ ℓ 0 k}
    {σ : Subst ζ ℓ n m} {τ : Subst ζ ℓ m k} {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) k}
    (w : ComputableSubst E Γ Δ σ) (hτ : Embedding E Δ Θ τ)
    (hx : ∀ j, E[Θ] ⊩ xs j : I.inputType ls ((ps.comp σ).comp τ) i xs j) :
    ComputableSubst E (Γ ++ I.inputTele ls ps i) Θ (Fin.append (σ.comp τ) xs) :=
  (w.map hτ).extendFamily fun j => by simpa [Subst.comp_assoc] using hx j

theorem ValidBlock.inputArgs (hE : EnvWF E) (h : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p) (i : Fin ι.nnestables) :
    E[Γ ++ I.inputTele ls ps i] ⊢ ok ∧
    ∀ j, E[Γ ++ I.inputTele ls ps i] ⊩ (Expr.boundVars n (ι.arity i) 0) j :
      I.inputType ls (ps.comp (Subst.wkN _)) i (Expr.boundVars n (ι.arity i) 0) j := by
  have .intro _ ha _ _ _ _ _ := h
  have w := (ComputableSubst.ofParams I hΓ hp).liftN hE (ha ls i)
  rw [Subst.liftN_eq_append] at w
  exact ⟨w.target, fun j => by
    have hj := w.var (j.natAdd ι.nparams)
    rw [← Ctx.instL_append, ← Ctx.get_instL, I.inputType_eq_get_subst] at hj
    simpa [Inductive.inputTele] using hj⟩

/--
A positive type is computable, a product with computable domain and positive fibres,
or an inductive type with positive nestable arguments and computable parameters and indices.
-/
judgement Positive (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Level ℓ → Expr ζ ℓ n → Prop where

  E[Γ] ⊩ A : .sort u
  ──────────────────── computed {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u A}
  Positive E Γ u A

  E[Γ] ⊩ D : .sort u
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ x,
    E[Δ] ⊩ x : D.subst σ → Positive E Δ v (B.subst (σ.extend x))
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v D} {B : Expr ζ ℓ (n + 1)}
  Positive E Γ (.imax u v) (.forallE D B)

  ValidBlock E ℓ (E.get η).block
  ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p
  ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get η).block.inputType ls (ps.comp σ) i xs j) →
    Positive E Δ ((E.get η).block.inputLevels i){ls} ((as i).subst (Fin.append σ xs))
  ∀ i, E[Γ] ⊩ is i : (E.get η).block.indexType ls s ps is i
  ──────────────────── ind {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  Positive E Γ (E.get η).block.level{ls} (.ind η s ls ps as is)

/--
The ordinary arguments are computable. In every extension, each nestable argument
satisfies `P` when applied to computable inputs.
-/
structure ComputableArgs (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι)
    (P : ∀ {m}, Ctx ζ ℓ 0 m → Level ℓ → Expr ζ ℓ m → Prop := fun Δ u T => E[Δ] ⊩ T : .sort u) :
    Prop where
  params : ∀ p, E[Γ] ⊩ a.params p : (E.get a.head).block.paramType a.levels a.params p
  inputs : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get a.head).block.inputType a.levels (a.params.comp σ) i xs j) →
    P Δ ((E.get a.head).block.inputLevels i){a.levels} ((a.inputs i).subst (Fin.append σ xs))

theorem ComputableArgs.map {a : IndArgs ζ ℓ n ι} {σ : Subst ζ ℓ n m}
    {P : ∀ {m}, Ctx ζ ℓ 0 m → Level ℓ → Expr ζ ℓ m → Prop}
    (hσ : Embedding E Γ Δ σ) (h : ComputableArgs E Γ a P) :
    ComputableArgs E Δ (a.subst σ) P := by
  refine ⟨fun p => by simpa using (h.params p).map hσ, ?_⟩
  intro i k Θ τ hτ xs hx
  simpa using h.inputs i (hσ.comp hτ) xs (by simpa [Subst.comp_assoc] using hx)

theorem ComputableArgs.positive {a : IndArgs ζ ℓ n ι} (h : ComputableArgs E Γ a) :
    ComputableArgs E Γ a (Positive E) :=
  ⟨h.params, fun i {_ _ _} hσ xs hx => .computed (h.inputs i hσ xs hx)⟩

theorem Positive.map {u : Level ℓ} {A : Expr ζ ℓ n} {σ : Subst ζ ℓ n m}
    (hσ : Embedding E Γ Δ σ) (h : Positive E Γ u A) :
    Positive E Δ u (A.subst σ) := by
  cases h with
  | computed ht => exact .computed (ht.map hσ)
  | pi hd hc =>
    apply Positive.pi (hd.map hσ)
    intro p Θ τ hτ x hx
    rw [Expr.subst_subst, Subst.lift_comp_extend]
    exact hc (hσ.comp hτ) x (by simpa using hx)
  | @ind _ _ ι η ls ps s is as hb hp ha hi =>
    have h : ComputableArgs E Γ (ι := ι) ⟨η, ls, ps, as⟩ (Positive E) := ⟨hp, ha⟩
    exact .ind hb (h.map hσ).params (h.map hσ).inputs (fun i => by simpa using (hi i).map hσ)

theorem Positive.normal {u : Level ℓ} {A : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : Positive E Γ u A) : ∃ x, E[Γ] ⊢ A ⇓ x : .sort u := by
  induction h with
  | computed h => exact h.reify hE hΓ
  | @pi n Γ u v D B hd _ ih =>
    let hσ := Embedding.wk hΓ ⟨_, hd.typed⟩
    have hx : E[Γ.snoc D] ⊩ .var (Fin.last n) : D.subst Subst.wk := by
      simpa [Expr.subst_wk] using Computable.last hE hΓ hd
    have ⟨_, hd'⟩ := hd.reify hE hΓ
    have ⟨_, hc⟩ := ih hσ _ hx hσ.target
    rw [Subst.extend_wk, Expr.subst_id] at hc
    exact ⟨_, normal_forallE hd' hc⟩
  | @ind n Γ ι η ls ps s is as hb hp _ hi ih =>
    have ha i : ∃ x, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢
        as i ⇓ x : .sort ((E.get η).block.inputLevels i){ls} := by
      have ⟨hΔ, hx⟩ := hb.inputArgs hE hΓ hp i
      have he := ih i (.wkN hΔ) _ hx hΔ
      simpa using he
    have ⟨ps', hp'⟩ := Fin.exists_forall fun p => (hp p).reify hE hΓ
    have ⟨as', ha'⟩ := Fin.exists_forall ha
    have ⟨is', hi'⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
    exact ⟨.ind η s ls ps' as' is', normal_ind hp' ha' hi'⟩

theorem ValidField.positive {ps : Subst ζ ℓ ι.nparams m} {σ : Subst ζ ℓ m n}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ m d} {a : IndArgs ζ ℓ n ι}
    (h : ValidField E ℓ I ls Δ ps fd) (hb : ValidBlock E ℓ I)
    (w : ComputableSubst E Δ Γ σ) (he : (E.get a.head).block = I)
    (hl : a.levels = ls) (hps : ps.comp σ = a.params)
    (ha : ComputableArgs E Γ a (Positive E)) :
    Positive E Γ (fd.level E I ls) ((fd.subst σ).type a) := by
  induction h using Interpretation.FieldJudgment.rec (motive_1 := fun {_} _ _ => True) generalizing n with
  | const ht => exact .computed (ht.subst w)
  | @pi ι I ls m Δ ps d t u b ht _ ih =>
    apply Positive.pi (ht.subst w)
    intro p Θ τ hτ x hx
    have hw := (w.map hτ).snoc (by simpa using hx)
    rw [PosField.type_subst, PosField.subst_subst, Subst.lift_comp_extend,
      IndArgs.subst_subst, Subst.wk_comp_extend]
    exact ih hb hw he hl (by simp [Subst.comp_assoc, ← hps]) (ha.map hτ)
  | @leaf ι I ls m Δ ps s is hi =>
    have hb' : ValidBlock E ℓ (E.get a.head).block := he.symm ▸ hb
    have h := Positive.ind (is := is.comp σ) hb' ha.params ha.inputs
      (fun i => by simpa [← hps, he, hl] using (hi i).subst w)
    simpa [PosField.level, PosField.subst, PosField.type, IndArgs.ind, he, hl] using h
  | @input ι I ls m Δ ps i xs hx =>
    simpa [PosField.level, PosField.subst, PosField.type, he, hl] using
      ha.inputs i (Embedding.id w.target) (xs.comp σ) (fun j => by
        simpa [hps, he, hl] using (hx j).subst w)
  | @nested ι I ls m Δ ps κ fields t η ds args us qs is hJ hq _ hu hi _ ih =>
    exact .ind hJ (fun p => by simpa using (hq p).subst w) (fun i _ Θ τ hτ xs hx => by
      have hpos := ih i hb (w.extendInput hτ hx) he hl (by simp [Subst.comp_assoc, ← hps]) (ha.map hτ)
      rw [hu i] at hpos
      simpa using hpos) (fun i => by simpa using (hi i).subst w)
  | intro => trivial

end Positive

section Args

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {a : IndArgs ζ ℓ n ι}

namespace ComputableArgs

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
  refine ⟨fun p => by simpa using (hp p).subst w, ?_⟩
  intro i k Θ τ hτ xs hx
  simpa using (ha i).subst (w.extendInput hτ hx)

end ComputableArgs

end Args

section Transfer

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n} {P Q : CandidateFamily ζ ℓ}
  {A B a : Expr ζ ℓ n} {u v : Level ℓ} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ} {s : Fin ι.nsorts}
  {ps : Fin ι.nparams → Nf E ℓ n}
  {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}

private theorem FieldAccessible.of_computable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hP : Computes E P k) (hQ : Computes E Q k) (ha : E[Γ] ⊢ a : A)
    (he : E[Γ] ⊢ A ≡ B typ) (hu : rank u ≤ k) (ht : E[Γ] ⊩ B : .sort u)
    (h : FieldAccessible E P Γ A a) :
    FieldAccessible E Q Γ A a := by
  have hr := ht.decode hE hΓ
  have hc := (hr.fieldAccessible hE hP hΓ hu).mpr ⟨he.conv ha, h.conv he⟩
  exact ((hr.fieldAccessible hE hQ hΓ hu).mp hc).2.conv he.symm

private theorem Positive.atomic {x : Nf E ℓ n}
    (h : Positive E Γ u A) (hn : E[Γ] ⊢ A ⇓ x : .sort u) (hx : Atomic u x) :
    E[Γ] ⊩ A : .sort u := by
  by_cases hz : u = .zero
  · subst u
    exact .universe (Reducible.proof hn)
  cases h with
  | computed ht => exact ht
  | pi =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv hn
    exact (hz hx.pi_zero).elim
  | ind =>
    obtain ⟨_, _, _, _, rfl⟩ := hn.ind_inv
    exact (hz hx.ind_zero).elim

private theorem Computable.elimType_ind {b : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (ht : E[Γ] ⊩ A : .sort u) (hh : E[Γ] ⊢ A ↠ b.ind s is : .sort u)
    (hz : u ≠ .zero) (hu : rank u ≤ k) :
    ElimType E P (fun Δ T w => rank w ≤ k ∧ E[Δ] ⊩ T : .sort w) Γ (b.ind s is) := by
  have ⟨_, hred⟩ := ht.sort_inv hE hΓ
  have .intro hr hc hs := hred
  obtain rfl := hr.unique hh
  cases hc with
  | ne _ _ _ hn => cases hn
  | ind =>
    generalize he : (E.get b.head).block.level{b.levels} = w at hs
    cases hs with
    | proof => exact (hz he).elim
    | ind _ hb hd _ _ he =>
      refine he.mono (fun hΔ h => ⟨(hb h).trans hu, .universe (hd hΔ h).reducible⟩) ?_
      exact fun hΔ h => (hP.layer hE hΔ ((hb h).trans hu) (hd hΔ h)).symm

private theorem Computable.elimType_app {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (ht : E[Γ] ⊩ A : .sort u) (hh : E[Γ] ⊢ A ↠ .forallE D B : .sort u)
    (hz : u ≠ .zero) (hu : rank u ≤ k) :
    (∃ v, rank v ≤ k ∧ E[Γ] ⊩ D : .sort v) ∧
    ∀ x, P.atType E Γ D x →
      (∃ y, E[Γ] ⊢ x ⇓ y : D) ∧ ∃ v, rank v ≤ k ∧ E[Γ] ⊩ B.inst x : .sort v := by
  have ⟨_, hred⟩ := ht.sort_inv hE hΓ
  have .intro hr hc hs := hred
  obtain rfl := hr.unique hh
  cases hc with
  | ne _ _ _ hn => cases hn
  | @pi _ _ _ _ _ _ u₁ u₂ =>
    generalize he : Level.imax u₁ u₂ = w at hs
    cases hs with
    | proof => exact (hz he).elim
    | @pi _ _ u₁ u₂ _ _ _ _ S Q hv hd hc =>
      rw [he, rank_imax _ hv] at hu
      have hd' : E[Γ] ⊩ D : .sort u₁ := by simpa using Computable.universe (hd (.id hΓ)).reducible
      have h₁ := (le_max_left (rank u₁) (rank u₂)).trans hu
      have h₂ := (le_max_right (rank u₁) (rank u₂)).trans hu
      refine ⟨⟨_, h₁, hd'⟩, fun x hx => ⟨(hP.eq hΓ h₁ hd' ▸ hx).reify hE hΓ, _, h₂, ?_⟩⟩
      have he := hP.layer hE hΓ h₁ (hd (.id hΓ))
      have hx' : S (.id hΓ) x := he ▸ (by simpa using hx)
      simpa [Expr.inst] using Computable.universe (hc (.id hΓ) x hx').reducible

theorem Positive.elimType (hE : EnvWF E) (_ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (hu : rank u ≤ k) (h : Positive E Γ u A) :
    ElimType E P (fun Δ T v => rank v ≤ k ∧ E[Δ] ⊩ T : .sort v) Γ A := by
  let D : TypeFamily ζ ℓ := fun Δ T v => rank v ≤ k ∧ E[Δ] ⊩ T : .sort v
  let R : TypePredicate ζ ℓ := fun Δ T =>
    (∃ v, rank v ≤ k ∧ Positive E Δ v T) ∨ ElimType E P D Δ T
  have hc : ClosedUnderElim E P D (fun Δ T => ElimType E P D Δ T) := ElimType.closed
  have ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι} {s is T u}
      (hΓ : E[Γ] ⊢ ok) (hT : R Γ T) (hh : E[Γ] ⊢ T ↠ b.ind s is : .sort u) (hz : u ≠ .zero) :
      ((E.get b.head).block.level{b.levels} ≠ .zero ∧ rank (E.get b.head).block.level{b.levels} ≤ k ∧
        ValidBlock E ℓ (E.get b.head).block ∧ ComputableArgs E Γ b (Positive E)) ∨
      ∃ U, ElimType E P D Γ U ∧ E[Γ] ⊢ U ↠ b.ind s is : .sort u := by
    rcases hT with ⟨v, hv, ht⟩ | ht
    · have ⟨_, hn⟩ := ht.normal hE hΓ
      obtain rfl := (Defeq.uniqTy hE hΓ hn.typed hh.defeq.left).sort_inj hE hΓ
      cases ht with
      | computed ht => exact .inr ⟨_, ht.elimType_ind hE hΓ hP hh hz hv, .refl .ind hh.defeq.right⟩
      | pi => cases hh.unique (.refl .pi hh.defeq.left)
      | ind hb hp ha _ =>
        cases hh.unique (.refl .ind hh.defeq.left)
        exact .inl ⟨hz, hv, hb, hp, ha⟩
    · exact .inr ⟨_, ht, hh⟩
  refine .intro (R := R) ⟨?_, ?_, ?_, ?_, ?_⟩ (.inl ⟨u, hu, h⟩)
  · intro n Γ T hΓ hT
    rcases hT with ⟨u, _, ht⟩ | ht
    · have ⟨x, hn⟩ := ht.normal hE hΓ
      exact ⟨u, x, hn⟩
    · exact hc.normal hΓ ht
  · intro n m Γ Δ σ T hσ hT
    rcases hT with ⟨u, hu, ht⟩ | ht
    · exact .inl ⟨u, hu, ht.map hσ⟩
    · exact .inr (hc.map hσ ht)
  · intro n Γ T A B u hΓ hT hh hz
    rcases hT with ⟨v, hv, ht⟩ | ht
    · have ⟨_, hn⟩ := ht.normal hE hΓ
      obtain rfl := (Defeq.uniqTy hE hΓ hn.typed hh.defeq.left).sort_inj hE hΓ
      cases ht with
      | computed ht =>
        have ⟨hd, hb⟩ := ht.elimType_app hE hΓ hP hh hz hv
        refine ⟨hd, fun x _ hx => ?_⟩
        have ⟨hn, v, hv, ht⟩ := hb x hx
        exact ⟨hn, .inl ⟨v, hv, .computed ht⟩⟩
      | @pi _ _ u₁ u₂ A' B' hd hb =>
        have he := hh.unique (.refl .pi hh.defeq.left)
        cases he
        have hz' := (Level.imax_eq_zero_iff u₁ u₂).not.mp hz
        rw [rank_imax _ hz'] at hv
        have h₁ := (le_max_left (rank u₁) (rank u₂)).trans hv
        have h₂ := (le_max_right (rank u₁) (rank u₂)).trans hv
        refine ⟨⟨_, h₁, hd⟩, fun x _ hx => ?_⟩
        have hx' := hP.eq hΓ h₁ hd ▸ hx
        refine ⟨hx'.reify hE hΓ, .inl ⟨_, h₂, ?_⟩⟩
        simpa [Expr.inst] using hb (.id hΓ) x (by simpa using hx')
      | ind => cases hh.unique (.refl .ind hh.defeq.left)
    · have ⟨hd, hb⟩ := hc.app hΓ ht hh hz
      exact ⟨hd, fun x hx hx' => ⟨(hb x hx hx').1, .inr (hb x hx hx').2⟩⟩
  · intro n Γ ι b s c T is u hΓ hT hh hz h _ fs f hfs hf
    rcases ind hΓ hT hh hz with ⟨hz, hv, hb, ha⟩ | ⟨_, ht, hh⟩
    · have hI := (hE.entryWF b.head).block
      have hfs' g (hg : g < f) := (hP.ordinary (s := s) (c := c) (fs := fs)
        hI hb hΓ hz hv hP ha.params (fun p => (ha.params p).typed) g (fun i hi => hf i (hi.trans_lt hg))).1
      have ht := hb.fieldTypeAt (s := s) (c := c) hΓ ha.params f hfs'
      have hv' := ((hI.ctors s c).ordinary f).levelOK.inst_le hz (fun _ => 1)
      exact ⟨⟨_, hv'.trans hv, ht⟩, .inl ⟨_, hv'.trans hv, .computed ht⟩⟩
    · have ⟨hd, hb⟩ := hc.field hΓ ht hh hz h fs f hfs hf
      exact ⟨hd, .inr hb⟩
  · intro n Γ ι b s c T is u hΓ hT hh hz h _ fs hfs hf j
    rcases ind hΓ hT hh hz with ⟨hz, hv, hb, ha⟩ | ⟨_, ht, hh⟩
    · have hI := (hE.entryWF b.head).block
      have hfs' f := (hP.ordinary (s := s) (c := c) (fs := fs)
        hI hb hΓ hz hv hP ha.params (fun p => (ha.params p).typed) f (fun g _ => hf g)).1
      have hw := ComputableSubst.ofOrdinary _ hΓ ha.params hfs'
      have .intro _ _ _ _ _ hposFds _ := hb
      have ht := ValidField.positive (hposFds b.levels j) hb hw rfl rfl (by simp) ha
      have hv' := (hI.ctors s c).positiveBound hz j
      simp at hv'
      exact .inl ⟨_, hv'.trans hv, by simpa [Ctor.positiveFieldExpr, PosField.instantiatedType] using ht⟩
    · exact .inr (hc.positive hΓ ht hh hz h fs hfs hf j)

theorem Accessible.transfer {qs : Subst ζ ℓ ι.nparams n}
    {bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hE : EnvWF E) (hP : Computes E P k) (hQ : Computes E Q k)
    (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hu : rank (E.get η).block.level{ls} ≤ k)
    (hb : ValidBlock E ℓ (E.get η).block)
    (hargs : ComputableArgs E Γ (ι := ι) ⟨η, ls, qs, bs⟩ (Positive E))
    (hn : ∀ p, E[Γ] ⊢ qs p ⇓ ps p : (E.get η).block.paramType ls qs p)
    (hm : ∀ i, E[Γ ++ (E.get η).block.inputTele ls qs i] ⊢ bs i ⇓ as i :
      .sort ((E.get η).block.inputLevels i){ls})
    (h : Accessible E P Γ η s ls ps as a) :
    Accessible E Q Γ η s ls ps as a := by
  induction h using Accessible.rec
    (motive_2 := fun Γ A a _ => ∀ {B u}, E[Γ] ⊢ ok → E[Γ] ⊢ a : A →
      E[Γ] ⊢ A ≡ B typ → rank u ≤ k → Positive E Γ u B → FieldAccessible E Q Γ A a) with
  | @neutral n Γ ι η s ls ps as is a a₀ A z hh ht ha he =>
    refine .neutral hh ht ha fun hj => ?_
    have ⟨T, U, hr, hu', he⟩ := he hj
    rw [hj.indices_eq is] at ht
    have hB := Positive.ind (s := s) (is := hj.indices) hb hargs.params hargs.inputs hj.no_indices.elim
    have hn' := normal_ind (is := hj.indices) (is' := hj.indices) hn hm hj.no_indices.elim
    have heq := TypeEq.ofDefEq ((hu'.defeq.trans hr.defeq.symm).trans (ht.defeq hE hΓ hn'))
    exact ⟨T, U, hr, hu', he.transfer hE hΓ (hB.elimType hE hΓ hQ hu) heq
      (fun hΔ hT => (hP.eq hΔ hT.1 hT.2).trans (hQ.eq hΔ hT.1 hT.2).symm)⟩
  | @ctor n Γ ι b s c ps as a fs rs fs' rs' hh hq hj hf hr ho hc ih =>
    let I := (E.get b.head).block
    let d : IndArgs ζ ℓ n ι := ⟨b.head, b.levels, qs, bs⟩
    have hI := (hE.entryWF b.head).block
    have ep p := (hn p).defeq hE hΓ (hq p)
    have ei := Normalises.inputs_defeq hE hI hΓ ep hm hj
    have hfields {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) f :=
      hP.ordinary (s := s) (c := c) (fs := fs.comp σ) (qs := b.params.comp σ)
        (ps := qs.comp σ) hI hb hσ.target hz hu hQ (hargs.map hσ).params
        (fun p => by simpa using (ep p).substitution hσ.typed)
        f (fun g _ => by simpa using ho hσ g)
    apply Accessible.ctor hh hq hj hf hr (fun hσ f => by simpa using (hfields hσ f).2)
    intro m Δ σ hσ r
    have .intro _ _ _ _ _ hposFds _ := hb
    have hw := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs.comp σ)
      (ps := qs.comp σ) I hσ.target (hargs.map hσ).params (fun f => (hfields hσ f).1)
    have ht := ValidField.positive (hposFds b.levels r) hb hw rfl rfl (by simp) (hargs.map hσ)
    have hu' := ((hI.ctors s c).positiveBound hz r).trans hu
    simp at hu'
    have he := (hI.ctors s c).positiveFieldExpr_congr (a₁ := d) (a₂ := b)
      (fds₁ := fs) (fds₂ := fs) hE (.id hΓ) r ⟨rfl, rfl, ep, ei⟩
      (fun f => by simpa [d] using (hfields (.id hΓ) f).1.typed)
    have he' := he.symm.substitution hσ.typed
    rw [Ctor.positiveFieldExpr_subst (a := d)] at he'
    exact ih hσ r hσ.target ((hr r).typed.substitution hσ.typed) (.ofDefEq he') hu' ht
  | atom he hn hx hp hΓ ha ht hu hb =>
    have ⟨y, hy⟩ := hb.normal hE hΓ
    exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu
      (hb.atomic hy (hx.conv hE hΓ (he.symm.trans ht) hn hy)) (.atom he hn hx hp)
  | @pi n Γ A D C d c v f he hn hv hh hf ih B u hΓ ha ht hu hb =>
    have e := he.symm.trans ht
    have ⟨eu, hy⟩ := hn.of_typeEq hE hΓ e (hb.normal hE hΓ)
    cases hb with
    | computed hb =>
      exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu hb (.pi he hn hv hh hf)
    | ind => obtain ⟨_, _, _, _, h⟩ := hy.ind_inv; cases h
    | @pi _ _ u₁ u₂ D' C' hd hc =>
      have hz := eu ▸ hv
      have hz' := (Level.imax_eq_zero_iff u₁ u₂).not.mp hz
      rw [rank_imax _ hz'] at hu
      have ⟨ed, _, ec⟩ := e.forallE_inj hE hΓ
      apply FieldAccessible.pi he hn hv hh
      intro m Δ σ hσ x hx
      have hk := (le_max_left _ _).trans hu
      have hd' := ed.substitution hσ.typed
      rw [Q.conv hd', hQ.eq hσ.target hk (hd.map hσ)] at hx
      have he' := ec.substitution (SubstEq.extend hx.typed hσ.typed)
      have ht' := Defeq.app ((he.conv ha).substitution hσ.typed) (hd'.symm.conv hx.typed)
      rw [Expr.inst_subst_lift] at ht'
      exact ih hσ x (by rw [P.conv hd', hP.eq hσ.target hk (hd.map hσ)]; exact hx)
        hσ.target ht' he' ((le_max_right _ _).trans hu) (hc hσ x hx)
  | ind he hn hv h ih hΓ ha ht hu hb =>
    have ⟨_, hy⟩ := hn.of_typeEq hE hΓ (he.symm.trans ht) (hb.normal hE hΓ)
    cases hb with
    | computed hb =>
      exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu hb (.ind he hn hv h)
    | pi => obtain ⟨_, _, _, _, _, _, h⟩ := forallE_inv hy; cases h
    | ind hb hp hi _ =>
      cases hy.canonical_type .ind with
      | ind hq hj _ => exact .ind he hn hv (ih hΓ hv hu hb ⟨hp, hi⟩ hq hj)

end Transfer

section Structure

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
  {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {ps' : Fin ι.nparams → Nf E ℓ n}
  {as' : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
  {a : Expr ζ ℓ n}

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get η).block)
  (hz : (E.get η).block.level{ls} ≠ .zero)
  (hp : ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p)
  (hn : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
  (hm : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls})
  (hr : ∀ {fs : Subst ζ ℓ (ι.ctors s c).nfields n},
    (∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f) →
    ∀ j,
    let C := (E.get η).block.ctors s c
    E[Γ] ⊩ C.positiveFieldExpr ⟨η, ls, ps, as⟩ fs j :
      .sort ((C.positive j).level E (E.get η).block Level.param){ls})

include hE hΓ hb hz hp hn hm hr

theorem Accessible.projections (h : Projectible ι s c)
    (ha : E[Γ] ⊢ a : .ind η s ls ps as h.indices) (hw : E[Γ] ⊢ a whnf)
    (hx : Accessible E (fun Γ => ComputableAt E Γ) Γ η s ls ps' as' a) :
    let b := IndArgs.mk η ls ps as
    (∀ f, E[Γ] ⊩ .proj f.val a : h.projType E b f a) ∧
    (∀ j, E[Γ] ⊩ .proj ((ι.ctors s c).nfields + j.val) a : h.projPositiveType E b j a) := by
  let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
  have hargs : IndArgsEq E Γ b b := ⟨rfl, rfl, fun p => (hp p).typed, fun i => (hm i).typed⟩
  have hproj :
      (∀ f, (∀ g < f, E[Γ] ⊩ .proj g.val a : h.projType E b g a) →
        (E[Γ] ⊩ h.projType E b f a : .sort (((E.get η).block.ctors s c).ordinary f).level{ls}) →
        E[Γ] ⊩ .proj f.val a : h.projType E b f a) ∧
      ((∀ f, E[Γ] ⊩ .proj f.val a : h.projType E b f a) →
        ∀ j, (E[Γ] ⊩ h.projPositiveType E b j a :
        .sort ((((E.get η).block.ctors s c).positive j).level E (E.get η).block Level.param){ls}) →
        E[Γ] ⊩ .proj ((ι.ctors s c).nfields + j.val) a : h.projPositiveType E b j a) := by
    cases hx with
    | neutral hh hA ht he =>
      rw [hh.unique (.refl hw)] at ht
      have ⟨_, hd, hc⟩ := hA.type_inv
      have ⟨_, _, hr, hu', he⟩ := he h
      obtain rfl := hr.unique hd
      cases hc with
      | @ind _ _ _ _ _ _ qs bs is =>
        let d := IndArgs.mk η ls qs bs
        let fs := fun f : Fin (ι.ctors s c).nfields => Expr.proj f.val a
        have hn f := Neutral.projection (b := d) hE hΓ h f hd ht
        have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊢ fs f : h.projType E d f a :=
          (hn (.inl f)).typed hE hΓ
        have atField (f : Fin (ι.ctors s c).nfields) (hx : E[Γ] ⊩ fs f : h.projType E b f a) :
            ComputableAt E Γ (typeName E Γ (h.projType E d f a)) (fs f) :=
          .intro ((eq_typeName (hf f).regular).symm.trans
            (Defeq.uniqTy hE hΓ (hf f) hx.typed)) hx
        exact ⟨fun f ih hu => (hu.decode hE hΓ).reflectAt hE hΓ
          (h.projTerm_congr hE f hargs ha) (hn (.inl f))
          (ElimType.closed.field (b := d) hΓ he hu' hz h fs f (fun g _ => hf g)
            (fun g hg => atField g (ih g hg))).2,
          fun ih j hu => (hu.decode hE hΓ).reflectAt hE hΓ
            (h.projPositive_congr hE (.id hΓ) j hargs ha) (hn (.inr j))
            (ElimType.closed.positive (b := d) hΓ he hu' hz h fs hf (fun g => atField g (ih g)) j)⟩
    | @ctor _ _ _ d s c' _ _ _ fs rs _ _ hh hq _ _ hj ho hc =>
      obtain rfl := hh.unique (.refl hw)
      have he := h.ctor_unique c'
      subst c'
      have hB := (hE.entryWF d.head).block
      let P : CandidateFamily ζ ℓ := fun Γ => ComputableAt E Γ
      have hP : Computes E P (rank (E.get d.head).block.level{d.levels}) :=
        Computes.computable hE _
      have hfs f := (hP.ordinary (s := s) (c := c) (fs := fs) (qs := d.params)
        hB hb hΓ hz le_rfl hP hp (fun p => (hn p).defeq hE hΓ (hq p))
        f (fun g _ => by simpa using ho (.id hΓ) g)).1
      exact ⟨fun f _ ht => by
        have he := WHRed.proj_defeq (f := .inl f) hE hΓ
          (h.projTerm_congr hE f hargs ha)
        exact ((hfs f).conv hE hΓ ht he.right).expand (.projCtor (f := .inl f) rfl) he,
        fun _ j ht => by
          have he := WHRed.proj_defeq (f := .inr j) hE hΓ
            (h.projPositive_congr hE (.id hΓ) j hargs ha)
          have hf := hc (.id hΓ) j
          simp at hf
          have hd := (ht.decode hE hΓ).fieldAccessible (a := rs j)
            hE hP hΓ ((hB.ctors s c).positiveBound hz j)
          have hx := hd.mpr ⟨he.right, hf.conv (Defeq.uniqTy hE hΓ (hj j).typed he.right)⟩
          exact hx.expand (.projCtor (f := .inr j) rfl) he⟩
  have hf (f : Fin (ι.ctors s c).nfields) : E[Γ] ⊩ .proj f.val a : h.projType E b f a := by
    induction f using WellFoundedLT.induction with
    | ind f ih =>
      exact hproj.1 f ih (hb.fieldTypeAt (s := s) (c := c) (fs := fun g => .proj g.val a) hΓ hp f ih)
  exact ⟨hf, fun j => hproj.2 hf j (hr (fs := fun f => .proj f.val a) hf j)⟩

omit hr in
theorem Accessible.canonical {is : Subst ζ ℓ (ι.nindices s) n}
    (hr : ∀ {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n},
      (∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f) →
      ∀ j, (ι.fields s c j).Nonrecursive →
      let C := (E.get η).block.ctors s c
      E[Γ] ⊩ C.positiveFieldExpr ⟨η, ls, ps, as⟩ fs j :
        .sort ((C.positive j).level E (E.get η).block Level.param){ls})
    (ha : E[Γ] ⊢ a : .ind η s ls ps as is) (hw : E[Γ] ⊢ a whnf)
    (hx : Accessible E (fun Γ => ComputableAt E Γ) Γ η s ls ps' as' a) :
    ∃ y, E[Γ] ⊢ a ⇓ᵥ y : .ind η s ls ps as is := by
  by_cases hs : ∃ c, IsStructure ι s c
  · have ⟨c, h⟩ := hs
    have he : is = h.indices := funext h.no_indices.elim
    subst is
    have ⟨hf, hj⟩ := hx.projections hE hΓ hb hz hp hn hm (fun hf j => hr hf j (h.no_recursive j))
      h.toProjectible ha hw
    have ⟨_, ef⟩ := Fin.exists_forall fun f => (hf f).reify hE hΓ
    have ⟨_, er⟩ := Fin.exists_forall fun j => (hj j).reify hE hΓ
    exact ⟨_, .eta h hz ha hw hn hm ef er⟩
  push Not at hs
  cases hx with
  | neutral hh _ he =>
    obtain rfl := hh.unique (.refl hw)
    exact ⟨_, .ne .ind nofun (fun {_} _ _ _ _ _ _ _ e => by cases e; apply hs)
      he.whne he (Defeq.uniqTy hE hΓ (he.typed hE hΓ) ha) nofun⟩
  | ctor hh hq hi hf hj _ _ =>
    obtain rfl := hh.unique (.refl hw)
    exact ⟨_, .ctor hz hs ha hq hi hf hj⟩

end Structure

section Formation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {s : Fin ι.nsorts} {a : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}

theorem ValidBlock.ind_of_fields (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get a.head).block.indexType a.levels s a.params is i)
    (hr : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m},
      let C := (E.get a.head).block.ctors s c
      (∀ f, E[Δ] ⊩ fs f : C.ordinaryFieldExpr a.levels (a.params.comp σ) fs f) →
      ∀ j, (ι.fields s c j).Nonrecursive →
      E[Δ] ⊩ C.positiveFieldExpr (a.subst σ) fs j :
        .sort ((C.positive j).level E (E.get a.head).block Level.param){a.levels}) :
    E[Γ] ⊩ a.ind s is : .sort (E.get a.head).block.level{a.levels} ∧
    ∀ {ps : Fin ι.nparams → Nf E ℓ n}
      {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)},
    (E.get a.head).block.level{a.levels} ≠ .zero →
    (∀ p, E[Γ] ⊢ a.params p ⇓ ps p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢ a.inputs i ⇓ as i :
      .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    Computable E Γ (a.ind s is) = Terms E Γ (a.ind s is)
      (Accessible E (fun Γ => ComputableAt E Γ) Γ a.head s a.levels ps as) := by
  let u := (E.get a.head).block.level{a.levels}
  let P : CandidateFamily ζ ℓ := fun Γ => ComputableAt E Γ
  let D : TypeFamily ζ ℓ := fun Δ T v => rank v ≤ rank u ∧ E[Δ] ⊩ T : .sort v
  have hP : Computes E P (rank u) := Computes.computable hE _
  have ⟨ps, as, hp, hs⟩ := ha.reify hE hΓ hb
  have ⟨js, hj⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
  have hn : E[Γ] ⊢ a.ind s is ⇓ .ind a.head s a.levels ps as js : .sort u :=
    normal_ind hp hs hj
  by_cases hz : u = .zero
  · have ht : E[Γ] ⊩ a.ind s is : .sort u :=
      hz.symm ▸ Computable.universe (Reducible.proof (hz ▸ hn))
    exact ⟨ht, fun h => (h hz).elim⟩
  have hm {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) p :
      E[Δ] ⊢ (a.subst σ).params p ⇓ (ps p).rename hσ.index :
        (E.get a.head).block.paramType a.levels (a.subst σ).params p := by
    simpa using (hp p).map hσ
  have hk {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) i :
      E[Δ ++ (E.get a.head).block.inputTele a.levels (a.subst σ).params i] ⊢
        (a.subst σ).inputs i ⇓ (as i).rename (Ren.liftN hσ.index (ι.arity i)) :
          .sort ((E.get a.head).block.inputLevels i){a.levels} := by
    simpa using (hs i).map_liftN hσ
  have he (Q : CandidateFamily ζ ℓ)
      (hq : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v}, E[Δ] ⊢ ok → D Δ T v →
        Q.atType E Δ T = P.atType E Δ T)
      {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) :
      Accessible E P Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) =
        Accessible E Q Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) := by
    have hQ : Computes E Q (rank u) :=
      ⟨fun hΔ hv ht => (hq hΔ ⟨hv, ht⟩).trans (hP.eq hΔ hv ht)⟩
    have ht {R S : CandidateFamily ζ ℓ} (hR : Computes E R (rank u)) (hS : Computes E S (rank u)) {b}
        (h : Accessible E R Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) b) :
        Accessible E S Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) b :=
      h.transfer hE hR hS hσ.target hz le_rfl hb (ha.map hσ).positive (hm hσ) (hk hσ)
    exact funext fun b => propext ⟨ht hP hQ, ht hQ hP⟩
  have hc {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      {b : Expr ζ ℓ m} (ht : E[Δ] ⊢ b : (a.ind s is).subst σ)
      (hw : E[Δ] ⊢ b whnf)
      (hx : Accessible E P Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
        (fun i => (as i).rename (Ren.liftN hσ.index _)) b) :
      ∃ y, E[Δ] ⊢ b ⇓ᵥ y : (a.ind s is).subst σ :=
    Accessible.canonical hE hσ.target hb hz (ha.map hσ).params (hm hσ) (hk hσ)
      (hr hσ) ht hw hx
  have hred : Reducible E Γ u (a.ind s is)
      (Terms E Γ (a.ind s is) (Accessible E P Γ a.head s a.levels ps as)) :=
    .intro (.refl .ind hn.typed) (hn.canonical_type .ind) (.ind hz (fun h => h.1)
      (fun hΔ h => by
        rw [hP.eq hΔ h.1 h.2]
        exact (h.2.decode hE hΔ).mono h.1) he hc
      ((Positive.ind (s := s) (is := is) hb ha.params ha.positive.inputs hi).elimType hE hΓ hP le_rfl))
  exact ⟨.universe hred, fun {_ _} _ hq ht => by
    rw [← funext fun p => (hp p).unique (hq p), ← funext fun i => (hs i).unique (ht i)]
    exact hred.eq_computable hE hΓ⟩

theorem ValidField.computable {ps : Subst ζ ℓ ι.nparams m} {σ : Subst ζ ℓ m n}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ m d}
    (hE : EnvWF E) (h : ValidField E ℓ I ls Δ ps fd)
    (w : ComputableSubst E Δ Γ σ) (he : (E.get a.head).block = I)
    (hl : a.levels = ls) (hps : ps.comp σ = a.params)
    (ha : ComputableArgs E Γ a)
    (hd : ¬ d.Nonrecursive → ∀ {n} {Γ : Ctx ζ ℓ 0 n} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
      {is : Subst ζ ℓ (ι.nindices s) n},
      (E.get b.head).block = I → E[Γ] ⊢ ok → ComputableArgs E Γ b →
      (∀ i, E[Γ] ⊩ is i : I.indexType b.levels s b.params is i) →
      E[Γ] ⊩ b.ind s is : .sort I.level{b.levels}) :
    E[Γ] ⊩ (fd.subst σ).type a : .sort (fd.level E I ls) := by
  induction h using Interpretation.FieldJudgment.rec
    (motive_1 := fun {ι} I _ =>
      ∀ {n} {Γ : Ctx ζ ℓ 0 n} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
      {is : Subst ζ ℓ (ι.nindices s) n},
      (E.get b.head).block = I → E[Γ] ⊢ ok → ComputableArgs E Γ b →
      (∀ i, E[Γ] ⊩ is i : I.indexType b.levels s b.params is i) →
      E[Γ] ⊩ b.ind s is : .sort I.level{b.levels}) generalizing n with
  | @intro ι I jp ja ji jt jo jr jf ih n Γ b s is he hΓ ha hi =>
    subst I
    have hB : ValidBlock E ℓ (E.get b.head).block := .intro jp ja ji jt jo jr jf
    exact (hB.ind_of_fields hE hΓ ha hi (fun {_ _ τ} hτ {c fs} hf j hj => by
      have ha' := ha.map hτ
      have w := ComputableSubst.ofOrdinary _ hτ.target
        ha'.params hf
      have h := ih b.levels j w rfl rfl (by simp) ha'
        (fun hn => (hn hj).elim)
      simpa [Ctor.positiveFieldExpr, PosField.instantiatedType] using h)).1
  | const ht => exact ht.subst w
  | @pi ι I ls m Δ ps d t u b ht _ ih =>
    apply Computable.forallE hE w.target (ht.subst w)
    intro p Θ τ hτ x hx
    have hw := (w.map hτ).snoc (by simpa using hx)
    rw [PosField.type_subst, PosField.subst_subst, Subst.lift_comp_extend,
      IndArgs.subst_subst, Subst.wk_comp_extend]
    exact ih hw he hl (by simp [Subst.comp_assoc, ← hps]) (ha.map hτ)
      (fun hn => hd fun | .pi h => hn h)
  | @leaf ι I ls m Δ ps s is hi =>
    simpa [PosField.level, PosField.subst, PosField.type, hl] using
      hd (is := is.comp σ) (fun h => nomatch h) he w.target ha (fun i => by
        simpa [← hps, hl] using (hi i).subst w)
  | @input ι I ls m Δ ps i xs hx =>
    simpa [PosField.level, PosField.subst, PosField.type, he, hl] using
      ha.inputs i (Embedding.id w.target) (xs.comp σ) (fun j => by
        simpa [hps, he, hl] using (hx j).subst w)
  | @nested ι I ls m Δ ps κ fields t η ds args us qs is _ hq _ hu hi ib ih =>
    let b : IndArgs ζ ℓ n ⟨κ, fields⟩ := ⟨η, us, qs.comp σ,
      fun i => ((args i).subst (σ.liftN _)).type (a.subst (Subst.wkN _))⟩
    have hargs : ComputableArgs E Γ b := ⟨fun p => by simpa [b] using (hq p).subst w,
      fun i _ Θ τ hτ xs hx => by
        have hc := ih i (w.extendInput hτ hx) he hl (by simp [Subst.comp_assoc, ← hps]) (ha.map hτ)
          (fun hn => hd fun | .nested h => hn (h i))
        rw [hu i] at hc
        simpa [b] using hc⟩
    exact ib rfl w.target hargs
      (fun i => by simpa [b] using (hi i).subst w)

theorem ValidBlock.nonrecursive {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (ha : ComputableArgs E Γ a)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (j : Fin (ι.ctors s c).nposFields) (hj : (ι.fields s c j).Nonrecursive) :
    let C := (E.get a.head).block.ctors s c
    E[Γ] ⊩ C.positiveFieldExpr a fs j :
      .sort ((C.positive j).level E (E.get a.head).block Level.param){a.levels} := by
  have .intro _ _ _ _ _ hr _ := hb
  have w := ComputableSubst.ofOrdinary _ hΓ ha.params hf
  simp only [PosField.level_instL, Level.inst_param_tuple]
  exact ValidField.computable hE (hr a.levels j) w rfl rfl (by simp) ha (fun h => (h hj).elim)

theorem Computable.ind (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get a.head).block.indexType a.levels s a.params is i) :
    E[Γ] ⊩ a.ind s is : .sort (E.get a.head).block.level{a.levels} :=
  (hb.ind_of_fields hE hΓ ha hi (fun hσ => hb.nonrecursive hE hσ.target (ha.map hσ))).1

theorem Computable.ind_eq {ps : Fin ι.nparams → Nf E ℓ n}
    {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (ha : ComputableArgs E Γ a)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get a.head).block.indexType a.levels s a.params is i)
    (hz : (E.get a.head).block.level{a.levels} ≠ .zero)
    (hn : ∀ p, E[Γ] ⊢ a.params p ⇓ ps p : (E.get a.head).block.paramType a.levels a.params p)
    (hm : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢ a.inputs i ⇓ as i :
      .sort ((E.get a.head).block.inputLevels i){a.levels}) :
    Computable E Γ (a.ind s is) = Terms E Γ (a.ind s is)
      (Accessible E (fun Γ => ComputableAt E Γ) Γ a.head s a.levels ps as) :=
  (hb.ind_of_fields hE hΓ ha hi (fun hσ => hb.nonrecursive hE hσ.target (ha.map hσ))).2 hz hn hm

theorem Valid.ind (hE : EnvWF E) (hb : ValidBlock E ℓ (E.get a.head).block)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels})
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get a.head).block.indexType a.levels s a.params is i) :
    E[Γ] ⊨ a.ind s is : .sort (E.get a.head).block.level{a.levels} := by
  constructor
  intro m Δ σ w
  rw [IndArgs.ind_subst]
  exact .ind (a := a.subst σ) hE w.target hb (.of_valid (a := a) w hp ha) (fun i => by
    have h := (hi i).subst w
    rw [Inductive.indexType_subst] at h
    exact h)

variable {ps : Subst ζ ℓ ι.nparams n}

theorem ValidSubst.params {D : Inductive ζ ι}
    (hp : ∀ p, E[Γ] ⊨ ps p : D.paramType ls ps p) :
    ValidSubst E D.params{ls} Γ ps :=
  .of_valid ((D.forall_paramSubst ls (ps₂ := ps) (fun a _ => Valid E Γ a)).mpr hp)


end Formation

section Constructor

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nposFields n}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}

theorem ValidBlock.target (hb : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : (I.ctors s c).ordinaryFieldExpr ls ps fs f)
    (i : Fin (ι.nindices s)) :
    let is := (I.ctors s c).targetIndex ls ps fs
    E[Γ] ⊩ is i : I.indexType ls s ps is i := by
  have .intro _ _ _ ht _ _ _ := hb
  have w := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs) I hΓ hp hf
  have h := (ht ls s c i).subst w
  simpa [Ctor.targetIndex, Subst.wkN] using! h

theorem ValidBlock.positive (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (r : Fin (ι.ctors s c).nposFields) :
    let C := (E.get a.head).block.ctors s c
    E[Γ] ⊩ C.positiveFieldExpr a fs r :
      .sort ((C.positive r).level E (E.get a.head).block Level.param){a.levels} := by
  have .intro _ _ _ _ _ hr _ := hb
  have w := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs) _ hΓ ha.params hf
  simp only [PosField.level_instL, Level.inst_param_tuple]
  apply ValidField.computable hE (hr a.levels r) w rfl rfl (by simp) ha
  intro _ n Γ b s is he hΓ h hi
  rw [← he] at hi ⊢
  exact .ind hE hΓ (he.symm ▸ hb) h hi

theorem Computable.ctor (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (hr : ∀ r, E[Γ] ⊩ rs r : ((E.get a.head).block.ctors s c).positiveFieldExpr a fs r) :
    E[Γ] ⊩ a.ctor s c fs rs :
      a.ind s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) := by
  have hi := hb.target (s := s) (c := c) (fs := fs) hΓ ha.params hf
  have ht := Defeq.ctor_congr (a₁ := a) (a₂ := a) (s := s) (c := c)
    (fds₁ := fs) (fds₂ := fs) (posFds₁ := rs) (posFds₂ := rs) hE (.id hΓ) (ha.typed hE hΓ hb)
    (fun f => (hf f).typed) (fun r => (hr r).typed)
  by_cases hz : (E.get a.head).block.level{a.levels} = .zero
  · have hd := Computable.ind hE hΓ hb ha hi
    rw [hz] at hd
    exact .of_proof hE hΓ hd ht
  have ⟨_, _, hn, hm⟩ := ha.reify hE hΓ hb
  have ⟨_, hf'⟩ := Fin.exists_forall fun f => (hf f).reify hE hΓ
  have ⟨_, hr'⟩ := Fin.exists_forall fun r => (hr r).reify hE hΓ
  rw [Computable.ind_eq hE hΓ hb ha hi hz hn hm]
  refine ⟨ht, .ctor (b := a) (fs := fs) (rs := rs) (.refl .ctor) hn hm hf' hr' ?_ ?_⟩
  · intro m Δ σ hσ f
    have h := (hf f).map hσ
    exact ComputableAt.intro (eq_typeName h.typed.regular).symm h
  intro m Δ σ hσ r
  have h := (hr r).map hσ
  have .intro hd hx := h
  exact ((hd.fieldAccessible hE (Computes.computable hE _) hσ.target le_rfl).mp hx).2

theorem Valid.ctor (hE : EnvWF E) (hb : ValidBlock E ℓ (E.get a.head).block)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels})
    (hf : ∀ f, E[Γ] ⊨ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (hr : ∀ r, E[Γ] ⊨ rs r : ((E.get a.head).block.ctors s c).positiveFieldExpr a fs r) :
    E[Γ] ⊨ a.ctor s c fs rs :
      a.ind s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) := by
  constructor
  intro m Δ σ w
  rw [IndArgs.ctor_subst, IndArgs.ind_subst, Ctor.targetIndex_tuple_subst]
  exact .ctor hE w.target hb (.of_valid w hp ha)
    (fun f => by simpa using (hf f).subst w)
    (fun r => by simpa using! (hr r).subst w)

theorem Computable.projection {maj : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (h : Projectible ι s c) (f : (ι.ctors s c).Field)
    (hm : E[Γ] ⊩ maj : a.ind s h.indices)
    (ht : E[Γ] ⊩ h.projectionType E a f maj : .sort u) :
    E[Γ] ⊩ .proj f.index maj : h.projectionType E a f maj := by
  have hargs := ha.typed hE hΓ hb
  have hproj {x y} (he : E[Γ] ⊢ x ≡ y : a.ind s h.indices) :=
    h.projection_congr hE (.id hΓ) f hargs he
  by_cases hz : (E.get a.head).block.level{a.levels} = .zero
  · have hi := h.indType (a := a) hargs.params hargs.inputs
    rw [hz] at hi
    have he := projectionType_prop hE hΓ h f hi hm.typed
    rw [(Defeq.uniqTy hE hΓ ht.typed he).sort_inj hE hΓ] at ht
    exact .of_proof hE hΓ ht (hproj hm.typed).left
  have ⟨_, _, hn, hs⟩ := ha.reify hE hΓ hb
  have hd := hm.typed
  rw [Computable.ind_eq hE hΓ hb ha h.no_indices.elim hz hn hs] at hm
  have ⟨b, hh⟩ := hm.rel.head
  have he := (hh.here hE hΓ hd).defeq
  have ⟨hf, hr⟩ := (hm.rel.heads hh).projections hE hΓ hb hz ha.params hn hs
    (fun hf j => hb.positive hE hΓ ha hf j) h he.right hh.reduct.2
  apply Computable.expandHeads hE hΓ (Expr.proj f.index) hh hd
  · intro x y hs hxy hyb
    exact ⟨.proj hs, (hproj hxy).retype hE hΓ (hproj (he.trans (hxy.trans hyb).symm)).right⟩
  have he' := (hproj he).right
  cases f with
  | inl f => exact (hf f).conv hE hΓ ht he'
  | inr j => exact (hr j).conv hE hΓ ht he'

theorem Valid.projection {maj : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hb : ValidBlock E ℓ (E.get a.head).block)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels})
    (h : Projectible ι s c) (f : (ι.ctors s c).Field)
    (hm : E[Γ] ⊨ maj : a.ind s h.indices)
    (ht : E[Γ] ⊨ h.projectionType E a f maj : .sort u) :
    E[Γ] ⊨ .proj f.index maj : h.projectionType E a f maj := by
  refine ⟨fun w => ?_⟩
  simpa using Computable.projection hE w.target hb (.of_valid w hp ha) h f
    (by simpa using hm.subst w) (by simpa using ht.subst w)

end Constructor

section Quotient

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ .init_quot} {u v : Level ℓ} {α r β f p a b : Expr ζ ℓ n}
  {α' r' : Nf E ℓ n}

variable (hE : EnvWF E)
include hE

theorem Computable.quotLiftMk {α₁ r₁ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α)
    (hβ : E[Γ] ⊢ β : .sort v) (hf : E[Γ] ⊢ f : .forallE α β.wk)
    (hp : E[Γ] ⊢ p : Quot.compatType (E.get η).eqHead v α r β f)
    (hd : E[Γ] ⊢ α₁ ⇓ α' : .sort u) (he : E[Γ] ⊢ r₁ ⇓ r' : Quot.relType α₁)
    (ha : E[Γ] ⊢ a : α) (h : E[Γ] ⊩ .app f a : β) :
    E[Γ] ⊩ .quotLift η u v α r β f p (.quotMk η u α₁ r₁ a) : β := by
  have ed := hα.defeq hE hΓ hd
  have er := hr.defeq hE hΓ he
  have hm := Defeq.quotMkDF (η := η) ed er ha
  have hl := Defeq.quotLiftDF ed.left er.left hβ hf hp hm.symm
  have hi := Defeq.quotIota ed.left er.left hβ hf hp ha hl.right h.typed
  exact h.expand .quotIota (hl.trans hi)

omit hE in
private theorem Reducible.quot (hd : Reducible E Γ u α (Computable E Γ α))
    (ht : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α) :
    Reducible E Γ (.max .one u) (.quot η u α r)
      (Terms E Γ (.quot η u α r) (QuotTerms E Γ η u α' r' (Computable E Γ α))) :=
  .intro (.refl .quot (.quotDF ht.typed hr.typed)) (.quot ht hr) (.quot (hd.mono (by simp [rank])))

theorem Computable.quotLift (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α)
    (hβ : E[Γ] ⊩ β : .sort v)
    (hπ : E[Γ] ⊩ .forallE α β.wk : .sort (.imax u v))
    (hf : E[Γ] ⊩ f : .forallE α β.wk)
    (hp : E[Γ] ⊩ p : Quot.compatType (E.get η).eqHead v α r β f)
    (ha : E[Γ] ⊩ a : .quot η u α r) :
    E[Γ] ⊩ .quotLift η u v α r β f p a : β := by
  by_cases h : v = .zero
  · subst v
    exact .of_proof hE hΓ hβ (.quotLiftDF hα.typed hr.typed hβ.typed hf.typed hp.typed ha.typed)
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr'⟩ := hr.reify hE hΓ
  have hab := ha
  rw [(hd.quot ht hr').eq_computable hE hΓ] at hab
  suffices ∀ {b}, E[Γ] ⊢ a ↠ b → E[Γ] ⊩ .quotLift η u v α r β f p b : β →
      E[Γ] ⊩ .quotLift η u v α r β f p a : β by
    cases hab.rel with
    | mk hh hd he _ hb =>
      have hc := Computable.app hE hΓ hπ (by simpa using hβ) hf hb
      rw [Expr.inst_wk] at hc
      exact this hh (hc.quotLiftMk hE hΓ ht hr' hβ.typed hf.typed hp.typed hd he hb.typed)
    | neutral hne =>
      have .intro hh hz := hne
      have he := Defeq.uniqTy hE hΓ (hz.typed hE hΓ) (hh.here hE hΓ hab.typed).defeq.right
      have ⟨_, hβ'⟩ := hβ.reify hE hΓ
      have ⟨_, hf'⟩ := hf.reify hE hΓ
      have ⟨_, hp'⟩ := hp.reify hE hΓ
      exact this hh ((hβ.decode hE hΓ).reflect hE hΓ
        (.quotLift ht hr' hβ' hf' hp' hz he))
  intro b hh hb
  refine hb.expandHeads hE hΓ (Expr.quotLift η u v α r β f p) hh hab.typed ?_
  intro d e hs he _
  exact ⟨.quotLift hs, .quotLiftDF hα.typed hr.typed hβ.typed hf.typed hp.typed he⟩

theorem Valid.relType (hα : E[Γ] ⊨ α : .sort u) :
    E[Γ] ⊨ Quot.relType α : .sort (.imax u (.imax u .one)) :=
  hα.forallE hE ((hα.wk α).forallE hE (.sort .zero))

theorem Computable.quot (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α) :
    E[Γ] ⊩ .quot η u α r : .sort (.max .one u) := by
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr⟩ := hr.reify hE hΓ
  exact .universe (hd.quot ht hr)

theorem Computable.quotMk (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α) (ha : E[Γ] ⊩ a : α) :
    E[Γ] ⊩ .quotMk η u α r a : .quot η u α r := by
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr'⟩ := hr.reify hE hΓ
  have ⟨_, ha'⟩ := ha.reify hE hΓ
  have he := Defeq.quotMkDF (η := η) hα.typed hr.typed ha.typed
  exact .intro (hd.quot ht hr') ⟨he, .mk (.refl .quotMk) ht hr' ha' ha⟩

theorem Valid.eqApp {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block)
    (hd : ValidBlock E ℓ (E.get ηeq).block)
    (hβ : E[Γ] ⊨ β : .sort v) (ha : E[Γ] ⊨ a : β) (hb : E[Γ] ⊨ b : β) :
    E[Γ] ⊨ Quot.eqApp ηeq v β a b : .prop := by
  have h := Valid.ind (Γ := Γ) (a := ⟨ηeq, ![v], ![β, a], nofun⟩) (s := 0) (is := ![b])
    hE hd (fun
      | ⟨0, _⟩ => by simpa! [hEq, Inductive.paramType] using hβ
      | ⟨1, _⟩ => by simpa! [hEq, Inductive.paramType] using ha)
    nofun (fun
      | ⟨0, _⟩ => by simpa! [hEq, Inductive.indexType, Ctx.proj] using hb)
  simpa! [hEq, IndArgs.ind] using! h

theorem Valid.compatType {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block)
    (hd : ValidBlock E ℓ (E.get ηeq).block)
    (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α)
    (hβ : E[Γ] ⊨ β : .sort v) (hf : E[Γ] ⊨ f : .forallE α β.wk) :
    E[Γ] ⊨ Quot.compatType ηeq v α r β f : .prop := by
  let Δ := (Γ.snoc α).snoc α.wk
  have hd' : E[Δ] ⊨ α.wk.wk : .sort u := (hα.wk α).wk α.wk
  have ha : E[Δ] ⊨ .var (Fin.last n).castSucc : α.wk.wk := by
    simpa [Δ] using Valid.var (E := E) (Γ := Δ) (Fin.last n).castSucc
  have hb : E[Δ] ⊨ .var (Fin.last (n + 1)) : α.wk.wk := by
    simpa [Δ] using Valid.var (E := E) (Γ := Δ) (Fin.last (n + 1))
  have hr' : E[Δ] ⊨ r.wk.wk : Quot.relType α.wk.wk := by
    simpa [Δ, Expr.wk, Quot.relType] using (hr.wk α).wk α.wk
  have hr₁ := Valid.app hE hd' ((hd'.wk _).forallE hE (.sort .zero)) hr' ha
  rw [Expr.inst, Expr.subst, ← Expr.inst, Expr.inst_wk] at hr₁
  have he := Valid.app hE hd' (.sort .zero) hr₁ hb
  have hc : E[Δ] ⊨ β.wk.wk : .sort v := (hβ.wk α).wk α.wk
  have hf' : E[Δ] ⊨ f.wk.wk : .forallE α.wk.wk β.wk.wk.wk := by
    simpa [Δ, Expr.wk] using (hf.wk α).wk α.wk
  have ht := hc.wk α.wk.wk
  have hfa := Valid.app hE hd' ht hf' ha
  have hfb := Valid.app hE hd' ht hf' hb
  rw [Expr.inst_wk] at hfa hfb
  have eq := Valid.eqApp hE hEq hd hc hfa hfb
  have h := hα.forallE hE ((hα.wk α).forallE hE (he.forallE hE (eq.wk _)))
  convert h using 1
  · simp (disch := omega) [Quot.compatType, Quot.eqApp, Expr.wk, Expr.appList,
      Expr.wkFrom, Fin.fun_vecCons, Fin.const_fin_one]
    exact funext nofun
  · simp [Level.imax_zero, Expr.prop]

theorem Valid.quot (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α) :
    E[Γ] ⊨ .quot η u α r : .sort (.max .one u) := by
  refine ⟨fun w => ?_⟩
  have h := hr.subst w
  simp only [Expr.subst, Expr.wk_subst_lift] at h
  exact .quot hE w.target (hα.subst w) h

theorem Valid.quotMk (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α)
    (ha : E[Γ] ⊨ a : α) :
    E[Γ] ⊨ .quotMk η u α r a : .quot η u α r := by
  refine ⟨fun w => ?_⟩
  have er := hr.subst w
  simp only [Expr.subst, Expr.wk_subst_lift] at er
  exact .quotMk hE w.target (hα.subst w) er (ha.subst w)

theorem Valid.quotLift (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α)
    (hβ : E[Γ] ⊨ β : .sort v) (hf : E[Γ] ⊨ f : .forallE α β.wk)
    (hp : E[Γ] ⊨ p : Quot.compatType (E.get η).eqHead v α r β f)
    (ha : E[Γ] ⊨ a : .quot η u α r) :
    E[Γ] ⊨ .quotLift η u v α r β f p a : β := by
  refine ⟨fun w => ?_⟩
  have ht := (hα.forallE hE (hβ.wk α)).subst w
  have er := hr.subst w
  have ef := hf.subst w
  have ep := hp.subst w
  have ea := ha.subst w
  simp only [Expr.subst, Expr.wk_subst_lift] at er ef ea ht
  rw [Quot.compatType_subst] at ep
  exact Computable.quotLift hE w.target (hα.subst w) er (hβ.subst w) ht ef ep ea

end Quotient

section ValidEq

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}

/-- `a` and `b` are definitionally equal at `A` and both are valid at `A`. -/
structure ValidEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a b A : Expr ζ ℓ n) : Prop where
  defeq : E[Γ] ⊢ a ≡ b : A
  left : E[Γ] ⊨ a : A
  right : E[Γ] ⊨ b : A

variable {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} {u : Level ℓ}
  {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ τ : Subst ζ ℓ m n}

variable (hE : EnvWF E)
include hE

theorem ValidEq.of_valid (he : E[Γ] ⊢ a ≡ b : A) (ha : E[Γ] ⊨ a : A) (hb : E[Γ] ⊨ b : B) :
    ValidEq E Γ a b A := by
  refine ⟨he, ha, ⟨fun w => ?_⟩⟩
  have .intro hr _ := ha.subst w
  exact (hb.subst w).conv hE w.target (.universe hr) (he.right.substitution w.typed)

theorem ValidEq.rightAt (h : ValidEq E Γ a b A) (ht : E[Γ] ⊨ B : .sort u)
    (he : E[Γ] ⊢ A ≡ B : .sort u) : E[Γ] ⊨ b : B :=
  h.right.conv hE ht (.defeqDF he h.defeq.right)

theorem ValidEq.conv (h : ValidEq E Γ a b A) (ht : ValidEq E Γ A B (.sort u)) :
    E[Γ] ⊨ b : B :=
  h.rightAt hE ht.right ht.defeq

theorem ValidEq.rel (h : ValidEq E Γ a b (Quot.relType A)) (ht : ValidEq E Γ A B (.sort u)) :
    E[Γ] ⊨ b : Quot.relType B :=
  h.rightAt hE (ht.right.relType hE) (Quot.relType_congr ht.defeq)

theorem ValidSubst.of_eq (hΔ : E[Δ] ⊨ ok)
    (h : ∀ i, ValidEq E Γ (σ i) (τ i) ((Δ.get i).subst σ)) :
    ValidSubst E Δ Γ σ ∧ ValidSubst E Δ Γ τ := by
  have he : E[Γ] ⊢ σ ≡ τ ⊣ Δ := fun i => (h i).defeq
  refine ⟨.of_valid (fun i => (h i).left), ⟨fun w => hΔ.relatedOfTypes w.target ?_⟩⟩
  intro i u ht
  have hb := ((he.symm (hΔ.identity hE).target).left i).substitution w.typed
  rw [Expr.subst_subst] at hb
  exact ((h i).right.subst w).conv hE w.target ht hb

variable {ι : IndSig} {D : Inductive ζ ι} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem ValidEq.params (hΔ : E[D.params{ls}] ⊨ ok)
    (hp : ∀ p, ValidEq E Γ (ps₁ p) (ps₂ p) (D.paramType ls ps₁ p)) :
    ∀ p, E[Γ] ⊨ ps₂ p : D.paramType ls ps₂ p := by
  have ⟨_, w⟩ := ValidSubst.of_eq hE hΔ ((D.forall_paramSubst ls (ValidEq E Γ)).mpr hp)
  exact (D.forall_paramSubst ls (ps₂ := ps₂) (fun a _ => Valid E Γ a)).mp
    (fun p => (Valid.var p).substitution w)

theorem ValidEq.args (hΔ : E[(D.argTele s){ls}] ⊨ ok)
    (hp : ∀ p, ValidEq E Γ (ps₁ p) (ps₂ p) (D.paramType ls ps₁ p))
    (hi : ∀ i, ValidEq E Γ (is₁ i) (is₂ i) (D.indexType ls s ps₁ is₁ i)) :
    (∀ p, E[Γ] ⊨ ps₂ p : D.paramType ls ps₂ p) ∧
    ∀ i, E[Γ] ⊨ is₂ i : D.indexType ls s ps₂ is₂ i := by
  have ⟨_, w⟩ := ValidSubst.of_eq hE hΔ ((D.forall_argSubst ls (ValidEq E Γ)).mpr ⟨hp, hi⟩)
  exact (D.forall_argSubst ls (ps₂ := ps₂) (is₂ := is₂) (fun a _ => Valid E Γ a)).mp
    (fun j => (Valid.var j).substitution w)

end ValidEq

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀}

/--
In a valid context, semantic equality requires definitional equality and validity of
both terms at the common type.
-/
def model (ℓ : Nat) (pre : Env.Prefix E₀ E) : Interpretation E₀ ℓ :=
  .comap pre (fun {_} Γ a b A => E[Γ] ⊨ ok → ValidEq E Γ a b A)

end Metalean.Normalisation
