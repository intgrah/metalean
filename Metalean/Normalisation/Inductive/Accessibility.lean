/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Candidates

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}

abbrev CandidateFamily (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Candidates ζ ℓ n

variable {P : CandidateFamily ζ ℓ}

def CandidateFamily.atType (P : CandidateFamily ζ ℓ) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (A : Expr ζ ℓ n) : Candidates ζ ℓ n :=
  P Γ (typeName E Γ A)

theorem CandidateFamily.conv (P : CandidateFamily ζ ℓ) {A B : Expr ζ ℓ n}
    (he : E[Γ] ⊢ A ≡ B typ) : P.atType E Γ A = P.atType E Γ B := by
  unfold atType
  rw [typeName_eq he]

abbrev TypeFamily (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Level ℓ → Prop

abbrev TypePredicate (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop

structure ClosedUnderElim (E : Env ζ) (P : CandidateFamily ζ ℓ)
    (D : TypeFamily ζ ℓ) (R : TypePredicate ζ ℓ) : Prop where
  normal : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {A}, E[Γ] ⊢ ok → R Γ A → ∃ u x, E[Γ] ⊢ A ⇓ x : .sort u
  map : ∀ {n m} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ A},
    Embedding E Γ Δ σ → R Γ A → R Δ (A.subst σ)
  app : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {T A B u}, E[Γ] ⊢ ok → R Γ T →
    E[Γ] ⊢ T ↠ .forallE A B : .sort u → u ≠ .zero →
    (∃ v, D Γ A v) ∧ ∀ x, E[Γ] ⊢ x : A → P.atType E Γ A x →
    (∃ y, E[Γ] ⊢ x ⇓ y : A) ∧ R Γ (B.inst x)
  field : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι} {s c T is u}, E[Γ] ⊢ ok →
    R Γ T → E[Γ] ⊢ T ↠ b.ind s is : .sort u → u ≠ .zero → (E.get b.head).block.Projection E s c →
    let C := (E.get b.head).block.ctors s c
    ∀ fs f, (∀ g < f, E[Γ] ⊢ fs g : C.ordinaryFieldExpr b.levels b.params fs g) →
    (∀ g < f, P.atType E Γ (C.ordinaryFieldExpr b.levels b.params fs g) (fs g)) →
    (∃ v, D Γ (C.ordinaryFieldExpr b.levels b.params fs f) v) ∧
    R Γ (C.ordinaryFieldExpr b.levels b.params fs f)
  recursive : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι} {s c T is u}, E[Γ] ⊢ ok →
    R Γ T → E[Γ] ⊢ T ↠ b.ind s is : .sort u → u ≠ .zero → (E.get b.head).block.Projection E s c →
    let C := (E.get b.head).block.ctors s c
    ∀ fs, (∀ f, E[Γ] ⊢ fs f : C.ordinaryFieldExpr b.levels b.params fs f) →
    (∀ f, P.atType E Γ (C.ordinaryFieldExpr b.levels b.params fs f) (fs f)) →
    ∀ j, R Γ (C.recursiveFieldExpr b fs j)

judgement ElimType (E : Env ζ) (P : CandidateFamily ζ ℓ) (D : TypeFamily ζ ℓ)
    (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) : Prop where

  ClosedUnderElim E P D R
  R Γ A
  ──────────────────── intro {R : TypePredicate ζ ℓ}
  ElimType E P D Γ A

abbrev ElimTypeAt (E : Env ζ) (P : CandidateFamily ζ ℓ) :=
  fun {n} (Γ : Ctx ζ ℓ 0 n) => ElimType E P (fun _ _ _ => True) Γ

namespace ElimType

variable {D : TypeFamily ζ ℓ} {A T : Expr ζ ℓ n} {u : Level ℓ}

theorem closed : ClosedUnderElim E P D (fun Γ => ElimType E P D Γ) where
  normal hΓ h := by
    have .intro r ha := h
    exact r.normal hΓ ha
  map hσ h := by
    have .intro r ha := h
    exact .intro r (r.map hσ ha)
  app hΓ h ht hu := by
    have .intro r ha := h
    have ⟨hd, hb⟩ := r.app hΓ ha ht hu
    exact ⟨hd, fun x hx hp => (hb x hx hp).imp_right (.intro r)⟩
  field hΓ h ht hu hs fs f hf hp := by
    have .intro r ha := h
    have ⟨hd, hb⟩ := r.field hΓ ha ht hu hs fs f hf hp
    exact ⟨hd, .intro r hb⟩
  recursive hΓ h ht hu hs fs hf hp j := by
    have .intro r ha := h
    exact .intro r (r.recursive hΓ ha ht hu hs fs hf hp j)

theorem expand (hE : EnvWF E) (ht : E[Γ] ⊢ A ↠ T : .sort u) (h : ElimType E P D Γ T) :
    ElimType E P D Γ A := by
  let R : TypePredicate ζ ℓ := fun Δ B =>
    ElimType E P D Δ B ∨ ∃ v C, E[Δ] ⊢ B ↠ C : .sort v ∧ ElimType E P D Δ C
  refine .intro (R := R) ?_ (.inr ⟨_, _, ht, h⟩)
  have head {m} {Δ : Ctx ζ ℓ 0 m} {B C v} (hb : R Δ B)
      (hc : E[Δ] ⊢ B ↠ C : .sort v) : ∃ X, ElimType E P D Δ X ∧ E[Δ] ⊢ X ↠ C : .sort v := by
    rcases hb with hb | ⟨_, _, hr, hb⟩
    · exact ⟨_, hb, hc⟩
    obtain rfl := hr.unique hc
    exact ⟨_, hb, .refl hc.reduct.2 hc.defeq.right⟩
  constructor
  · intro m Δ B hΔ hb
    rcases hb with hb | ⟨_, _, hr, hb⟩
    · exact closed.normal hΔ hb
    have ⟨_, _, hn⟩ := closed.normal hΔ hb
    obtain rfl := (Defeq.uniqTy hE hΔ hn.typed hr.defeq.right).sort_inj hE hΔ
    exact ⟨_, _, hr.normal_type (hn.canonical_type hr.reduct.2)⟩
  · intro m p Δ Θ σ B hσ hb
    rcases hb with hb | ⟨_, _, hr, hb⟩
    · exact .inl (closed.map hσ hb)
    exact .inr ⟨_, _, hr.map hσ, closed.map hσ hb⟩
  · intro m Δ B C F v hΔ hb hc hv
    have ⟨_, hx, hr⟩ := head hb hc
    have ⟨hd, hf⟩ := closed.app hΔ hx hr hv
    exact ⟨hd, fun x ha hp => (hf x ha hp).imp_right Or.inl⟩
  · intro m Δ ι b s c B is v hΔ hb hc hv hs _ fs f hf hp
    have ⟨_, hx, hr⟩ := head hb hc
    have ⟨hd, ht⟩ := closed.field hΔ hx hr hv hs fs f hf hp
    exact ⟨hd, .inl ht⟩
  · intro m Δ ι b s c B is v hΔ hb hc hv hs _ fs hf hp j
    have ⟨_, hx, hr⟩ := head hb hc
    exact .inl (closed.recursive hΔ hx hr hv hs fs hf hp j)

end ElimType

inductive Atomic {E : Env ζ} {ℓ n : Nat} : Level ℓ → Form E ℓ n .normal → Prop where
  | proof {x} : Atomic .zero x
  | sort {u v} : Atomic u (.sort v)
  | neutral {u z} : Atomic u (.ne z)
  | quot {u η v α r} : Atomic u (.quot η v α r)

mutual

judgement Accessible (E : Env ζ) (P : CandidateFamily ζ ℓ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Head ζ (.inductive ι) →
    Fin ι.nsorts → (Fin ι.nlevels → Level ℓ) →
    (Fin ι.nparams → Form E ℓ n .normal) →
    ((i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal) → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a ↠ a₀
  E[Γ] ⊢ A ⇓ .ind η s ls ps as is : .sort (E.get η).block.level{ls}
  E[Γ] ⊢ a₀ ⇓ₙₑ z : A
  ElimTypeAt E P Γ A
  ──────────────────── neutral {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls ps as is a a₀ A z}
  Accessible E P Γ η s ls ps as a

  E[Γ] ⊢ a ↠ b.ctor s c fs rs
  ∀ p, E[Γ] ⊢ b.params p ⇓ ps p : (E.get b.head).block.paramType b.levels b.params p
  ∀ i, E[Γ ++ (E.get b.head).block.inputTele b.levels b.params i] ⊢ b.inputs i ⇓ as i :
    .sort ((E.get b.head).block.inputLevels i){b.levels}
  ∀ f, E[Γ] ⊢ fs f ⇓ fs' f :
    ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f
  ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get b.head).block.ctors s c).recursiveFieldExpr b fs r
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ f,
    P.atType E Δ ((((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f).subst σ)
      ((fs f).subst σ)
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ r,
    FieldAccessible E P Δ ((((E.get b.head).block.ctors s c).recursiveFieldExpr b fs r).subst σ)
      ((rs r).subst σ)
  ──────────────────── ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {s c ps as a fs rs} {fs' : Fin (ι.ctors s c).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s c).nrecFields → Form E ℓ n .normal}
  Accessible E P Γ b.head s b.levels ps as a

judgement FieldAccessible (E : Env ζ) (P : CandidateFamily ζ ℓ) :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ A ≡ T typ
  E[Γ] ⊢ T ⇓ x : .sort u
  Atomic u x
  P.atType E Γ A a
  ──────────────────── atom {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A T x u a}
  FieldAccessible E P Γ A a

  E[Γ] ⊢ A ≡ .forallE D B typ
  E[Γ] ⊢ .forallE D B ⇓ .forallE d c : .sort u
  u ≠ .zero
  ∃ f₀, E[Γ] ⊢ f ↠ f₀
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ x,
    P.atType E Δ (D.subst σ) x →
    FieldAccessible E P Δ (B.subst (σ.extend x)) (.app (f.subst σ) x)
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A D B d c u f}
  FieldAccessible E P Γ A f

  E[Γ] ⊢ A ≡ T typ
  E[Γ] ⊢ T ⇓ .ind η s ls ps as is : .sort (E.get η).block.level{ls}
  (E.get η).block.level{ls} ≠ .zero
  Accessible E P Γ η s ls ps as a
  ──────────────────── ind {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {A T s ls ps as is a}
  FieldAccessible E P Γ A a

end

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}
  {s : Fin ι.nsorts} {a b A B : Expr ζ ℓ n} {ps : Fin ι.nparams → Form E ℓ n .normal}
  {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal} {σ : Subst ζ ℓ n m}

theorem FieldAccessible.conv (he : E[Γ] ⊢ A ≡ B typ) (ha : FieldAccessible E P Γ A a) :
    FieldAccessible E P Γ B a := by
  cases ha with
  | atom ht hn hx hp => exact .atom (he.symm.trans ht) hn hx (P.conv he ▸ hp)
  | pi ht hn hu hh h => exact .pi (he.symm.trans ht) hn hu hh h
  | ind ht hn hu h => exact .ind (he.symm.trans ht) hn hu h

theorem FieldAccessible.atom_iff {u : Level ℓ} {x : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ A ⇓ x : .sort u) (hx : Atomic u x) :
    FieldAccessible E P Γ A a ↔ P.atType E Γ A a := by
  constructor
  · intro ha
    cases ha with
    | atom _ _ _ hp => exact hp
    | pi he hn hu _ _ =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      subst x
      cases hx
      exact (hu (he.level_eq hE hΓ ht.typed hn.typed).symm).elim
    | ind he hn hu _ =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      subst x
      cases hx
      exact (hu (he.level_eq hE hΓ ht.typed hn.typed).symm).elim
  · exact fun hp => .atom (.ofDefEq ht.typed) ht hx hp

theorem FieldAccessible.ind_iff {is : Fin (ι.nindices s) → Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : (E.get η).block.level{ls} ≠ .zero)
    (ht : E[Γ] ⊢ A ⇓ .ind η s ls ps as is : .sort (E.get η).block.level{ls}) :
    FieldAccessible E P Γ A a ↔ Accessible E P Γ η s ls ps as a := by
  constructor
  · intro ha
    cases ha with
    | atom he hn hx _ =>
      have e := hn.eq_of_defeq hE hΓ (he.symm.sortEq hE hΓ hn.typed) ht
      cases e
      cases hx
      exact (hu (he.level_eq hE hΓ ht.typed hn.typed)).elim
    | pi he hn _ _ _ =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      cases e
    | ind he hn _ ha =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      cases e
      exact ha
  · exact fun ha => .ind (.ofDefEq ht.typed) ht hu ha

theorem FieldAccessible.pi_iff {u : Level ℓ} {D : Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    {d : Form E ℓ n .normal} {c : Form E ℓ (n + 1) .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
    (ht : E[Γ] ⊢ .forallE D T ⇓ .forallE d c : .sort u)
    (hp : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ x,
      P.atType E Δ (D.subst σ) x → E[Δ] ⊢ x : D.subst σ) :
    FieldAccessible E P Γ (.forallE D T) a ↔
      (∃ f, E[Γ] ⊢ a ↠ f) ∧
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ x,
      P.atType E Δ (D.subst σ) x →
      FieldAccessible E P Δ (T.subst (σ.extend x)) (.app (a.subst σ) x) := by
  constructor
  · intro ha
    cases ha with
    | atom he hn hx _ =>
      have e := hn.eq_of_defeq hE hΓ (he.symm.sortEq hE hΓ hn.typed) ht
      cases e
      cases hx
      exact (hu (he.level_eq hE hΓ ht.typed hn.typed)).elim
    | pi he _ _ hh ha =>
      have ⟨hd, hb, _⟩ := he.forallE_inj hE hΓ
      exact ⟨hh, fun hσ x hx => by
        have hd' := hd.substitution hσ.typed
        have hb' := hb.substitution (SubstEq.extend (hp hσ x hx) hσ.typed)
        exact (ha hσ x (P.conv hd' ▸ hx)).conv hb'.symm⟩
    | ind he hn _ _ =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      cases e
  · intro ⟨hh, ha⟩
    exact .pi (.ofDefEq ht.typed) ht hu hh ha

namespace Accessible

theorem head (h : Accessible E P Γ η s ls ps as a) : ∃ b, E[Γ] ⊢ a ↠ b := by
  cases h with
  | neutral hh | ctor hh => exact ⟨_, hh⟩

theorem map (hσ : Embedding E Γ Δ σ) (ha : Accessible E P Γ η s ls ps as a) :
    Accessible E P Δ η s ls (fun p => (ps p).rename hσ.index)
      (fun i => (as i).rename (Ren.liftN hσ.index _)) (a.subst σ) := by
  cases ha with
  | neutral h ht hn he =>
    have .intro hr ha := he
    exact .neutral (h.map hσ) (ht.map hσ) (hn.map hσ) (.intro hr (hr.map hσ ha))
  | @ctor _ _ _ b _ _ _ _ _ fs rs fs' rs' h hp hi hf hr ho hc =>
    exact .ctor (b := b.subst σ) (fs := fs.comp σ) (rs := rs.comp σ)
      (fs' := fun f => (fs' f).rename hσ.index) (rs' := fun r => (rs' r).rename hσ.index)
      (h.map hσ)
      (fun p => by simpa [IndArgs.subst, Subst.comp] using (hp p).map hσ)
      (fun i => by simpa [IndArgs.subst, Subst.comp] using (hi i).map_liftN hσ)
      (fun f => by simpa [IndArgs.subst, Subst.comp] using (hf f).map hσ)
      (fun r => by simpa [IndArgs.subst, Subst.comp] using (hr r).map hσ)
      (fun hτ f => by simpa [IndArgs.subst, Subst.comp, Subst.comp_assoc] using ho (hσ.comp hτ) f)
      (fun hτ r => by simpa [IndArgs.subst, Subst.comp, Subst.comp_assoc] using hc (hσ.comp hτ) r)

theorem expand (hs : E[Γ] ⊢ a ↝ b) (he : E[Γ] ⊢ a ≡ b : A)
    (ha : Accessible E P Γ η s ls ps as b) : Accessible E P Γ η s ls ps as a := by
  cases ha with
  | neutral h ht hn hr => exact .neutral (.step hs he h) ht hn hr
  | ctor h hp hi hf hr ho hc => exact .ctor (.step hs he h) hp hi hf hr ho hc

theorem heads (hb : E[Γ] ⊢ a ↠ b) (ha : Accessible E P Γ η s ls ps as a) :
    Accessible E P Γ η s ls ps as b := by
  cases ha with
  | neutral h ht hn hr =>
    obtain rfl := hb.unique h
    exact .neutral hb.target ht hn hr
  | ctor h hp hi hf hr ho hc =>
    cases hb.unique h
    exact .ctor hb.target hp hi hf hr ho hc

end Accessible

private theorem related_type_heads {U V : Expr ζ ℓ n} {u v w : Level ℓ}
    {x y : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ A ↠ V : .sort u) (he : E[Γ] ⊢ A ≡ U typ)
    (hn₁ : E[Γ] ⊢ A ⇓ x : .sort v) (hn₂ : E[Γ] ⊢ U ⇓ y : .sort w) :
    ∃ W, (E[Γ] ⊢ U ↠ W : .sort u) ∧ (E[Γ] ⊢ V ⇓ᵥ x : .sort v) ∧
      (E[Γ] ⊢ W ⇓ᵥ x : .sort u) ∧ E[Γ] ⊢ V ≡ W typ := by
  obtain rfl := he.level_eq hE hΓ ht.defeq.left hn₂.typed
  obtain rfl := hn₁.eq_of_defeq hE hΓ (he.sortEq hE hΓ hn₁.typed) hn₂
  have ⟨_, hr₁, hc₁⟩ := hn₁.type_inv
  have ⟨W, hr₂, hc₂⟩ := hn₂.type_inv
  obtain rfl := hr₁.unique ht
  exact ⟨W, hr₂, hc₁, hc₂, (TypeEq.ofDefEq ht.defeq.symm).trans (he.trans (.ofDefEq hr₂.defeq))⟩

private theorem related_pi_heads {U B₁ : Expr ζ ℓ n} {C₁ : Expr ζ ℓ (n + 1)}
    {u v w : Level ℓ} {x y : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ A ↠ .forallE B₁ C₁ : .sort u) (he : E[Γ] ⊢ A ≡ U typ)
    (hn₁ : E[Γ] ⊢ A ⇓ x : .sort v) (hn₂ : E[Γ] ⊢ U ⇓ y : .sort w) :
    ∃ B₂ C₂, (E[Γ] ⊢ U ↠ .forallE B₂ C₂ : .sort u) ∧
      E[Γ] ⊢ .forallE B₁ C₁ ≡ .forallE B₂ C₂ typ := by
  have ⟨W, hr, hc₁, hc₂, hW⟩ := related_type_heads hE hΓ ht he hn₁ hn₂
  cases hc₁ with
  | ne _ _ _ hw => cases hw
  | pi =>
    cases hc₂ with
    | pi => exact ⟨_, _, hr, hW⟩

private theorem related_ind_heads {U : Expr ζ ℓ n} {b : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}
    {u v w : Level ℓ} {x y : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ A ↠ b.ind s is : .sort u) (he : E[Γ] ⊢ A ≡ U typ)
    (hn₁ : E[Γ] ⊢ A ⇓ x : .sort v) (hn₂ : E[Γ] ⊢ U ⇓ y : .sort w) :
    ∃ qs bs js, (E[Γ] ⊢ U ↠ .ind b.head s b.levels qs bs js : .sort u) ∧
      E[Γ] ⊢ .ind b.head s b.levels b.params b.inputs is ≡ .ind b.head s b.levels qs bs js typ := by
  have ⟨W, hr, hc₁, hc₂, hW⟩ := related_type_heads hE hΓ ht he hn₁ hn₂
  rw [IndArgs.ind] at hc₁
  cases hc₁ with
  | ne _ _ _ hw => cases hw
  | ind =>
    cases hc₂ with
    | ind => exact ⟨_, _, _, hr, hW⟩

private theorem transfer_field {Q : CandidateFamily ζ ℓ} {D : TypeFamily ζ ℓ}
    {b : IndArgs ζ ℓ n ι} {qs : Subst ζ ℓ ι.nparams n}
    {bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is : Subst ζ ℓ (ι.nindices s) n} {u : Level ℓ} {c : Fin (ι.nctors s)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : ElimType E Q D Γ B) (ht : E[Γ] ⊢ B ↠ .ind b.head s b.levels qs bs is : .sort u)
    (hu : u ≠ .zero) (hs : (E.get b.head).block.Projection E s c)
    (hp : ∀ p, E[Γ] ⊢ b.params p ≡ qs p : (E.get b.head).block.paramType b.levels b.params p)
    (fs : Subst ζ ℓ (ι.ctors s c).nfields n) (f : Fin (ι.ctors s c).nfields) :
    let C := (E.get b.head).block.ctors s c
    (∀ g < f, E[Γ] ⊢ fs g : C.ordinaryFieldExpr b.levels b.params fs g) →
    (∀ g < f, Q.atType E Γ (C.ordinaryFieldExpr b.levels b.params fs g) (fs g)) →
    (∃ v, D Γ (C.ordinaryFieldExpr b.levels qs fs f) v) ∧
    ElimType E Q D Γ (C.ordinaryFieldExpr b.levels qs fs f) ∧
    E[Γ] ⊢ C.ordinaryFieldExpr b.levels b.params fs f ≡ C.ordinaryFieldExpr b.levels qs fs f typ := by
  intro C hf hq
  have hI := (hE.entryWF b.head).block
  have hC := hI.ctors s c
  have he g (hg : g ≤ f) : E[Γ] ⊢ C.ordinaryFieldExpr b.levels b.params fs g ≡
      C.ordinaryFieldExpr b.levels qs fs g typ :=
    .ofDefEq (hC.ordinaryFieldExpr_congr hI.params g hp (fun i hi => hf i (hi.trans_le hg)))
  have ⟨hv, hr⟩ := ElimType.closed.field (b := ⟨b.head, b.levels, qs, bs⟩) hΓ h ht hu hs fs f
    (fun g hg => (he g hg.le).conv (hf g hg))
    (fun g hg => Q.conv (he g hg.le) ▸ hq g hg)
  exact ⟨hv, hr, he f le_rfl⟩

theorem ElimType.transfer {Q : CandidateFamily ζ ℓ} {D : TypeFamily ζ ℓ}
    (hE : EnvWF E) (_ : E[Γ] ⊢ ok)
    (h : ElimTypeAt E P Γ A) (ht : ElimType E Q D Γ B) (he : E[Γ] ⊢ A ≡ B typ)
    (ha : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v},
      E[Δ] ⊢ ok → D Δ T v → P.atType E Δ T = Q.atType E Δ T) :
    ElimTypeAt E Q Γ A := by
  let R : TypePredicate ζ ℓ := fun Δ T =>
    ElimTypeAt E P Δ T ∧ ∃ U, ElimType E Q D Δ U ∧ E[Δ] ⊢ T ≡ U typ
  refine .intro (R := R) ?_ ⟨h, B, ht, he⟩
  constructor
  · intro m Δ T hΔ hR
    exact ElimType.closed.normal hΔ hR.1
  · intro m k Δ Θ σ T hσ hR
    have ⟨hh, U, hu, hu'⟩ := hR
    exact ⟨ElimType.closed.map hσ hh, U.subst σ, ElimType.closed.map hσ hu, hu'.substitution hσ.typed⟩
  · intro m Δ T B₁ C₁ u hΔ hR hr hz
    have ⟨h₁, U, h₂, hTU⟩ := hR
    have ⟨_, _, hn₁⟩ := ElimType.closed.normal hΔ h₁
    have ⟨_, _, hn₂⟩ := ElimType.closed.normal hΔ h₂
    have ⟨B₂, C₂, hr₂, he₂⟩ := related_pi_heads hE hΔ hr hTU hn₁ hn₂
    have ⟨hd, hc, _⟩ := he₂.forallE_inj hE hΔ
    have ⟨⟨v, hv⟩, hq⟩ := ElimType.closed.app hΔ h₂ hr₂ hz
    have ⟨_, hp⟩ := ElimType.closed.app hΔ h₁ hr hz
    have hpq := (P.conv hd).trans (ha hΔ hv)
    refine ⟨⟨v, trivial⟩, fun x hx hq' => ?_⟩
    have hq' := Q.conv hd ▸ hq'
    have ⟨hn, hx'⟩ := hp x hx (hpq.symm ▸ hq')
    exact ⟨hn, hx', C₂.inst x, (hq x (hd.conv hx) hq').2, hc.inst_congr₂ hx⟩
  · intro m Δ ι b s c T is u hΔ hR hr hz hs C fs f hf hq
    have ⟨h₁, U, h₂, hTU⟩ := hR
    have ⟨_, _, hn₁⟩ := ElimType.closed.normal hΔ h₁
    have ⟨_, _, hn₂⟩ := ElimType.closed.normal hΔ h₂
    have ⟨qs, bs, js, hr₂, he₂⟩ := related_ind_heads hE hΔ hr hTU hn₁ hn₂
    have ⟨_, hp, _, _⟩ := he₂.ind_inj hE hΔ
    have ⟨⟨v, hv⟩, hf₂, heq⟩ := transfer_field hE hΔ h₂ hr₂ hz hs hp fs f hf hq
    have hf₁ g (hg : g < f) :
        P.atType E Δ (C.ordinaryFieldExpr b.levels b.params fs g) (fs g) := by
      have ⟨⟨w, hw⟩, _, hg'⟩ := transfer_field hE hΔ h₂ hr₂ hz hs hp fs g
        (fun i hi => hf i (hi.trans hg)) (fun i hi => hq i (hi.trans hg))
      exact ((P.conv hg').trans (ha hΔ hw)).symm ▸ (Q.conv hg' ▸ hq g hg)
    exact ⟨⟨v, trivial⟩, (ElimType.closed.field hΔ h₁ hr hz hs fs f hf hf₁).2, _, hf₂, heq⟩
  · intro m Δ ι b s c T is u hΔ hR hr hz hs C fs hf hq j
    have ⟨h₁, U, h₂, hTU⟩ := hR
    have ⟨_, _, hn₁⟩ := ElimType.closed.normal hΔ h₁
    have ⟨_, _, hn₂⟩ := ElimType.closed.normal hΔ h₂
    have ⟨qs, bs, js, hr₂, he₂⟩ := related_ind_heads hE hΔ hr hTU hn₁ hn₂
    have ⟨_, hp, hb, _⟩ := he₂.ind_inj hE hΔ
    have hfield g := transfer_field hE hΔ h₂ hr₂ hz hs hp fs g (fun i _ => hf i) (fun i _ => hq i)
    have hf₁ g : P.atType E Δ (C.ordinaryFieldExpr b.levels b.params fs g) (fs g) := by
      have ⟨⟨v, hv⟩, _, hg⟩ := hfield g
      exact ((P.conv hg).trans (ha hΔ hv)).symm ▸ (Q.conv hg ▸ hq g)
    have hf₂ g := (hfield g).2.2.conv (hf g)
    have hq₂ g := Q.conv (hfield g).2.2 ▸ hq g
    have hC := (hE.entryWF b.head).block.ctors s c
    have heq := hC.recursiveFieldExpr_congr (a₁ := b) (a₂ := ⟨b.head, b.levels, qs, bs⟩)
      hE (.id hΔ) j rfl rfl hp hb hf
    exact ⟨ElimType.closed.recursive hΔ h₁ hr hz hs fs hf hf₁ j, _,
      ElimType.closed.recursive (b := ⟨b.head, b.levels, qs, bs⟩) hΔ h₂ hr₂ hz hs fs hf₂ hq₂ j, .ofDefEq heq⟩

theorem ElimType.mono {Q : CandidateFamily ζ ℓ} {D D' : TypeFamily ζ ℓ}
    (h : ElimType E P D Γ A)
    (hm : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v}, E[Δ] ⊢ ok → D Δ T v → D' Δ T v)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v}, E[Δ] ⊢ ok → D Δ T v → P.atType E Δ T = Q.atType E Δ T) :
    ElimType E Q D' Γ A := by
  have .intro (R := R) hR hA := h
  refine .intro (R := R) ?_ hA
  have field {m} {Δ : Ctx ζ ℓ 0 m} {ι} {b : IndArgs ζ ℓ m ι} {s c T is u}
      (hΔ : E[Δ] ⊢ ok) (hT : R Δ T) (hr : E[Δ] ⊢ T ↠ b.ind s is : .sort u)
      (hz : u ≠ .zero) (hs : (E.get b.head).block.Projection E s c)
      (fs : Subst ζ ℓ (ι.ctors s c).nfields m) (f : Fin (ι.ctors s c).nfields) :
      let C := (E.get b.head).block.ctors s c
      (∀ g < f, E[Δ] ⊢ fs g : C.ordinaryFieldExpr b.levels b.params fs g) →
      (∀ g ≤ f, Q.atType E Δ (C.ordinaryFieldExpr b.levels b.params fs g) (fs g)) →
      P.atType E Δ (C.ordinaryFieldExpr b.levels b.params fs f) (fs f) := by
    intro C hf hq
    induction f using Fin.strong_induction_on with
    | ind f ih =>
      have ⟨⟨v, hv⟩, _⟩ := hR.field hΔ hT hr hz hs fs f hf
        (fun g hg => ih g hg (fun i hi => hf i (hi.trans hg)) (fun i hi => hq i (hi.trans hg.le)))
      exact (he hΔ hv).symm ▸ hq f le_rfl
  exact {
    normal := hR.normal
    map := hR.map
    app := fun hΔ hT hr hz => by
      have ⟨⟨v, hv⟩, hc⟩ := hR.app hΔ hT hr hz
      exact ⟨⟨v, hm hΔ hv⟩, fun x hx hq => hc x hx ((he hΔ hv).symm ▸ hq)⟩
    field := fun hΔ hT hr hz hs fs f hf hq => by
      have ⟨⟨v, hv⟩, hc⟩ := hR.field hΔ hT hr hz hs fs f hf
        (fun g hg => field hΔ hT hr hz hs fs g (fun i hi => hf i (hi.trans hg))
          (fun i hi => hq i (hi.trans_lt hg)))
      exact ⟨⟨v, hm hΔ hv⟩, hc⟩
    recursive := fun hΔ hT hr hz hs fs hf hq j =>
      hR.recursive hΔ hT hr hz hs fs hf
        (fun g => field hΔ hT hr hz hs fs g (fun i _ => hf i) (fun i _ => hq i)) j
  }

end Metalean.Normalisation
