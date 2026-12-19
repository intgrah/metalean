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
  | neutral h ht hn => exact .neutral (h.map hσ) (ht.map hσ) (hn.map hσ)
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
  | neutral h ht hn => exact .neutral (.step hs he h) ht hn
  | ctor h hp hi hf hr ho hc => exact .ctor (.step hs he h) hp hi hf hr ho hc

theorem heads (hb : E[Γ] ⊢ a ↠ b) (ha : Accessible E P Γ η s ls ps as a) :
    Accessible E P Γ η s ls ps as b := by
  cases ha with
  | neutral h ht hn =>
    obtain rfl := hb.unique h
    exact .neutral hb.target ht hn
  | ctor h hp hi hf hr ho hc =>
    cases hb.unique h
    exact .ctor hb.target hp hi hf hr ho hc

end Accessible

end Metalean.Normalisation
