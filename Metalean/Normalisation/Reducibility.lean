/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Read

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean
namespace Normalisation

section Candidates

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a b A B : Expr ζ ℓ n}

set_option hygiene false in
scoped notation:65 E "[" Γ "]" " ⊢ " a:66 " ↠ " b:66 => Heads E Γ a b

/--
`E[Γ] ⊢ a ↠ b` means that `a` evaluates to a weak-head form `b` with each step
justified by definitional equality at some type.
-/
judgement Heads (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a whnf
  ──────────────────── refl {a : Expr ζ ℓ n}
  E[Γ] ⊢ a ↠ a

  E[Γ] ⊢ a ↝ b
  E[Γ] ⊢ a ≡ b : A
  E[Γ] ⊢ b ↠ c
  ──────────────────── step {a b c A}
  E[Γ] ⊢ a ↠ c

namespace Heads

theorem reduct (h : E[Γ] ⊢ a ↠ b) :
    Relation.ReflTransGen (Step E Γ) a b ∧ E[Γ] ⊢ b whnf := by
  induction h with
  | refl hw => exact ⟨.refl, hw⟩
  | step hs _ _ ih => exact ⟨.head hs ih.1, ih.2⟩

theorem map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ↠ b) :
    E[Δ] ⊢ a.subst σ ↠ b.subst σ := by
  induction h with
  | refl hw => exact .refl (hw.map hσ)
  | step hs he _ ih => exact .step (hs.map hσ) (he.substitution hσ.typed) ih

theorem here (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ a ↠ b : A := by
  induction h with
  | refl hw => exact .refl hw ha
  | step hs he _ ih =>
    have he := he.retype hE hΓ ha
    exact .step hs he (ih he.right)

theorem target (h : E[Γ] ⊢ a ↠ b) : E[Γ] ⊢ b ↠ b :=
  .refl h.reduct.2

theorem unique (h₁ : E[Γ] ⊢ a ↠ A) (h₂ : E[Γ] ⊢ a ↠ B) : A = B :=
  reduct_unique h₁.reduct.1 h₁.reduct.2 h₂.reduct.1 h₂.reduct.2

end Heads

end

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- The candidate consists of terms of type `A` satisfying `P`. -/
structure Terms (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n)
    (P : Expr ζ ℓ n → Prop) (a : Expr ζ ℓ n) : Prop where
  typed : E[Γ] ⊢ a : A
  rel : P a

abbrev Domain (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :=
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → Expr ζ ℓ m → Prop

abbrev Codomain (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :=
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
    Embedding E Γ Δ σ → Expr ζ ℓ m → Expr ζ ℓ m → Prop

/--
`f` has a weak-head form and in every extension maps arguments in `P` to results
in the corresponding fibre of `Q`.
-/
structure FunctionTerms (P : Domain E Γ) (Q : Codomain E Γ) (f : Expr ζ ℓ n) : Prop where
  head : ∃ f₀, E[Γ] ⊢ f ↠ f₀
  app : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    {a}, P hσ a → Q hσ a (.app (f.subst σ) a)

/-- The term evaluates to a weak-head form that normalises to a neutral. -/
judgement NeutralTerms (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a ↠ b
  E[Γ] ⊢ b ⇓ₙₑ z : A
  ──────────────────── intro {a b A} {z : Neu E ℓ n}
  NeutralTerms E Γ a

/--
The term evaluates to a neutral or a quotient class whose representative normalises
and belongs to the carrier candidate `P`.
-/
judgement QuotTerms (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .init_quot)
    (u : Level ℓ) (α r : Nf E ℓ n) (P : Expr ζ ℓ n → Prop) : Expr ζ ℓ n → Prop where

  NeutralTerms E Γ a
  ──────────────────── neutral {a}
  QuotTerms E Γ η u α r P a

  E[Γ] ⊢ a ↠ .quotMk η u α₀ r₀ b
  E[Γ] ⊢ α₀ ⇓ α : .sort u
  E[Γ] ⊢ r₀ ⇓ r : Quot.relType α₀
  E[Γ] ⊢ b ⇓ b' : α₀
  P b
  ──────────────────── mk {a α₀ r₀ b} {b' : Nf E ℓ n}
  QuotTerms E Γ η u α r P a

end Candidates

section Accessibility

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}

/-- A predicate on terms indexed by a context and a type name. -/
abbrev CandidateFamily (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Prop

variable {P : CandidateFamily ζ ℓ}

/-- Membership in the candidate indexed by the definitional equality class of `A`. -/
def CandidateFamily.atType (P : CandidateFamily ζ ℓ) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (A : Expr ζ ℓ n) : Expr ζ ℓ n → Prop :=
  P Γ (typeName E Γ A)

theorem CandidateFamily.conv (P : CandidateFamily ζ ℓ) {A B : Expr ζ ℓ n}
    (he : E[Γ] ⊢ A ≡ B typ) : P.atType E Γ A = P.atType E Γ B := by
  unfold atType
  rw [typeName_eq he]

abbrev TypeFamily (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Level ℓ → Prop

abbrev TypePredicate (ζ : Sigs) (ℓ : Nat) :=
  ∀ {n : Nat}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop

/--
Types in `R` normalise and remain in `R` under embeddings, application to candidate
arguments and projection of fields.
-/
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
    R Γ T → E[Γ] ⊢ T ↠ b.ind s is : .sort u → u ≠ .zero → Projectible ι s c →
    let C := (E.get b.head).block.ctors s c
    ∀ fs f, (∀ g < f, E[Γ] ⊢ fs g : C.ordinaryFieldExpr b.levels b.params fs g) →
    (∀ g < f, P.atType E Γ (C.ordinaryFieldExpr b.levels b.params fs g) (fs g)) →
    (∃ v, D Γ (C.ordinaryFieldExpr b.levels b.params fs f) v) ∧
    R Γ (C.ordinaryFieldExpr b.levels b.params fs f)
  positive : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι} {s c T is u}, E[Γ] ⊢ ok →
    R Γ T → E[Γ] ⊢ T ↠ b.ind s is : .sort u → u ≠ .zero → Projectible ι s c →
    let C := (E.get b.head).block.ctors s c
    ∀ fs, (∀ f, E[Γ] ⊢ fs f : C.ordinaryFieldExpr b.levels b.params fs f) →
    (∀ f, P.atType E Γ (C.ordinaryFieldExpr b.levels b.params fs f) (fs f)) →
    ∀ j, R Γ (C.positiveFieldExpr b fs j)

/-- `A` belongs to some family of types closed under elimination. -/
judgement ElimType (E : Env ζ) (P : CandidateFamily ζ ℓ) (D : TypeFamily ζ ℓ)
    (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) : Prop where

  ClosedUnderElim E P D R
  R Γ A
  ──────────────────── intro {R : TypePredicate ζ ℓ}
  ElimType E P D Γ A

abbrev ElimTypeAt (E : Env ζ) (P : CandidateFamily ζ ℓ) :=
  fun {n} (Γ : Ctx ζ ℓ 0 n) => ElimType E P (fun _ _ _ => True) Γ

theorem ElimType.closed {D : TypeFamily ζ ℓ} :
    ClosedUnderElim E P D (fun Γ => ElimType E P D Γ) where
  normal hΓ := fun ⟨r, ha⟩ => r.normal hΓ ha
  map hσ := fun ⟨r, ha⟩ => ⟨r, r.map hσ ha⟩
  app hΓ := fun ⟨r, ha⟩ ht hu =>
    have ⟨hd, hb⟩ := r.app hΓ ha ht hu
    ⟨hd, fun x hx hp => (hb x hx hp).imp_right fun h => ⟨r, h⟩⟩
  field hΓ := fun ⟨r, ha⟩ ht hu hs fs f hf hp =>
    have ⟨hd, hb⟩ := r.field hΓ ha ht hu hs fs f hf hp
    ⟨hd, r, hb⟩
  positive hΓ := fun ⟨r, ha⟩ ht hu hs fs hf hp j =>
    ⟨r, r.positive hΓ ha ht hu hs fs hf hp j⟩

/-- Accessibility stops at propositions, sorts, neutral types and quotients. -/
inductive Atomic {E : Env ζ} {ℓ n : Nat} : Level ℓ → Nf E ℓ n → Prop where
  | proof {x} : Atomic .zero x
  | sort {u v} : Atomic u (.sort v)
  | neutral {u z} : Atomic u (.ne z)
  | quot {u η v α r} : Atomic u (.quot η v α r)

mutual

/--
The term is accessible at the given inductive sort and normalised parameters.
A constructor requires accessibility of its positive fields.
-/
judgement Accessible (E : Env ζ) (P : CandidateFamily ζ ℓ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Head ζ (.inductive ι) →
    Fin ι.nsorts → (Fin ι.nlevels → Level ℓ) →
    (Fin ι.nparams → Nf E ℓ n) →
    ((i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)) → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a ↠ a₀
  E[Γ] ⊢ A ⇓ .ind η s ls ps as is : .sort (E.get η).block.level{ls}
  E[Γ] ⊢ a₀ ⇓ₙₑ z : A
  ∀ {c}, Projectible ι s c → ∃ T U,
    E[Γ] ⊢ A ↠ T : .sort (E.get η).block.level{ls} ∧
    E[Γ] ⊢ U ↠ T : .sort (E.get η).block.level{ls} ∧ ElimTypeAt E P Γ U
  ──────────────────── neutral {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls ps as is a a₀ A z}
  Accessible E P Γ η s ls ps as a

  E[Γ] ⊢ a ↠ b.ctor s c fs rs
  ∀ p, E[Γ] ⊢ b.params p ⇓ ps p : (E.get b.head).block.paramType b.levels b.params p
  ∀ i, E[Γ ++ (E.get b.head).block.inputTele b.levels b.params i] ⊢ b.inputs i ⇓ as i :
    .sort ((E.get b.head).block.inputLevels i){b.levels}
  ∀ f, E[Γ] ⊢ fs f ⇓ fs' f :
    ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f
  ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get b.head).block.ctors s c).positiveFieldExpr b fs r
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ f,
    P.atType E Δ ((((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f).subst σ)
      ((fs f).subst σ)
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ → ∀ r,
    FieldAccessible E P Δ ((((E.get b.head).block.ctors s c).positiveFieldExpr b fs r).subst σ)
      ((rs r).subst σ)
  ──────────────────── ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {s c ps as a fs rs} {fs' : Fin (ι.ctors s c).nfields → Nf E ℓ n}
    {rs' : Fin (ι.ctors s c).nposFields → Nf E ℓ n}
  Accessible E P Γ b.head s b.levels ps as a

/--
The field is accessible at its type, following products through application and
inductive types through accessibility at the corresponding sort.
-/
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
  {s : Fin ι.nsorts} {a b A B : Expr ζ ℓ n} {ps : Fin ι.nparams → Nf E ℓ n}
  {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)} {σ : Subst ζ ℓ n m}

theorem Atomic.pi_zero {u : Level ℓ} {d : Nf E ℓ n} {c : Nf E ℓ (n + 1)}
    (h : Atomic u (.forallE d c)) : u = .zero := by
  cases h
  rfl

theorem Atomic.ind_zero {u : Level ℓ} {is : Fin (ι.nindices s) → Nf E ℓ n}
    (h : Atomic u (.ind η s ls ps as is)) : u = .zero := by
  cases h
  rfl

theorem Atomic.conv {u v : Level ℓ} {x y : Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ)
    (ha : E[Γ] ⊢ A ⇓ x : .sort u) (hb : E[Γ] ⊢ B ⇓ y : .sort v) (h : Atomic u x) :
    Atomic v y :=
  he.level_eq hE hΓ ha.typed hb.typed ▸ ha.eq_of_defeq hE hΓ (he.sortEq hE hΓ ha.typed) hb ▸ h

theorem FieldAccessible.conv (he : E[Γ] ⊢ A ≡ B typ) (ha : FieldAccessible E P Γ A a) :
    FieldAccessible E P Γ B a := by
  cases ha with
  | atom ht hn hx hp => exact .atom (he.symm.trans ht) hn hx (P.conv he ▸ hp)
  | pi ht hn hu hh h => exact .pi (he.symm.trans ht) hn hu hh h
  | ind ht hn hu h => exact .ind (he.symm.trans ht) hn hu h

theorem FieldAccessible.atom_iff {u : Level ℓ} {x : Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ A ⇓ x : .sort u) (hx : Atomic u x) :
    FieldAccessible E P Γ A a ↔ P.atType E Γ A a := by
  constructor
  · intro ha
    cases ha with
    | atom _ _ _ hp => exact hp
    | pi he hn hu _ _ => exact (hu (hx.conv hE hΓ he ht hn).pi_zero).elim
    | ind he hn hu _ => exact (hu (hx.conv hE hΓ he ht hn).ind_zero).elim
  · exact fun hp => .atom (.ofDefEq ht.typed) ht hx hp

theorem FieldAccessible.ind_iff {is : Fin (ι.nindices s) → Nf E ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hu : (E.get η).block.level{ls} ≠ .zero)
    (ht : E[Γ] ⊢ A ⇓ .ind η s ls ps as is : .sort (E.get η).block.level{ls}) :
    FieldAccessible E P Γ A a ↔ Accessible E P Γ η s ls ps as a := by
  constructor
  · intro ha
    cases ha with
    | atom he hn hx _ => exact (hu (hx.conv hE hΓ he.symm hn ht).ind_zero).elim
    | pi he hn _ _ _ =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      cases e
    | ind he hn _ ha =>
      have e := ht.eq_of_defeq hE hΓ (he.sortEq hE hΓ ht.typed) hn
      cases e
      exact ha
  · exact fun ha => .ind (.ofDefEq ht.typed) ht hu ha

theorem FieldAccessible.pi_iff {u : Level ℓ} {D : Expr ζ ℓ n} {T : Expr ζ ℓ (n + 1)}
    {d : Nf E ℓ n} {c : Nf E ℓ (n + 1)}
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
    | atom he hn hx _ => exact (hu (hx.conv hE hΓ he.symm hn ht).pi_zero).elim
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
    refine .neutral (h.map hσ) (ht.map hσ) (hn.map hσ) fun hj => ?_
    have ⟨_, _, hr, hu, ha⟩ := he hj
    exact ⟨_, _, hr.map hσ, hu.map hσ, ElimType.closed.map hσ ha⟩
  | @ctor _ _ _ b _ _ _ _ _ fs rs fs' rs' h hp hi hf hr ho hc =>
    exact .ctor (b := b.subst σ) (fs := fs.comp σ) (rs := rs.comp σ)
      (fs' := fun f => (fs' f).rename hσ.index) (rs' := fun r => (rs' r).rename hσ.index)
      (h.map hσ)
      (fun p => by simpa using (hp p).map hσ)
      (fun i => by simpa using (hi i).map_liftN hσ)
      (fun f => by simpa using (hf f).map hσ)
      (fun r => by simpa using (hr r).map hσ)
      (fun hτ f => by simpa [Subst.comp_assoc] using ho (hσ.comp hτ) f)
      (fun hτ r => by simpa [Subst.comp_assoc] using hc (hσ.comp hτ) r)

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
    {x y : Nf E ℓ n}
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
    {u v w : Level ℓ} {x y : Nf E ℓ n}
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
    {u v w : Level ℓ} {x y : Nf E ℓ n}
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
    (hu : u ≠ .zero) (hs : Projectible ι s c)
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
  refine ⟨?_, show R Γ A from ⟨h, B, ht, he⟩⟩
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
    exact ⟨hn, hx', C₂.inst x, (hq x (hd.conv hx) hq').2,
      hc.substitution (SubstEq.extend (by simpa using hx) (SubstWF.id hΔ))⟩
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
    have heq := hC.positiveFieldExpr_congr (a₁ := b) (a₂ := ⟨b.head, b.levels, qs, bs⟩)
      hE (.id hΔ) j ⟨rfl, rfl, hp, hb⟩ hf
    exact ⟨ElimType.closed.positive hΔ h₁ hr hz hs fs hf hf₁ j, _,
      ElimType.closed.positive (b := ⟨b.head, b.levels, qs, bs⟩) hΔ h₂ hr₂ hz hs fs hf₂ hq₂ j, .ofDefEq heq⟩

theorem ElimType.mono {Q : CandidateFamily ζ ℓ} {D D' : TypeFamily ζ ℓ}
    (h : ElimType E P D Γ A)
    (hm : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v}, E[Δ] ⊢ ok → D Δ T v → D' Δ T v)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v}, E[Δ] ⊢ ok → D Δ T v → P.atType E Δ T = Q.atType E Δ T) :
    ElimType E Q D' Γ A := by
  have ⟨hR, hA⟩ := h
  rename_i R
  refine ⟨?_, hA⟩
  have field {m} {Δ : Ctx ζ ℓ 0 m} {ι} {b : IndArgs ζ ℓ m ι} {s c T is u}
      (hΔ : E[Δ] ⊢ ok) (hT : R Δ T) (hr : E[Δ] ⊢ T ↠ b.ind s is : .sort u)
      (hz : u ≠ .zero) (hs : Projectible ι s c)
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
    positive := fun hΔ hT hr hz hs fs hf hq j =>
      hR.positive hΔ hT hr hz hs fs hf
        (fun g => field hΔ hT hr hz hs fs g (fun i _ => hf i) (fun i _ => hq i)) j
  }

end Accessibility

variable {ζ : Sigs} {ℓ n : Nat}

def rank (u : Level ℓ) := u.eval fun _ => 1

abbrev Lower (ζ : Sigs) (ℓ k : Nat) :=
  ∀ {n}, Ctx ζ ℓ 0 n → (u : Level ℓ) → rank u < k → Expr ζ ℓ n → Prop

mutual

/--
At stage `k`, head evaluation of the type and a canonical normal form of its head
determine a shape. The candidate consists of terms of the original type satisfying
the predicate specified by that shape.
-/
judgement Layer (E : Env ζ) (k : Nat) (L : Lower ζ ℓ k) :
    {n : Nat} → Ctx ζ ℓ 0 n → Level ℓ → Expr ζ ℓ n → (Expr ζ ℓ n → Prop) → Prop where

  E[Γ] ⊢ A ↠ A₀ : .sort u
  E[Γ] ⊢ A₀ ⇓ᵥ x : .sort u
  Shape E k L Γ u A₀ x P
  ──────────────────── intro {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A A₀ u x P}
  Layer E k L Γ u A (Terms E Γ A P)

/-- The level, weak-head type and its normal form specify the predicate on candidate terms. -/
judgement Shape (E : Env ζ) (k : Nat) (L : Lower ζ ℓ k) :
    {n : Nat} → Ctx ζ ℓ 0 n → Level ℓ → Expr ζ ℓ n → Nf E ℓ n → (Expr ζ ℓ n → Prop) → Prop where

  ──────────────────── proof {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A x}
  Shape E k L Γ .zero A x (fun _ => True)

  u ≠ .zero
  ──────────────────── neutral {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u A z}
  Shape E k L Γ u A (.ne z) (NeutralTerms E Γ)

  ──────────────────── sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v} (h : rank v < k)
  Shape E k L Γ (.succ v) (.sort v) (.sort v) (L Γ v h)

  v ≠ .zero
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
    Layer E k L Δ u (A.subst σ) (P hσ)
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (a : Expr ζ ℓ m), P hσ a →
    Layer E k L Δ v (B.subst (σ.extend a)) (Q hσ a)
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v A B d c}
    {P : Domain E Γ} {Q : Codomain E Γ}
  Shape E k L Γ (.imax u v) (.forallE A B) (.forallE d c) (FunctionTerms P Q)

  Layer E k L Γ u α₀ P
  ──────────────────── quot {n : Nat} {Γ : Ctx ζ ℓ 0 n} {α₀ r₀ α r η u P}
  Shape E k L Γ (.max .one u) (.quot η u α₀ r₀) (.quot η u α r) (QuotTerms E Γ η u α r P)

  (E.get η).block.level{ls} ≠ .zero
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A v}, D Δ A v → rank v ≤ rank (E.get η).block.level{ls}
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {A v}, E[Δ] ⊢ ok → D Δ A v → Layer E k L Δ v A (P.atType E Δ A)
  ∀ Q : CandidateFamily ζ ℓ,
    (∀ {p} {Θ : Ctx ζ ℓ 0 p} {B w}, E[Θ] ⊢ ok → D Θ B w → Q.atType E Θ B = P.atType E Θ B) →
    ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
    let ps' := fun p => (ps p).rename hσ.index
    let as' := fun i => (as i).rename (Ren.liftN hσ.index _)
    Accessible E P Δ η s ls ps' as' = Accessible E Q Δ η s ls ps' as'
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) {a},
    E[Δ] ⊢ a : (Expr.ind η s ls qs bs js).subst σ →
    E[Δ] ⊢ a whnf →
    Accessible E P Δ η s ls (fun p => (ps p).rename hσ.index)
      (fun i => (as i).rename (Ren.liftN hσ.index _)) a →
    ∃ y, E[Δ] ⊢ a ⇓ᵥ y : (Expr.ind η s ls qs bs js).subst σ
  ElimType E P D Γ (.ind η s ls qs bs js)
  ──────────────────── ind {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s ls ps as is qs bs js} {D : TypeFamily ζ ℓ} {P : CandidateFamily ζ ℓ}
  Shape E k L Γ (E.get η).block.level{ls} (.ind η s ls qs bs js) (.ind η s ls ps as is)
    (Accessible E P Γ η s ls ps as)

end

variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {k : Nat} {L : Lower ζ ℓ k} {u v : Level ℓ}
  {A a : Expr ζ ℓ n} {P : Expr ζ ℓ n → Prop}

theorem Layer.typed (h : Layer E k L Γ u A P) (ha : P a) : E[Γ] ⊢ a : A := by
  cases h
  exact ha.typed

theorem Layer.typeNorm :
    Layer E k L Γ u A P → ∃ x : Nf E ℓ n, E[Γ] ⊢ A ⇓ x : .sort u
  | ⟨ht, hc, _⟩ => ⟨_, ht.normal_type hc⟩

theorem Layer.ind_inv {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (h : Layer E k L Γ u (.ind η s ls ps as is) P) :
    let v := (E.get η).block.level{ls}
    ∃ ps' as' is', ∃ Q : CandidateFamily ζ ℓ,
      E[Γ] ⊢ .ind η s ls ps as is ⇓ .ind η s ls ps' as' is' : .sort v ∧
      P = Terms E Γ (.ind η s ls ps as is) (Accessible E Q Γ η s ls ps' as') := by
  have ⟨hr, hc, hs⟩ := h
  obtain rfl := hr.unique (.refl .ind hr.defeq.left)
  have ht := hr.normal_type hc
  obtain ⟨rfl, _, _, _, rfl⟩ := ht.ind_inv
  generalize he : (E.get η).block.level{ls} = w at hs
  cases hs with
  | proof => exact (hz he).elim
  | ind => exact ⟨_, _, _, _, ht, rfl⟩

def below (E : Env ζ) (k : Nat) : Lower ζ ℓ k :=
  Nat.strongRecOn (motive := Lower ζ ℓ) k fun _ ih {_} Δ u hu a =>
    ∃ P, Layer E (rank u) (ih (rank u) hu) Δ u a P

/--
`E[Γ] ⊩ A : .sort u ∣ P` means that `P` is a reducibility candidate for `A` at level `u`,
given by a layer at the rank of `u`.
-/
abbrev Reducible (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ)
    (A : Expr ζ ℓ n) (P : Expr ζ ℓ n → Prop) :=
  Layer E (rank u) (below E (rank u)) Γ u A P

scoped syntax:65 term:66 "[" term "]" " ⊩ " term:66 " : " term:51 " ∣ " term:51 : term

scoped macro_rules
  | `($E[$Γ] ⊩ $A : .sort $u ∣ $P) => `(Reducible $E $Γ $u $A $P)

@[app_unexpander Reducible]
meta def Reducible.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $u $A $P) => `($E[$Γ] ⊩ $A : .sort $u ∣ $P)
  | _ => throw ()

theorem below_eq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) (hu : rank u < k) :
    below E k Γ u hu = fun A => ∃ P, E[Γ] ⊩ A : .sort u ∣ P := by
  unfold below
  rw [Nat.strongRecOn_eq]
  rfl

theorem rank_imax (u : Level ℓ) (hv : v ≠ .zero) :
    rank (.imax u v) = max (rank u) (rank v) := by
  have hv' := (Level.eval_eq_zero_iff (ν := fun _ => 1) (by simp) v).not.mpr hv
  simp [rank, Nat.imax, hv']

private theorem Layer.reindex {k' : Nat} (h : Layer E k (Normalisation.below E k) Γ u A P)
    (hk : min k (rank u) ≤ k') :
    Layer E k' (Normalisation.below E k') Γ u A P := by
  induction h using Layer.rec
    (motive_2 := fun Γ u A x P _ => min k (rank u) ≤ k' →
      Shape E k' (Normalisation.below E k') Γ u A x P) with
  | intro hr hc _ ih => exact ⟨hr, hc, ih hk⟩
  | proof => exact .proof
  | neutral hu => exact .neutral hu
  | @sort _ Γ v hv hk =>
    have hlt : rank v < rank v.succ := by simp [rank]
    have hs := Shape.sort (E := E) (Γ := Γ) (L := Normalisation.below E k') ((lt_min hv hlt).trans_le hk)
    rw [below_eq] at hs ⊢
    exact hs
  | pi hv _ _ ihd ihc hk =>
    rw [rank_imax _ hv] at hk
    exact .pi hv (fun hσ => ihd hσ (by omega)) (fun hσ a h => ihc hσ a h (by omega))
  | quot _ ih hk =>
    simp [rank] at hk
    exact .quot (ih (by unfold rank; omega))
  | ind hu hb _ he hr ht ih hk =>
    exact .ind hu hb (fun hw h => ih hw h ((min_le_min_left _ (hb h)).trans hk)) he hr ht

theorem Layer.mono {k' : Nat} (h : Layer E k (Normalisation.below E k) Γ u A P) (hk : k ≤ k') :
    Layer E k' (Normalisation.below E k') Γ u A P :=
  h.reindex ((min_le_left _ _).trans hk)

theorem Layer.reducible (h : Layer E k (Normalisation.below E k) Γ u A P) :
    E[Γ] ⊩ A : .sort u ∣ P :=
  h.reindex (min_le_right _ _)

namespace Reducible

theorem sort (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) :
    E[Γ] ⊩ .sort u : .sort (.succ u) ∣
      Terms E Γ (.sort u) fun A => ∃ P, E[Γ] ⊩ A : .sort u ∣ P := by
  have hu : rank u < rank u.succ := by simp [rank]
  have hs := Shape.sort (E := E) (Γ := Γ) (L := below E (rank u.succ)) (v := u) hu
  rw [below_eq] at hs
  exact ⟨.refl .sort .sortDF, .sort, hs⟩

theorem proof {x : Nf E ℓ n} (h : E[Γ] ⊢ A ⇓ x : .prop) :
    E[Γ] ⊩ A : .sort .zero ∣ Terms E Γ A fun _ => True := by
  have ⟨_, hr, hc⟩ := h.type_inv
  exact ⟨hr, hc, .proof⟩

theorem neutral {z : Neu E ℓ n} (h : E[Γ] ⊢ A ⇓ .ne z : .sort u) :
    ∃ P, E[Γ] ⊩ A : .sort u ∣ P := by
  by_cases hu : u = .zero
  · subst u
    exact ⟨_, .proof h⟩
  have ⟨_, hr, hc⟩ := h.type_inv
  exact ⟨_, hr, hc, .neutral hu⟩

theorem pi {B : Expr ζ ℓ (n + 1)}
    {d : Nf E ℓ n} {c : Nf E ℓ (n + 1)}
    {P : Domain E Γ} {Q : Codomain E Γ}
    (hv : v ≠ .zero)
    (ht : E[Γ] ⊢ .forallE A B ⇓ .forallE d c : .sort (.imax u v))
    (hd : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
      E[Δ] ⊩ A.subst σ : .sort u ∣ P hσ)
    (hc : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      (a : Expr ζ ℓ m), P hσ a →
      E[Δ] ⊩ B.subst (σ.extend a) : .sort v ∣ Q hσ a) :
    E[Γ] ⊩ .forallE A B : .sort (.imax u v) ∣ Terms E Γ (.forallE A B) (FunctionTerms P Q) := by
  refine ⟨.refl .pi ht.typed, ht.canonical_type .pi, .pi hv (fun hσ => (hd hσ).mono ?_)
    fun hσ a ha => (hc hσ a ha).mono ?_⟩
  · rw [rank_imax _ hv]
    exact le_max_left _ _
  · rw [rank_imax _ hv]
    exact le_max_right _ _

end Reducible

end Normalisation

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig} {D : Inductive ζ ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {C : Ctor ζ ι s c}
  {ls : Fin ι.nlevels → Level ℓ}

theorem CtorWF.ordinaryBound (h : CtorWF E D C) (hz : D.level{ls} ≠ .zero) :
    TeleWF E (fun u => rank u ≤ rank D.level{ls}) D.params{ls} C.ordinaryTele{ls} :=
  (h.ordinaryTeleAux _ le_rfl).instLevel ls fun hu => Inductive.LevelOK.inst_le hu hz (fun _ => 1)

theorem CtorWF.positiveBound (h : CtorWF E D C) (hz : D.level{ls} ≠ .zero)
    (r : Fin (ι.ctors s c).nposFields) :
    rank ((C.positive r).level E D Level.param){ls} ≤ rank D.level{ls} :=
  (h.levelOK r).inst_le hz (fun _ => 1)

end Metalean
