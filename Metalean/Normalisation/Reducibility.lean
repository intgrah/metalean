/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Accessibility
import Metalean.Meta.Judgement
import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean
namespace Normalisation

variable {ζ : Sigs} {ℓ n : Nat}

structure RecordView {E : Env ζ} {Γ : Ctx ζ ℓ 0 n}
    {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Form E ℓ n .normal)
    (A : Expr ζ ℓ n) (W : FieldDomains E Γ ι) : Prop where
  atExt : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) {a},
    Terms E Δ (A.subst σ)
      (Accessible E η ls (W.map hσ) (fun p => (ps p).rename hσ.index) s) a →
    ∃ y : Form E ℓ m .normal, E[Δ] ⊢ a ⇓ y : A.subst σ

def rank (u : Level ℓ) := u.eval fun _ => 1

abbrev Lower (ζ : Sigs) (ℓ k : Nat) :=
  ∀ {n}, Ctx ζ ℓ 0 n → (u : Level ℓ) → rank u < k → Candidates ζ ℓ n

mutual

judgement Layer (E : Env ζ) (k : Nat) (L : Lower ζ ℓ k) :
    {n : Nat} → Ctx ζ ℓ 0 n → Level ℓ → Expr ζ ℓ n → Candidates ζ ℓ n → Prop where

  E[Γ] ⊢ A ⇓ x : .sort u
  Shape E k L Γ u A x P
  ──────────────────── intro {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A u x P}
  Layer E k L Γ u A (Terms E Γ A P)

judgement Shape (E : Env ζ) (k : Nat) (L : Lower ζ ℓ k) :
    {n : Nat} → Ctx ζ ℓ 0 n → Level ℓ → Expr ζ ℓ n → Form E ℓ n .normal → Candidates ζ ℓ n → Prop where

  ──────────────────── proof {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A x}
  Shape E k L Γ .zero A x (fun _ => True)

  u ≠ .zero
  ──────────────────── neutral {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u A z}
  Shape E k L Γ u A (.ne z) (NeutralTerms E Γ)

  E[Γ] ⊢ A ↠ .sort v
  ──────────────────── sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A v} (h : rank v < k)
  Shape E k L Γ (.succ v) A (.sort v) (L Γ v h)

  v ≠ .zero
  E[Γ] ⊢ T ↠ .forallE A B
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
    Layer E k L Δ u (A.subst σ) (P hσ)
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (a : Expr ζ ℓ m), P hσ a →
    Layer E k L Δ v (B.subst (σ.extend a)) (Q hσ a)
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u v T A B d c}
    {P : Domain E Γ} {Q : Codomain E Γ}
  Shape E k L Γ (.imax u v) T (.forallE d c) (FunctionTerms P Q)

  E[Γ] ⊢ A ↠ .quot η u α₀ r₀
  Layer E k L Γ u α₀ P
  ──────────────────── quot {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A α₀ r₀ α r η u P}
  Shape E k L Γ (.max .one u) A (.quot η u α r) (QuotTerms E Γ η u α r P)

  (E.get η).block.level{ls} ≠ .zero
  ∀ p, E[Γ] ⊢ qs p ⇓ ps p : (E.get η).block.paramType ls qs p
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) t c,
    Domains E k L Δ (rank (E.get η).block.level{ls}) (Subst.comp qs σ)
      ((E.get η).block.ctors t c).ordinaryTele{ls} (W.ordinary hσ t c)
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) t c fs,
    W.ordinary hσ t c fs →
    ∀ r {p : Nat}
      (Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors t c).nfields) (ι.nparams + (ι.ctors t c).nfields + p)),
    Tele.Initial Ξ (((E.get η).block.ctors t c).recursive r).tele{ls} →
    Domains E k L Δ (rank (E.get η).block.level{ls}) (Fin.append (Subst.comp qs σ) fs) Ξ
      (W.recursive hσ t c fs r Ξ)
  ∀ {c}, (E.get η).block.IsStructure s c → RecordView η s ls ps A W
  ──────────────────── ind {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s ls ps is A} {W : FieldDomains E Γ ι} {qs : Subst ζ ℓ ι.nparams n}
  Shape E k L Γ (E.get η).block.level{ls} A (.ind η s ls ps is)
    (Accessible E η ls W ps s)

judgement Domains (E : Env ζ) (k : Nat) (L : Lower ζ ℓ k) :
    {n : Nat} → Ctx ζ ℓ 0 n → Nat → {m : Nat} → Subst ζ ℓ m n →
    {p : Nat} → Ctx ζ ℓ m (m + p) → Args ζ ℓ n p → Prop where

  ∀ xs, P xs
  ──────────────────── nil {n : Nat} {Γ : Ctx ζ ℓ 0 n} {j m} {σ : Subst ζ ℓ m n} {P : Args ζ ℓ n 0}
  Domains E k L Γ j σ .nil P

  rank u ≤ j
  Domains E k L Γ j σ Ξ P
  ∀ xs, P xs → Layer E k L Γ u (A.subst (Fin.append σ xs)) (Q xs)
  ∀ xs a, R (Fin.snoc xs a) ↔ P xs ∧ Q xs a
  ──────────────────── snoc {n : Nat} {Γ : Ctx ζ ℓ 0 n} {j m} {σ : Subst ζ ℓ m n}
    {p : Nat} {Ξ : Ctx ζ ℓ m (m + p)} {A : Expr ζ ℓ (m + p)} {u : Level ℓ}
    {P : Args ζ ℓ n p} {Q : Subst ζ ℓ p n → Candidates ζ ℓ n} {R : Args ζ ℓ n (p + 1)}
  Domains E k L Γ j σ (Ξ.snoc A) R

end

variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {k : Nat} {L : Lower ζ ℓ k} {u v : Level ℓ}
  {A a : Expr ζ ℓ n} {P : Candidates ζ ℓ n}

theorem Layer.typed (h : Layer E k L Γ u A P) (ha : P a) : E[Γ] ⊢ a : A := by
  cases h
  exact ha.typed

theorem Layer.typeNorm (h : Layer E k L Γ u A P) :
    ∃ x : Form E ℓ n .normal, E[Γ] ⊢ A ⇓ x : .sort u := by
  have .intro ht _ := h
  exact ⟨_, ht⟩

theorem Layer.ind_inv {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (h : Layer E k L Γ u (.ind η s ls ps is) P) :
    let v := (E.get η).block.level{ls}
    ∃ ps' is', ∃ W : FieldDomains E Γ ι,
      E[Γ] ⊢ .ind η s ls ps is ⇓ .ind η s ls ps' is' : .sort v ∧
      P = Terms E Γ (.ind η s ls ps is) (Accessible E η ls W ps' s) := by
  have .intro ht hs := h
  obtain ⟨rfl, _, _, rfl⟩ := ht.ind_inv
  generalize he : (E.get η).block.level{ls} = w at hs
  cases hs with
  | proof => exact (hz he).elim
  | ind => exact ⟨_, _, _, ht, rfl⟩

def below (E : Env ζ) (k : Nat) : Lower ζ ℓ k :=
  Nat.strongRecOn (motive := Lower ζ ℓ) k fun _ ih {_} Δ u hu a =>
    ∃ P, Layer E (rank u) (ih (rank u) hu) Δ u a P

abbrev Reducible (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ)
    (A : Expr ζ ℓ n) (P : Candidates ζ ℓ n) :=
  Layer E (rank u) (below E (rank u)) Γ u A P

theorem below_eq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) (hu : rank u < k) :
    below E k Γ u hu = fun A => ∃ P, Reducible E Γ u A P := by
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
      Shape E k' (Normalisation.below E k') Γ u A x P)
    (motive_3 := fun {_} Γ j {_} σ {_} Ξ P _ => min k j ≤ k' →
      Domains E k' (Normalisation.below E k') Γ j σ Ξ P) with
  | intro ht _ ih => exact .intro ht (ih hk)
  | proof => exact .proof
  | neutral hu => exact .neutral hu
  | @sort _ _ _ v hv ha hk =>
    have hlt : rank v < rank v.succ := by simp [rank]
    have hs := Shape.sort (E := E) (L := Normalisation.below E k') ((lt_min hv hlt).trans_le hk) ha
    rw [below_eq] at hs ⊢
    exact hs
  | pi hv ha _ _ ihd ihc hk =>
    rw [rank_imax _ hv] at hk
    exact .pi hv ha (fun hσ => ihd hσ (by omega)) (fun hσ a h => ihc hσ a h (by omega))
  | quot ha _ ih hk =>
    simp [rank] at hk
    exact .quot ha (ih (by unfold rank; omega))
  | ind hu hp _ _ hr iho ihr hk =>
    exact .ind hu hp (fun hσ t c => iho hσ t c hk)
      (fun {_ _ _} hσ t c fs hf r {_} Ξ hΞ => ihr hσ t c fs hf r Ξ hΞ hk) hr
  | nil hp => exact .nil hp
  | snoc hu _ _ hr ih ihd hk =>
    exact .snoc hu (ih hk) (fun xs hx => ihd xs hx (by omega)) hr

theorem Layer.mono {k' : Nat} (h : Layer E k (Normalisation.below E k) Γ u A P) (hk : k ≤ k') :
    Layer E k' (Normalisation.below E k') Γ u A P :=
  h.reindex ((min_le_left _ _).trans hk)

theorem Layer.reducible (h : Layer E k (Normalisation.below E k) Γ u A P) :
    Reducible E Γ u A P :=
  h.reindex (min_le_right _ _)

namespace Reducible

theorem sort (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) :
    Reducible E Γ (.succ u) (.sort u)
      (Terms E Γ (.sort u) fun A => ∃ P, Reducible E Γ u A P) := by
  have hu : rank u < rank u.succ := by simp [rank]
  have hs := Shape.sort (E := E) (Γ := Γ) (L := below E (rank u.succ)) (v := u) hu (.refl .sort)
  rw [below_eq] at hs
  exact .intro (normal_sort E Γ u) hs

theorem proof {x : Form E ℓ n .normal} (h : E[Γ] ⊢ A ⇓ x : .prop) :
    Reducible E Γ .zero A (Terms E Γ A fun _ => True) :=
  .intro h .proof

theorem neutral {z : Form E ℓ n .neutral} (h : E[Γ] ⊢ A ⇓ .ne z : .sort u) :
    ∃ P, Reducible E Γ u A P := by
  by_cases hu : u = .zero
  · subst u
    exact ⟨_, .proof h⟩
  exact ⟨_, .intro h (.neutral hu)⟩

theorem pi {B : Expr ζ ℓ (n + 1)}
    {d : Form E ℓ n .normal} {c : Form E ℓ (n + 1) .normal}
    {P : Domain E Γ} {Q : Codomain E Γ}
    (hv : v ≠ .zero)
    (ht : E[Γ] ⊢ .forallE A B ⇓ .forallE d c : .sort (.imax u v))
    (hd : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
      Reducible E Δ u (A.subst σ) (P hσ))
    (hc : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      (a : Expr ζ ℓ m), P hσ a →
      Reducible E Δ v (B.subst (σ.extend a)) (Q hσ a)) :
    Reducible E Γ (.imax u v) (.forallE A B) (Terms E Γ (.forallE A B) (FunctionTerms P Q)) := by
  refine .intro ht (.pi hv (.refl .pi) (fun hσ => (hd hσ).mono ?_)
    (fun hσ a ha => (hc hσ a ha).mono ?_))
  · rw [rank_imax _ hv]
    exact le_max_left _ _
  · rw [rank_imax _ hv]
    exact le_max_right _ _

end Reducible

end Normalisation

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig} {D : Inductive ζ ι}
  {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts} {C : Ctor ζ ι s csig}
  {ls : Fin ι.nlevels → Level ℓ}

theorem CtorWF.ordinaryBound (h : CtorWF E D C) (hz : D.level{ls} ≠ .zero) :
    TeleWF E (fun u => rank u ≤ rank D.level{ls}) D.params{ls} C.ordinaryTele{ls} := by
  refine (h.ordinaryTeleAux _ le_rfl).instLevel ls ?_
  intro u hu
  rcases hu with h₀ | hu
  · simp [h₀] at hz
  unfold rank
  rw [Level.eval_inst, Level.eval_inst]
  exact hu _

theorem CtorWF.recursiveBound (h : CtorWF E D C) (hz : D.level{ls} ≠ .zero)
    (r : Fin csig.nrecFields) :
    TeleWF E (fun u => rank u ≤ rank D.level{ls}) (D.params ++ C.ordinaryTele){ls}
      (C.recursive r).tele{ls} := by
  refine (h.recursive r).tele.instLevel ls ?_
  intro u hu
  have hp := (Level.eval_eq_zero_iff (ν := fun _ => 1) (by simp) _).not.mpr hz
  simp only [rank, Level.eval_inst] at hp ⊢
  exact Level.eval_le_of_imax_le hu hp

end Metalean
