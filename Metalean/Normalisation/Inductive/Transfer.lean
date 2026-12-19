/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Ordinary
public import Metalean.Normalisation.Inductive.Positive

import Metalean.Injectivity.Inversion
import Metalean.Typing.Inductive
import Metalean.Typing.Substitution

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n} {P Q : CandidateFamily ζ ℓ}
  {A B a : Expr ζ ℓ n} {u v : Level ℓ} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ} {s : Fin ι.nsorts}
  {ps : Fin ι.nparams → Form E ℓ n .normal}
  {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}

private theorem FieldAccessible.of_computable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hP : Computes E P k) (hQ : Computes E Q k) (ha : E[Γ] ⊢ a : A)
    (he : E[Γ] ⊢ A ≡ B typ) (hu : rank u ≤ k) (ht : E[Γ] ⊩ B : .sort u)
    (h : FieldAccessible E P Γ A a) :
    FieldAccessible E Q Γ A a := by
  have hr := ht.decode hE hΓ
  have hc := (hr.fieldAccessible hE hP hΓ hu).mpr ⟨he.conv ha, h.conv he⟩
  exact ((hr.fieldAccessible hE hQ hΓ hu).mp hc).2.conv he.symm

private theorem Positive.atomic {x : Form E ℓ n .normal}
    (h : Positive E Γ u A) (hn : E[Γ] ⊢ A ⇓ x : .sort u) (hx : Atomic u x) :
    E[Γ] ⊩ A : .sort u := by
  by_cases hz : u = .zero
  · subst u
    exact .universe (Reducible.proof hn)
  cases h with
  | computed ht => exact ht
  | pi =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv hn
    generalize he : Level.imax _ _ = w at hx hz
    cases hx
    exact (hz rfl).elim
  | @ind _ _ _ η ls =>
    obtain ⟨_, _, _, _, rfl⟩ := hn.ind_inv
    generalize he : (E.get η).block.level{ls} = w at hx hz
    cases hx
    exact (hz rfl).elim

theorem Accessible.transfer {qs : Subst ζ ℓ ι.nparams n}
    {bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hE : EnvWF E) (hP : Computes E P k) (hQ : Computes E Q k)
    (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hu : rank (E.get η).block.level{ls} ≤ k)
    (hb : ValidBlock E ℓ (E.get η).block)
    (hp : ∀ p, E[Γ] ⊩ qs p : (E.get η).block.paramType ls qs p)
    (hi : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ xs : Subst ζ ℓ (ι.arity i) m,
      (∀ j, E[Δ] ⊩ xs j : (E.get η).block.inputType ls (qs.comp σ) i xs j) →
      Positive E Δ ((E.get η).block.inputLevels i){ls} ((bs i).subst (Fin.append σ xs)))
    (hn : ∀ p, E[Γ] ⊢ qs p ⇓ ps p : (E.get η).block.paramType ls qs p)
    (hm : ∀ i, E[Γ ++ (E.get η).block.inputTele ls qs i] ⊢ bs i ⇓ as i :
      .sort ((E.get η).block.inputLevels i){ls})
    (h : Accessible E P Γ η s ls ps as a) :
    Accessible E Q Γ η s ls ps as a := by
  induction h using Accessible.rec
    (motive_2 := fun Γ A a _ => ∀ {B u}, E[Γ] ⊢ ok → E[Γ] ⊢ a : A →
      E[Γ] ⊢ A ≡ B typ → rank u ≤ k → Positive E Γ u B → FieldAccessible E Q Γ A a) with
  | neutral hh ht ha => exact .neutral hh ht ha
  | @ctor n Γ ι b s c ps as a fs rs fs' rs' hh hq hj hf hr ho hc ih =>
    let I := (E.get b.head).block
    let d : IndArgs ζ ℓ n ι := ⟨b.head, b.levels, qs, bs⟩
    have hI := (hE.entryWF b.head).block
    have ep p := (hn p).defeq hE hΓ (hq p)
    have ei := Normalises.inputs_defeq hE hI hΓ ep hm hj
    have hfields {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) :=
      hP.ordinary (s := s) (c := c) (fs := fs.comp σ) (qs := b.params.comp σ)
        (ps := qs.comp σ) hI hb hσ.target hz hu hQ
        (fun p => by simpa using (hp p).map hσ)
        (fun p => by simpa using (ep p).substitution hσ.typed)
        (fun f => by simpa using ho hσ f)
    apply Accessible.ctor hh hq hj hf hr (fun hσ f => by simpa using (hfields hσ f).2)
    intro m Δ σ hσ r
    have .intro _ _ _ _ _ hrec _ := hb
    have hw := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs.comp σ)
      (ps := qs.comp σ) I hσ.target (fun p => by simpa using (hp p).map hσ)
      (fun f => (hfields hσ f).1)
    have ht := (hrec b.levels r).positive (a := d.subst σ) hb hw rfl rfl (by simp [d, IndArgs.subst])
      (fun p => by simpa [d, IndArgs.subst] using (hp p).map hσ)
      (fun i _ _ τ hτ xs hx => by
        simpa [d, IndArgs.subst] using hi i (hσ.comp hτ) xs
          (by simpa [d, IndArgs.subst, Subst.comp_assoc] using hx))
    have hu' := ((hI.ctors s c).recursiveBound hz r).trans hu
    simp at hu'
    have he := (hI.ctors s c).recursiveFieldExpr_congr (a₁ := d) (a₂ := b)
      (fds₁ := fs) (fds₂ := fs) hE (.id hΓ) r rfl rfl ep ei
      (fun f => by simpa [d] using (hfields (.id hΓ) f).1.typed)
    have he' := he.symm.substitution hσ.typed
    rw [Ctor.recursiveFieldExpr_subst (a := d)] at he'
    exact ih hσ r hσ.target ((hr r).typed.substitution hσ.typed) (.ofDefEq he') hu' ht
  | atom he hn hx hp hΓ ha ht hu hb =>
    have ⟨y, hy⟩ := hb.normal hE hΓ
    have e := he.symm.trans ht
    have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
    have eu := e.level_eq hE hΓ hn.typed hy.typed
    exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu
      (hb.atomic hy (eu ▸ ex ▸ hx)) (.atom he hn hx hp)
  | @pi n Γ A D C d c v f he hn hv hh hf ih B u hΓ ha ht hu hb =>
    have ⟨y, hy⟩ := hb.normal hE hΓ
    have e := he.symm.trans ht
    have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
    subst y
    cases hb with
    | computed hb =>
      exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu hb (.pi he hn hv hh hf)
    | ind => obtain ⟨_, _, _, _, h⟩ := hy.ind_inv; cases h
    | @pi _ _ u₁ u₂ D' C' hd hc =>
      have hz := (e.level_eq hE hΓ hn.typed hy.typed) ▸ hv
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
    have ⟨y, hy⟩ := hb.normal hE hΓ
    have e := he.symm.trans ht
    have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
    subst y
    cases hb with
    | computed hb =>
      exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu hb (.ind he hn hv h)
    | pi => obtain ⟨_, _, _, _, _, _, h⟩ := forallE_inv hy; cases h
    | ind hb hp hi _ =>
      cases hy.canonical_type .ind with
      | ind hq hj _ => exact .ind he hn hv (ih hΓ hv hu hb hp hi hq hj)

end Metalean.Normalisation
