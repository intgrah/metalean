/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Block

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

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
  | ind hb hp ha hi =>
    apply Positive.ind hb (fun p => by simpa [Subst.comp] using (hp p).map hσ) ?_
      (fun i => by simpa [Subst.comp] using (hi i).map hσ)
    intro i p Θ τ hτ xs hx
    rw [Expr.subst_subst, Subst.liftN_comp_append]
    exact ha i (hσ.comp hτ) xs (by simpa [Subst.comp_assoc] using hx)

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
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ m d} {a : IndArgs ζ ℓ n ι}
    (h : ValidField E ℓ I ls Δ ps fd) (hb : ValidBlock E ℓ I)
    (w : ComputableSubst E Δ Γ σ) (he : (E.get a.head).block = I)
    (hl : a.levels = ls) (hps : ps.comp σ = a.params)
    (hp : ∀ p, E[Γ] ⊩ a.params p : I.paramType ls a.params p)
    (ha : ∀ i, ∀ {p} {Θ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ n p}, Embedding E Γ Θ τ →
      ∀ xs : Subst ζ ℓ (ι.arity i) p, (∀ j, E[Θ] ⊩ xs j : I.inputType ls (a.params.comp τ) i xs j) →
      Positive E Θ (I.inputLevels i){ls} ((a.inputs i).subst (Fin.append τ xs))) :
    Positive E Γ (fd.level E I ls) ((fd.subst σ).type a) := by
  induction h using ValidField.rec (motive_1 := fun {_} _ _ => True) generalizing n with
  | const ht => exact .computed (ht.subst w)
  | @pi ι I ls m Δ ps d t u b ht _ ih =>
    apply Positive.pi (ht.subst w)
    intro p Θ τ hτ x hx
    have hw := (w.map hτ).snoc (by simpa using hx)
    rw [RecField.type_subst, RecField.subst_subst, Subst.lift_comp_extend,
      IndArgs.subst_subst, Subst.wk_comp_extend]
    exact ih hb hw he hl (by
      rw [Subst.comp_assoc, Subst.wk_comp_extend, ← Subst.comp_assoc, hps]
      rfl)
      (fun p => by simpa [IndArgs.subst] using (hp p).map hτ)
      (fun i _ _ ξ hξ xs hxs => by
        simpa [IndArgs.subst] using ha i (hτ.comp hξ) xs
          (by simpa [IndArgs.subst, Subst.comp_assoc] using hxs))
  | @leaf ι I ls m Δ ps s is hi =>
    have hb' : ValidBlock E ℓ (E.get a.head).block := he.symm ▸ hb
    have h := Positive.ind (is := is.comp σ)
      hb'
      (by simpa [he, hl] using hp) (by simpa [he, hl] using ha)
      (fun i => by simpa [← hps, he, hl] using (hi i).subst w)
    simpa [RecField.level, RecField.subst, RecField.type, IndArgs.ind, he, hl] using h
  | @input ι I ls m Δ ps i xs hx =>
    have h := ha i (Embedding.id w.target) (xs.comp σ) fun j => by
      simpa [hps] using (hx j).subst w
    exact h
  | @nested ι I ls m Δ ps κ fields t η ds args us qs is hJ hq _ hu hi _ ih =>
    exact .ind hJ (fun p => by simpa using (hq p).subst w) (fun i _ Θ τ hτ xs hx => by
      have hw := (w.map hτ).extendFamily fun j => by
        rw [Inductive.inputTele_entry_subst, ← Subst.comp_assoc]
        exact hx j
      have hparam : (ps.comp (Subst.wkN (κ.arity i))).comp (Fin.append (σ.comp τ) xs) =
          (a.subst τ).params := by
        rw [Subst.comp_assoc, Subst.wkN_comp_append, ← Subst.comp_assoc, hps]
        rfl
      have hpos := ih i hb hw he hl hparam
        (fun p => by simpa [IndArgs.subst] using (hp p).map hτ)
        (fun j _ _ ξ hξ ys hy => by
          simpa [IndArgs.subst] using ha j (hτ.comp hξ) ys
            (by simpa [IndArgs.subst, Subst.comp_assoc] using hy))
      rw [hu i] at hpos
      rw [RecField.type_subst, RecField.subst_subst, Subst.liftN_comp_append,
        IndArgs.subst_subst, Subst.wkN_comp_append]
      exact hpos) (fun i => by simpa using (hi i).subst w)
  | intro => trivial

end Metalean.Normalisation
