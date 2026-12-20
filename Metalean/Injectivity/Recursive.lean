/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Approximation

import Metalean.Typing.Inductive.Choice

@[expose] public noncomputable section

namespace Metalean

open Inductive OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

structure EliminatorEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 m) (F₁ F₂ : Eliminator ζ ℓ m ι) : Prop where
  head : F₁.args.head = F₂.args.head
  levels : F₁.args.levels = F₂.args.levels
  params : ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
    (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p
  liftings : ∀ i, LiftingEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
    ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)
  level : F₁.level = F₂.level
  motives : ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E
  minors : ∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c
  choices : ∀ s c j, ChoiceEq E
    (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
    (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
    (F₁.args.recField E s c j) (F₂.args.recField E s c j)
    (F₁.choices s c j) (F₂.choices s c j)

theorem EliminatorEq.recr (h : EliminatorEq E Γ F₁ F₂)
    (hr : (E.get F₁.args.head).block.RecAllowed E F₁.level) :
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : F₁.args.ind s is₁ →
    E[Γ] ⊢ F₁.apply s is₁ maj₁ ≡ F₂.apply s is₂ maj₂ :
      motiveResult (F₁.motive s) is₁ maj₁ :=
  .recr ⟨h.head, h.levels, h.params, fun i => (h.liftings i).type⟩ (funext fun i => (h.liftings i).level)
    (fun i => (h.liftings i).predicate) (fun i => (h.liftings i).value)
    h.level hr h.motives h.minors h.choices

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hF : EliminatorEq E Γ F₁ F₂)

include hE hΓ hF

theorem canonical_eq :
    canonical E Γ F₁ = canonical E Γ F₂ := by
  have ⟨hη, hl, hp, hh, hu, hm, hc, hq⟩ := hF
  have hB := (hE.entryWF F₁.args.head).block
  have hargs : IndArgsEq E Γ F₁.args F₂.args := ⟨hη, hl, hp, fun i => (hh i).type⟩
  have hv : F₁.predLevels = F₂.predLevels := funext fun i => (hh i).level
  have eargs := indArgsName_eq hE hΓ hargs
  have hσ i := hB.inputTele_congr i (.id hΓ) (paramSubstEq hp)
  have hΘ i := (hσ i).1.snoc_congr_id (hσ i).2 (hargs.inputs i)
  have eP (i : Fin ι.nnestables) : (canonical E Γ F₁).predicates i = (canonical E Γ F₂).predicates i := by
    have ⟨e₁, e₂⟩ := hΘ i
    have hp' := name_eq_of_id e₁ e₂ (.ofDefEq .sortDF) (hh i).predicate
    simpa [canonical, inputLifting, ← hη, ← hl, ← hv] using hp'
  have eh (i : Fin ι.nnestables) : (canonical E Γ F₁).sections i = (canonical E Γ F₂).sections i := by
    have ⟨e₁, e₂⟩ := hΘ i
    have hh' := name_eq_of_id e₁ e₂ (.ofDefEq (hh i).predicate) (hh i).value
    simpa [canonical, inputLifting, ← hη, ← hl] using hh'
  have em (s : Fin ι.nsorts) : (canonical E Γ F₁).motive s = (canonical E Γ F₂).motive s :=
    name_eq (Inductive.motiveType_congr hB hu hargs) (hm s)
  have ec (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
      (canonical E Γ F₁).minor s c = (canonical E Γ F₂).minor s c :=
    name_eq (Eliminator.caseFnType_congr hE hΓ s c hη hl hp
      (fun i => (hh i).toPredicateEq) hu hm (hq s c)) (hc s c)
  have eqs := Eliminator.choices_induction hE
    (fun {_} Γ₁ Γ₂ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ =>
      choiceName E Γ₁ F₁ fd₁ q₁ = choiceName E Γ₂ F₂ fd₂ q₂)
    rfl rfl rfl (fun ih => by simp [choiceName, ih])
    (fun e₁ e₂ he _ htm hm htc hc hq => by
      simp only [choiceName]
      exact congr(FieldElim.nested
        (BlockElim.mk _ $(funext fun s => name_eq_of_id e₁ e₂ (htm s) (hm s))
          $(funext₂ fun s c => name_eq_of_id e₁ e₂ (htc s c) (hc s c)) $(funext₃ hq))
        $(funext he))) hΓ hη hl hp (fun i => (hh i).toPredicateEq) hu hm hq
  exact congr(Eliminator.mk $eargs $hv $(funext eP) $(funext eh) $hu $(funext em)
    $(funext₂ ec) $(funext₃ eqs))

theorem canonical_subst_eq {σ τ : Subst ζ ℓ m n}
    (hΔ : E[Δ] ⊢ ok) (w : E[Δ] ⊢ σ ≡ τ ⊣ Γ) :
    canonical E Δ (F₁.subst σ) = canonical E Δ (F₂.subst τ) := by
  have ⟨hη, hl, hp, hh, hu, hm, hc, hq⟩ := hF
  have hB := (hE.entryWF F₁.args.head).block
  have hΘ i := hB.inputTele i (fun p => (hp p).left)
  have hΓ' i := (hΘ i).appendCtxWF hΓ
  have w' i := w.liftN (hΘ i)
  refine canonical_eq hE hΔ ⟨hη, hl, fun p => ?_, fun i => ?_, hu,
    fun s => ?_, fun s c => ?_, fun s c j => ?_⟩
  · have h := (hp p).substitution_congr hΓ w
    rw [Inductive.paramType_subst] at h
    exact h
  · have h := LiftingEq.substitution_congr (hΓ' i) (hh i) (w' i)
    rw [Inductive.inputTele_subst] at h
    exact h
  · have h := (hm s).substitution_congr hΓ w
    rw [Eliminator.motiveType_subst] at h
    exact h
  · have h := (hc s c).substitution_congr hΓ w
    rw [Eliminator.caseFnType_subst] at h
    exact h
  · have hC := hB.ctors s c
    have hΞ := hC.ordinaryFieldTele (fun p => (hp p).left)
    have hΩ := hC.ordinaryTele F₁.args.levels
    have hξ := (paramSubstEq fun p => (hp p).left).liftN hΩ
    rw [← Ctx.instL_append] at hξ
    have h := ChoiceEq.substitution_congr
      (F₁ := F₁.subst (Subst.wkN _)) (fd₁ := F₁.args.recField E s c j) hE (hΞ.appendCtxWF hΓ)
      (hC.recursive j) hξ rfl (hq s c j) (w.liftN hΞ)
    rw [Ctor.ordinaryFieldTeleAux_subst, IndArgs.recField_subst E F₁.args s c j σ,
      IndArgs.recField_subst E F₂.args s c j τ] at h
    simp only [Eliminator.wkN_subst] at h
    exact h

theorem Approximates.recr_step
    (hr : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i)
    (hx : E[Γ] ⊢ maj₁ ≡ maj₂ : F₁.args.ind s is₁)
    (hd : Approximates E Δ r Γ (motiveResult (F₁.motive s) is₁ maj₁)
      (motiveResult (F₂.motive s) is₂ maj₂))
    (hcase : ∀ c, Approximates E Δ r Γ (caseBody E F₁ s c) (caseBody E F₂ s c))
    (hmajor : Approximates E Δ r Γ maj₁ maj₂) :
    Approximates E Δ (evalStep E Δ r) Γ (F₁.apply s is₁ maj₁) (F₂.apply s is₂ maj₂) := by
  have hrec := hF.recr hr hi hx
  have hres := motiveResult_congr (F := F₁) (hF.motives s) hi hx
  have hind := Defeq.indDF (a₁ := F₁.args) (a₂ := F₂.args) hF.head hF.levels hF.params
    (fun i => (hF.liftings i).type) hi
  have hrecursor {ξ₁ ξ₂ : Subst ζ ℓ m n} {ν : Val ζ ℓ n m} (w : Related E Δ Γ ξ₁ ξ₂ ν)
      (cs : Fin (ι.nctors s) → V ζ ℓ n) (d x : V ζ ℓ n) :
      recursor E Δ s cs (F₁.subst ξ₁) (is₁.comp ξ₁) (maj₁.subst ξ₁) d x =
        recursor E Δ s cs (F₂.subst ξ₂) (is₂.comp ξ₂) (maj₂.subst ξ₂) d x := by
    have hcanon := canonical_subst_eq hE hΓ hF w.left.target w.eq
    have hnm := name_eq (w.type hres) (w.sub hrec)
    have hnx := name_eq (w.type hind) (w.sub hx)
    have hni : indexNames E Δ (F₁.subst ξ₁).args s (is₁.comp ξ₁) =
        indexNames E Δ (F₂.subst ξ₂).args s (is₂.comp ξ₂) := by
      apply indexNames_eq (a₁ := (F₁.subst ξ₁).args) (a₂ := (F₂.subst ξ₂).args) hE hF.head hF.levels
      · intro p
        simpa using! w.sub (hF.params p)
      · intro i
        simpa using! w.sub (hi i)
    simp only [Eliminator.apply_subst, Inductive.motiveResult_subst] at hnm
    simp only [IndArgs.ind_subst] at hnx
    exact congr(project E Δ $hnm (d, eliminate E Δ s cs $hcanon $hni $hnx x))
  have hmono (G : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n) (a : Expr ζ ℓ n)
      {cs₁ cs₂ : Fin (ι.nctors s) → V ζ ℓ n} {d₁ d₂ x₁ x₂ : V ζ ℓ n}
      (hc : cs₁ ≤ cs₂) (hd : d₁ ≤ d₂) (hx : x₁ ≤ x₂) :
      recursor E Δ s cs₁ G is a d₁ x₁ ≤ recursor E Δ s cs₂ G is a d₂ x₂ := by
    have h₁ : ωScottContinuous fun cs => recursor E Δ s cs G is a := by fun_prop
    have h₂ : ωScottContinuous (recursor E Δ s cs₂ G is a) := by fun_prop
    have h₃ : ωScottContinuous (recursor E Δ s cs₂ G is a d₂) := by fun_prop
    exact (h₁.monotone hc d₁ x₁).trans ((h₂.monotone hd x₁).trans (h₃.monotone hx))
  constructor
  intro k ψ σ ρ τ xs w
  have hstep (G : Eliminator ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) (a : Expr ζ ℓ m) :
      evalStep E Δ r k ((G.apply s is a).subst ψ) σ ρ =
        recursor E Δ s (fun c => r k ((caseBody E G s c).subst ψ) σ ρ)
          (G.subst (ψ.comp σ)) (is.comp (ψ.comp σ)) (a.subst (ψ.comp σ))
          (r k ((motiveResult (G.motive s) is a).subst ψ) σ ρ) (r k (a.subst ψ) σ ρ) := by
    simp only [caseBody_subst, ← Eliminator.subst_subst, ← Subst.comp_assoc,
      ← Expr.subst_subst, motiveResult_subst]
    rfl
  have hev (G : Eliminator ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) (a : Expr ζ ℓ m) :
      eval E Δ (G.apply s is a) τ xs =
        recursor E Δ s (fun c => eval E Δ (caseBody E G s c) τ xs)
          (G.subst τ) (is.comp τ) (a.subst τ)
          (eval E Δ (motiveResult (G.motive s) is a) τ xs) (eval E Δ a τ xs) :=
    eval_eq E Δ (G.apply s is a) τ xs
  rw [hstep, hstep, hev, hev]
  rw [hrecursor w, ← hrecursor w.symm]
  have hd' := hd.le ψ σ ρ w
  have hx' := hmajor.le ψ σ ρ w
  exact ⟨hmono _ _ _ (fun c => ((hcase c).le ψ σ ρ w).1) hd'.1 hx'.1,
    hmono _ _ _ (fun c => ((hcase c).le ψ σ ρ w).2) hd'.2 hx'.2⟩

end Metalean
