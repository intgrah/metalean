/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Block
public import Metalean.Injectivity.Approximation

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

structure IndArgsJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (a₁ a₂ : IndArgs ζ ℓ m ι) : Prop where
  head : a₁.head = a₂.head
  levels : a₁.levels = a₂.levels
  params : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
    ((E.get a₁.head).block.paramType a₁.levels a₁.params p)
  inputs : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
    (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels})

theorem IndArgsJudgment.left (h : IndArgsJudgment E Δ Γ a₁ a₂) : IndArgsJudgment E Δ Γ a₁ a₁ :=
  ⟨rfl, rfl, fun p => (h.params p).left, fun i => (h.inputs i).left⟩

theorem IndArgsJudgment.eq (h : IndArgsJudgment E Δ Γ a₁ a₂) : IndArgsEq E Γ a₁ a₂ :=
  ⟨h.head, h.levels, fun p => (h.params p).eq, fun i => (h.inputs i).eq⟩

theorem Approximates.ind_step {r : Evaluation ζ ℓ n}
    (hr : r ≤ fun _ => eval E Δ) (hE : EnvWF E)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i)
    (hg : ∀ c j, Approximates E Δ r Γ (fieldFamily E a₁ s c j) (fieldFamily E a₂ s c j)) :
    Approximates E Δ (evalStep E Δ r) Γ (a₁.ind s is₁) (a₂.ind s is₂) := by
  have hcode {ξ₁ ξ₂ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} (w : Related E Δ Γ ξ₁ ξ₂ ρ)
      (xp : Val ζ ℓ n ι.nparams) (xf : (c : Fin (ι.nctors s)) → Val ζ ℓ n (ι.ctors s c).nposFields) :
      inductiveCode E Δ (a₁.subst ξ₁) s (is₁.comp ξ₁) r xp xf =
        inductiveCode E Δ (a₂.subst ξ₂) s (is₂.comp ξ₂) r xp xf := by
    have hb := indArgsName_subst_eq (a₁ := a₁) (a₂ := a₂) hE w.left.source w.left.target w.eq
      ⟨hη, hl, fun p => (hp p).eq, ha⟩
    have hη' : (a₁.subst ξ₁).head = (a₂.subst ξ₂).head := hη
    have hl' : (a₁.subst ξ₁).levels = (a₂.subst ξ₂).levels := hl
    have hj : indexNames E Δ (a₁.subst ξ₁) s (is₁.comp ξ₁) =
        indexNames E Δ (a₂.subst ξ₂) s (is₂.comp ξ₂) := by
      apply indexNames_eq hE hη' hl'
      · intro p
        simpa using! w.sub (hp p).eq
      · intro i
        simpa using! w.sub (hi i)
    simp only [inductiveCode]
    congr 2
    funext c i ts
    ext ys : 1
    simp only [ContinuousHom.ofFun_apply]
    rw [hb, hη', hl']
  have hmono (b : IndArgs ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
      {ps₁ ps₂ : Val ζ ℓ n ι.nparams} {fs₁ fs₂ : (c : Fin (ι.nctors s)) → Val ζ ℓ n (ι.ctors s c).nposFields}
      (h₁ : ps₁ ≤ ps₂) (h₂ : fs₁ ≤ fs₂) :
      inductiveCode E Δ b s is r ps₁ fs₁ ≤ inductiveCode E Δ b s is (fun _ => eval E Δ) ps₂ fs₂ := by
    have hm : ωScottContinuous
        (fun x : Evaluation ζ ℓ n × Val ζ ℓ n ι.nparams ×
          ((c : Fin (ι.nctors s)) → Val ζ ℓ n (ι.ctors s c).nposFields) =>
          inductiveCode E Δ b s is x.1 x.2.1 x.2.2) := by fun_prop
    exact hm.monotone (⟨hr, h₁, h₂⟩ : (r, ps₁, fs₁) ≤ (fun _ => eval E Δ, ps₂, fs₂))
  constructor
  intro k ψ σ ρ τ xs w
  have hstep (a : IndArgs ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) :
      evalStep E Δ r k ((a.ind s is).subst ψ) σ ρ =
        inductiveCode E Δ (a.subst (ψ.comp σ)) s (is.comp (ψ.comp σ)) r
          (fun p => r k ((a.params p).subst ψ) σ ρ)
          (fun c j => r k ((fieldFamily E a s c j).subst ψ) σ ρ) := by
    simp only [fieldFamily_subst, ← IndArgs.subst_subst, ← Subst.comp_assoc]
    rfl
  have hev (a : IndArgs ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) :
      eval E Δ (a.ind s is) τ xs =
        inductiveCode E Δ (a.subst τ) s (is.comp τ) (fun _ => eval E Δ)
          (fun p => eval E Δ (a.params p) τ xs)
          (fun c j => eval E Δ (fieldFamily E a s c j) τ xs) :=
    eval_eq E Δ (a.ind s is) τ xs
  rw [hstep, hstep, hev, hev, hcode w, ← hcode w.symm]
  exact ⟨hmono _ _ (fun p => ((hp p).approximates hr |>.le ψ σ ρ w).1)
      (fun c j => ((hg c j).le ψ σ ρ w).1),
    hmono _ _ (fun p => ((hp p).approximates hr |>.le ψ σ ρ w).2)
      (fun c j => ((hg c j).le ψ σ ρ w).2)⟩

theorem Judgment.ind_of_fields (hE : EnvWF E)
    (hargs : IndArgsJudgment E Δ Γ a₁ a₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i))
    (hg : ∀ {σ τ ρ}, Related E Δ Γ σ τ ρ → ∀ c j,
      eval E Δ (fieldFamily E a₁ s c j) σ ρ = eval E Δ (fieldFamily E a₂ s c j) τ ρ) :
    Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (E.get a₁.head).block.level{a₁.levels}) := by
  have ⟨hη, hl, hp, ha⟩ := hargs.eq
  apply Judgment.ofSort (.indDF hη hl hp ha (fun i => (hi i).eq))
  · intro σ τ ρ w
    let b₁ := a₁.subst σ
    let b₂ := a₂.subst τ
    let js₁ := is₁.comp σ
    let js₂ := is₂.comp τ
    have hη' : b₁.head = b₂.head := hη
    have hl' : b₁.levels = b₂.levels := hl
    have hb := indArgsName_subst_eq hE w.left.source w.left.target w.eq hargs.eq
    have hj : indexNames E Δ b₁ s js₁ = indexNames E Δ b₂ s js₂ := by
      apply indexNames_eq hE hη' hl'
      · intro p
        simpa using! w.sub (hp p)
      · intro i
        simpa using! w.sub (hi i).eq
    have hv : (fun p => eval E Δ (a₁.params p) σ ρ) = fun p => eval E Δ (a₂.params p) τ ρ :=
      funext fun p => (hargs.params p).agrees w
    simp only [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate, inductiveCode]
    congr 2
    · funext c i ts
      ext ys : 1
      simp only [OmegaCompletePartialOrder.ContinuousHom.ofFun_apply]
      rw [hb, hv, hη', hl']
    · funext c j ts
      ext ys : 1
      exact congrArg (fun d => apps d ts ys) (hg w c j)
  · intro σ ρ _ hz
    rw [IndArgs.ind, eval_eq, evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict]
    simp [indArgsName, hz]

end Metalean
