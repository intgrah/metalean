/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Approximation

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k p : Nat} {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {r : Evaluation ζ ℓ n} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem eval_apps_le (hr : r ≤ evalStep E Δ r) (f : Expr ζ ℓ m) (xs : Subst ζ ℓ k m) :
    r _ (f.apps xs) σ ρ ≤ apps (r _ f σ ρ) (xs.comp σ) (fun i => r _ (xs i) σ ρ) := by
  induction k with
  | zero => simp [apps]
  | succ k ih =>
    rw [Expr.apps_last, apps_last]
    apply (hr _ _ σ ρ).trans
    have hm : ωScottContinuous (fun z =>
        app z ((xs (Fin.last k)).subst σ) (r _ (xs (Fin.last k)) σ ρ)) := by fun_prop
    exact hm.monotone (ih (Fin.init xs))

theorem Approximates.apps (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {Ξ : Ctx ζ ℓ m (m + k)} {Φ : Ctx ζ ℓ (m + k) (m + k + p)}
    {a₁ a₂ : Expr ζ ℓ m} {B : Expr ζ ℓ (m + k + p)}
    {xs₁ xs₂ : Subst ζ ℓ k m} {ys₁ ys₂ : Subst ζ ℓ p m}
    (hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok)
    (ha : Judgment E Δ Γ a₁ a₂ ((Ξ ++ Φ).pi B))
    (hs : E[Γ] ⊢ Fin.append (Fin.append Subst.id xs₁) ys₁ ≡
      Fin.append (Fin.append Subst.id xs₂) ys₂ ⊣ Γ ++ (Ξ ++ Φ))
    (hx : ∀ i, Approximates E Δ r Γ (xs₁ i) (xs₂ i))
    (hy : ∀ i, Approximates E Δ r Γ (ys₁ i) (ys₂ i)) :
    Approximates E Δ r Γ ((a₁.apps xs₁).apps ys₁) ((a₂.apps xs₂).apps ys₂) := by
  constructor
  intro j ψ σ ρ τ zs w
  have happ {q : Nat} {ts : Subst ζ ℓ q n} {d₁ d₂ : V ζ ℓ n} {vs₁ vs₂ : Val ζ ℓ n q}
      (hd : d₁ ≤ d₂) (hv : vs₁ ≤ vs₂) :
      Metalean.apps d₁ ts vs₁ ≤ Metalean.apps d₂ ts vs₂ := by
    have h₁ : ωScottContinuous fun d => Metalean.apps d ts := by fun_prop
    have h₂ : ωScottContinuous (Metalean.apps d₂ ts) := by fun_prop
    exact (h₁.monotone hd vs₁).trans (h₂.monotone hv)
  have hbound {a b : Expr ζ ℓ m} {xs us : Subst ζ ℓ k m} {ys vs : Subst ζ ℓ p m}
      (hb : Judgment E Δ Γ b b ((Ξ ++ Φ).pi B))
      (hsub : E[Δ] ⊢ Fin.append (Fin.append τ (us.comp τ)) (vs.comp τ) ≡
        Fin.append (Fin.append (ψ.comp σ) (xs.comp (ψ.comp σ))) (ys.comp (ψ.comp σ))
          ⊣ Γ ++ (Ξ ++ Φ))
      (ha : r j (a.subst ψ) σ ρ ≤ eval E Δ b τ zs)
      (hx : ∀ i, r j ((xs i).subst ψ) σ ρ ≤ eval E Δ (us i) τ zs)
      (hy : ∀ i, r j ((ys i).subst ψ) σ ρ ≤ eval E Δ (vs i) τ zs) :
      r j (((a.apps xs).apps ys).subst ψ) σ ρ ≤ eval E Δ ((b.apps us).apps vs) τ zs := by
    let ts := xs.comp (ψ.comp σ)
    let ss := ys.comp (ψ.comp σ)
    have hs₁ := (Spine.nil (σ := τ) (z := eval E Δ b τ zs) (ψ.comp σ)).append
      Ξ (us.comp τ) ts (fun i => eval E Δ (us i) τ zs)
    rw [Tele.nil_append] at hs₁
    have hs₂ := hs₁.append Φ (vs.comp τ) ss (fun i => eval E Δ (vs i) τ zs)
    have hnames := (hs₂.agree hw hsub (hb.fixed w.right)).1
    have hl₁ := eval_apps_le (σ := σ) (ρ := ρ) hr (a.subst ψ) (xs.comp ψ)
    have hl₂ := eval_apps_le (σ := σ) (ρ := ρ) hr ((a.subst ψ).apps (xs.comp ψ)) (ys.comp ψ)
    rw [Subst.comp_assoc] at hl₁ hl₂
    rw [Expr.subst_apps, Expr.subst_apps, eval_apps, eval_apps, hnames]
    exact hl₂.trans (happ (hl₁.trans (happ ha hx)) hy)
  have ⟨ha₁, ha₂⟩ := (ha.approximates he).le ψ σ ρ w
  exact ⟨hbound ha.right (by simpa using (SubstEq.comp w.left.source hs w.eq).symm hw)
      ha₁ (fun i => ((hx i).le ψ σ ρ w).1) (fun i => ((hy i).le ψ σ ρ w).1),
    hbound ha.left (by simpa using SubstEq.comp w.left.source hs w.symm.eq)
      ha₂ (fun i => ((hx i).le ψ σ ρ w).2) (fun i => ((hy i).le ψ σ ρ w).2)⟩

open Inductive

theorem Approximates.motiveResult (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι} {s : Fin ι.nsorts}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels})
    (hm : Judgment E Δ Γ (F₁.motive s) (F₂.motive s) (F₁.motiveType s E))
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i))
    (hx : Judgment E Δ Γ maj₁ maj₂ (F₁.args.ind s is₁)) :
    Approximates E Δ r Γ (motiveResult (F₁.motive s) is₁ maj₁)
      (motiveResult (F₂.motive s) is₂ maj₂) := by
  let I := (E.get F₁.args.head).block
  let Ξ := I.indexTele F₁.args.levels s F₁.args.params
  let A := (F₁.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars m _ 0)
  let Φ : Ctx ζ ℓ (m + ι.nindices s) (m + ι.nindices s + 1) := .snoc .nil A
  have hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok :=
    ((hE.entryWF F₁.args.head).block.motiveTele (s := s) hp ha).appendCtxWF hΓ
  have hs : E[Γ] ⊢ Fin.append Subst.id is₁ ≡ Fin.append Subst.id is₂ ⊣ Γ ++ Ξ :=
    SubstEq.extendFamily (SubstWF.id hΓ) fun i => by simpa [Ξ, I] using (hi i).eq
  have hi₁ : Subst.comp (Expr.boundVars m (ι.nindices s) 0)
      (Fin.append (m := m) Subst.id is₁) = is₁ := by
    funext i
    simp [Expr.boundVars, Subst.comp]
  have hx₁ : E[Γ] ⊢ maj₁ ≡ maj₂ : A.subst (Fin.append Subst.id is₁) := by
    simpa [A, hi₁] using hx.eq
  have hsub := SubstEq.extend hx₁ hs
  have h := Approximates.apps (Ξ := Ξ) (Φ := Φ) hr he hw hm
    (ys₁ := Fin.snoc Fin.elim0 maj₁) (ys₂ := Fin.snoc Fin.elim0 maj₂)
    (by simpa [Φ, Fin.append_snoc, Subst.extend] using hsub)
    (fun i => (hi i).approximates he) (fun i => by
      have e : i = Fin.last 0 := Subsingleton.elim _ _
      rw [e, Fin.snoc_last, Fin.snoc_last]
      exact hx.approximates he)
  rw [Expr.apps_last, Expr.apps_last, Fin.snoc_last, Fin.snoc_last] at h
  exact h

end Metalean
