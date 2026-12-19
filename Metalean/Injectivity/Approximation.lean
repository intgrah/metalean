/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Telescope

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k p : Nat}

structure Approximates (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n)
    (Γ : Ctx ζ ℓ 0 m) (a b : Expr ζ ℓ m) : Prop where
  le : ∀ {k} (ψ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) {τ : Subst ζ ℓ m n},
    let xs := fun i => eval E Δ (ψ i) σ ρ
    Related E Δ Γ (ψ.comp σ) τ xs →
    r k (a.subst ψ) σ ρ ≤ eval E Δ b τ xs ∧ r k (b.subst ψ) σ ρ ≤ eval E Δ a τ xs

variable {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {r r₁ r₂ : Evaluation ζ ℓ n}
  {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {a b A A₁ A₂ : Expr ζ ℓ m}

theorem Judgment.approximates (h : Judgment E Δ Γ a b A) (hr : r ≤ fun _ => eval E Δ) :
    Approximates E Δ r Γ a b := by
  constructor
  intro k ψ σ ρ τ xs w
  exact ⟨(hr _ _ σ ρ).trans_eq ((eval_subst E Δ a ψ σ ρ).trans (h.agrees w)),
    (hr _ _ σ ρ).trans_eq ((eval_subst E Δ b ψ σ ρ).trans (h.symm.agrees w))⟩

namespace Approximates

theorem mono (h : Approximates E Δ r₂ Γ a b) (hr : r₁ ≤ r₂) : Approximates E Δ r₁ Γ a b := by
  constructor
  intro k ψ σ ρ τ xs w
  have ⟨h₁, h₂⟩ := h.le ψ σ ρ w
  exact ⟨(hr _ _ σ ρ).trans h₁, (hr _ _ σ ρ).trans h₂⟩

theorem agrees {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
    (h : Approximates E Δ (fun _ => eval E Δ) Γ a b) (w : Related E Δ Γ σ τ ρ) :
    eval E Δ a σ ρ = eval E Δ b τ ρ := by
  apply le_antisymm
  · simpa using (h.le Subst.id σ ρ (by simpa using w)).1
  · simpa using (h.le Subst.id τ ρ (by simpa using w.symm)).2

theorem substitution {ξ₁ ξ₂ : Subst ζ ℓ m p} (h : Approximates E Δ r Γ a b)
    (he : ∀ {σ τ ρ}, Related E Δ Θ σ τ ρ →
      (fun i => eval E Δ (ξ₁ i) σ ρ) = (fun i => eval E Δ (ξ₂ i) τ ρ))
    (hv : ∀ {σ τ ρ}, Related E Δ Θ σ τ ρ →
      Related E Δ Γ (ξ₁.comp σ) (ξ₂.comp τ) (fun i => eval E Δ (ξ₁ i) σ ρ)) :
    Approximates E Δ r Θ (a.subst ξ₁) (b.subst ξ₂) := by
  constructor
  intro k ψ σ ρ τ xs w
  have w₁ := hv w
  have w₂ := (hv w.symm).symm
  rw [he w.symm] at w₂
  have h₁ := (h.le (ξ₁.comp ψ) σ ρ
    (by simpa [Subst.comp_assoc, Subst.comp, eval_subst] using w₁)).1
  have h₂ := (h.le (ξ₂.comp ψ) σ ρ
    (by simpa [Subst.comp_assoc, Subst.comp, eval_subst] using w₂)).2
  simp only [Subst.comp, eval_subst] at h₁ h₂
  rw [Expr.subst_subst, Expr.subst_subst, eval_subst, eval_subst, ← he w, he w.symm]
  exact ⟨h₁, h₂⟩

theorem substitution_eq {ξ : Subst ζ ℓ m p} (h : Approximates E Δ r Γ a b)
    (hΓ : E[Γ] ⊢ ok)
    (hj : ∀ i, Judgment E Δ Θ (ξ i) (ξ i) ((Γ.get i).subst ξ)) :
    Approximates E Δ r Θ (a.subst ξ) (b.subst ξ) :=
  h.substitution (fun w => funext fun i => (hj i).agrees w) (fun w => w.comp hΓ hj)

theorem wkN {Ξ : Ctx ζ ℓ m (m + k)} (h : Approximates E Δ r Γ a b) (hΓ : E[Γ] ⊢ ok) :
    Approximates E Δ r (Γ ++ Ξ) (a.subst (Subst.wkN k)) (b.subst (Subst.wkN k)) := by
  apply h.substitution_eq hΓ
  intro i
  have ⟨_, hi⟩ := hΓ.get i
  simpa [Expr.wkN_eq_subst, -Expr.subst_vars] using! (Judgment.var hi).wkN (Ξ := Ξ)

private theorem family_le {τ : Subst ζ ℓ m n} {ψ : Subst ζ ℓ m k} {σ : Subst ζ ℓ k n}
    {ρ : Val ζ ℓ n k} {b₁ b₂ : Expr ζ ℓ (m + 1)} {u : Level ℓ}
    (hA : Judgment E Δ Γ A A (.sort u)) (hb : Approximates E Δ r (Γ.snoc A) b₁ b₂)
    (w : Related E Δ Γ (ψ.comp σ) τ (fun i => eval E Δ (ψ i) σ ρ)) :
    let T := typeName E Δ (A.subst (ψ.comp σ))
    let a := eval E Δ A (ψ.comp σ) (fun i => eval E Δ (ψ i) σ ρ)
    let f (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
      fun t => .ofFun fun x => r _ (b.subst ψ.lift) (σ.extend t) (Fin.snoc ρ x)
    let g (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
      fun t => .ofFun fun x => eval E Δ b (τ.extend t) (Fin.snoc (fun i => eval E Δ (ψ i) σ ρ) x)
    family E Δ T a (f b₁) ≤ family E Δ T a (g b₂) ∧
      family E Δ T a (f b₂) ≤ family E Δ T a (g b₁) := by
  intro T a f g
  have hbody (t : Expr ζ ℓ n) (d : V ζ ℓ n) :
      family E Δ T a (f b₁) t d ≤ family E Δ T a (g b₂) t d ∧
      family E Δ T a (f b₂) t d ≤ family E Δ T a (g b₁) t d := by
    by_cases ht : E[Δ] ⊢ t : T
    · have hn := eq_name ht
      have hv := w.projected hA hn.right (name_eq (IsType.typeEq ht.regular) hn).symm d
      let y := name E Δ T t
      let x := project E Δ y (a, d)
      have h := hb.le ψ.lift (σ.extend y) (Fin.snoc ρ x) (by
        rw [Subst.lift_comp_extend, lift_valuation]
        exact hv)
      rw [lift_valuation] at h
      simpa [family, bind, ht] using! h
    · simp [family, bind, ht]
  exact ⟨fun t d => (hbody t d).1, fun t d => (hbody t d).2⟩

theorem lambda {u : Level ℓ} {b₁ b₂ : Expr ζ ℓ (m + 1)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hA : Judgment E Δ Γ A₁ A₂ (.sort u)) (hb : Approximates E Δ r (Γ.snoc A₁) b₁ b₂) :
    Approximates E Δ r Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  constructor
  intro k ψ σ ρ τ xs w
  let T := typeName E Δ (A₁.subst (ψ.comp σ))
  let a := eval E Δ A₁ (ψ.comp σ) xs
  let f (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => r _ (b.subst ψ.lift) (σ.extend t) (Fin.snoc ρ x)
  let g (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => eval E Δ b (τ.extend t) (Fin.snoc xs x)
  have hle {A B : Expr ζ ℓ m} {b c : Expr ζ ℓ (m + 1)}
      (h₁ : Judgment E Δ Γ A₁ A (.sort u)) (h₂ : Judgment E Δ Γ A₁ B (.sort u))
      (h : family E Δ T a (f b) ≤ family E Δ T a (g c)) :
      r k ((Expr.lam A b).subst ψ) σ ρ ≤ eval E Δ (.lam B c) τ xs := by
    apply (hr _ _ σ ρ).trans
    rw [eval_lam, body, ← typeName_eq (w.type h₂.eq), ← h₂.agrees w]
    simp only [evalStep, ContinuousHom.ofFun_apply, Expr.subst, evaluate, Expr.subst_subst,
      ← typeName_eq (w.left.refl.type h₁.eq)]
    have ha := (eval_subst E Δ A ψ σ ρ).trans (h₁.agrees w.left.refl).symm
    have hm : ωScottContinuous (fun y => lam T (family E Δ T y (f b))) := by fun_prop
    exact (hm.monotone ((he _ _ σ ρ).trans_eq ha)).trans ((ωScottContinuous_lam T).monotone h)
  have ⟨hb₁, hb₂⟩ := family_le hA.left hb w
  exact ⟨hle hA.left hA hb₁, hle hA hA.left hb₂⟩

theorem forallE {u v : Level ℓ} {b₁ b₂ : Expr ζ ℓ (m + 1)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hA : Judgment E Δ Γ A₁ A₂ (.sort u))
    (hB : E[Γ.snoc A₁] ⊢ b₁ ≡ b₂ : .sort v)
    (hb : Approximates E Δ r (Γ.snoc A₁) b₁ b₂) :
    Approximates E Δ r Γ (.forallE A₁ b₁) (.forallE A₂ b₂) := by
  constructor
  intro k ψ σ ρ τ xs w
  let T := typeName E Δ (A₁.subst (ψ.comp σ))
  let U := typeName E (Δ.snoc T) (b₁.subst (ψ.comp σ).lift)
  let a := eval E Δ A₁ (ψ.comp σ) xs
  let f (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => r _ (b.subst ψ.lift) (σ.extend t) (Fin.snoc ρ x)
  let g (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => eval E Δ b (τ.extend t) (Fin.snoc xs x)
  have hn {ξ : Subst ζ ℓ m n} {b : Expr ζ ℓ (m + 1)}
      (w' : Related E Δ Γ (ψ.comp σ) ξ xs) (hb : E[Γ.snoc A₁] ⊢ b₁ ≡ b : .sort v) :
      typeName E (Δ.snoc (typeName E Δ (A₁.subst (ψ.comp σ)))) (b.subst ξ.lift) = U := by
    have ht : E[Γ] ⊢ A₁ typ := ⟨_, hA.eq.left⟩
    have hd := hb.substitution_congr (.snoc w'.left.source ht) (w'.eq.lift ht)
    exact (typeName_eq ((eq_typeName (w'.type hA.eq).left).snocConvTy (.ofDefEq hd))).symm
  have hle {A B : Expr ζ ℓ m} {b c : Expr ζ ℓ (m + 1)}
      (h₁ : Judgment E Δ Γ A₁ A (.sort u)) (h₂ : Judgment E Δ Γ A₁ B (.sort u))
      (hb₁ : E[Γ.snoc A₁] ⊢ b₁ ≡ b : .sort v) (hb₂ : E[Γ.snoc A₁] ⊢ b₁ ≡ c : .sort v)
      (h : family E Δ T a (f b) ≤ family E Δ T a (g c)) :
      r k ((Expr.forallE A b).subst ψ) σ ρ ≤ eval E Δ (.forallE B c) τ xs := by
    apply (hr _ _ σ ρ).trans
    rw [eval_pi, body, ← typeName_eq (w.type h₂.eq), ← h₂.agrees w]
    simp only [evalStep, ContinuousHom.ofFun_apply, Expr.subst, evaluate, Expr.subst_subst,
      Subst.lift_comp, ← typeName_eq (w.left.refl.type h₁.eq), hn w.left.refl hb₁, hn w hb₂]
    have ha := (eval_subst E Δ A ψ σ ρ).trans (h₁.agrees w.left.refl).symm
    have hm : ωScottContinuous (fun y => pi T U y (family E Δ T y (f b))) := by fun_prop
    have hp : ωScottContinuous (pi T U a) := by fun_prop
    exact (hm.monotone ((he _ _ σ ρ).trans_eq ha)).trans (hp.monotone h)
  have ⟨hb₁, hb₂⟩ := family_le hA.left hb w
  exact ⟨hle hA.left hA hB.left hB hb₁, hle hA hA.left hB hB.left hb₂⟩

end Approximates

end Metalean
