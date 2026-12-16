/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Valuation

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {ℓ n m : Nat}

structure Judgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (a b A : Expr ζ ℓ m) : Prop where
  eq : E[Γ] ⊢ a ≡ b : A
  agrees : ∀ {σ τ ρ}, Related E Δ Γ σ τ ρ → eval E Δ a σ ρ = eval E Δ b τ ρ
  fixed : ∀ {σ ρ}, Admissible E Δ Γ σ ρ →
    project E Δ (name E Δ (A.subst σ) (a.subst σ)) (eval E Δ A σ ρ, eval E Δ a σ ρ) =
      eval E Δ a σ ρ

variable {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {a b c A B : Expr ζ ℓ m}
  {u : Level ℓ}

theorem Related.extend (v : Related E Δ Γ σ τ ρ) {t t' : Expr ζ ℓ n} {x : V ζ ℓ n}
    (hA : Judgment E Δ Γ A A (.sort u)) (ht : E[Δ] ⊢ t ≡ t' : A.subst σ)
    (hx : project E Δ (Metalean.name E Δ (A.subst σ) t) (eval E Δ A σ ρ, x) = x) :
    Related E Δ (Γ.snoc A) (σ.extend t) (τ.extend t') (Fin.snoc ρ x) := by
  have e := v.type hA.eq
  refine ⟨v.left.extend ⟨u, hA.eq⟩ ht.left hx, v.right.extend ⟨u, hA.eq⟩ (e.conv ht.right) ?_,
    .extend ht v.eq⟩
  rwa [← name_eq e ht, ← hA.agrees v]

inductive Context (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) :
    {k : Nat} → Ctx ζ ℓ 0 k → Prop where
  | nil : Context E Δ .nil
  | snoc {k} {Θ : Ctx ζ ℓ 0 k} {T : Expr ζ ℓ k} {l} :
    Context E Δ Θ →
    Judgment E Δ Θ T T (.sort l) →
    Context E Δ (Θ.snoc T)

theorem Context.wf (h : Context E Δ Γ) : E[Γ] ⊢ ok := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih ⟨_, ht.eq⟩

theorem eval_wk_comp (t : Expr ζ ℓ m) (ξ : Subst ζ ℓ (m + 1) n)
    (x : Val ζ ℓ n (m + 1)) :
    eval E Δ t.wk ξ x = eval E Δ t (Subst.wk.comp ξ) (Fin.init x) := by
  simpa using eval_wk E Δ t (Subst.wk.comp ξ) (Fin.init x) (ξ (Fin.last m)) (x (Fin.last m))

theorem Context.related (h : Context E Δ Γ) (v : Admissible E Δ Γ σ ρ)
    (e : E[Δ] ⊢ σ ≡ τ ⊣ Γ) : Related E Δ Γ σ τ ρ := by
  induction h with
  | nil =>
    have : σ = τ := funext fun i => i.elim0
    subst τ
    exact v.refl
  | @snoc k Θ T l h ht ih =>
    have u : Admissible E Δ Θ (Subst.wk.comp σ) (Fin.init ρ) := by
      refine ⟨h.wf, v.target, v.typed.wk_comp, fun i => ?_⟩
      simpa [Expr.wk_subst, eval_wk_comp, Fin.init] using v.fixed i.castSucc
    have et : E[Δ] ⊢ σ (Fin.last k) ≡ τ (Fin.last k) : T.subst (Subst.wk.comp σ) := by
      simpa [Expr.wk_subst] using e (Fin.last k)
    have q := (ih u e.wk_comp).extend ht et (x := ρ (Fin.last k))
      (by simpa [Expr.wk_subst, eval_wk_comp] using v.fixed (Fin.last k))
    simpa using q

theorem Admissible.comp {k : Nat} {Θ : Ctx ζ ℓ 0 k} {ψ : Subst ζ ℓ k m}
    (v : Admissible E Δ Γ σ ρ) (h : E[Θ] ⊢ ok)
    (j : ∀ i, Judgment E Δ Γ (ψ i) (ψ i) ((Θ.get i).subst ψ)) :
    Admissible E Δ Θ (ψ.comp σ) (fun i => eval E Δ (ψ i) σ ρ) := by
  refine ⟨h, v.target, ?_, fun i => ?_⟩
  · intro i
    simpa using v.refl.sub (j i).eq
  · simpa [eval_subst] using (j i).fixed v

namespace Judgment

theorem ofRight (h : E[Γ] ⊢ a ≡ b : A) (k : Judgment E Δ Γ b b A)
    (e : ∀ {σ ρ}, Admissible E Δ Γ σ ρ → eval E Δ a σ ρ = eval E Δ b σ ρ) :
    Judgment E Δ Γ a b A := by
  refine ⟨h, fun v => (e v.left).trans (k.agrees v), fun v => ?_⟩
  rw [e v, v.refl.name h]
  exact k.fixed v

theorem symm (h : Judgment E Δ Γ a b A) : Judgment E Δ Γ b a A := by
  refine ⟨h.eq.symm, fun v => (h.agrees v.symm).symm, fun v => ?_⟩
  rw [← h.agrees v.refl, ← v.refl.name h.eq]
  exact h.fixed v

theorem trans (h : Judgment E Δ Γ a b A) (k : Judgment E Δ Γ b c A) : Judgment E Δ Γ a c A :=
  ⟨h.eq.trans k.eq, fun v => (h.agrees v.left.refl).trans (k.agrees v), h.fixed⟩

theorem left (h : Judgment E Δ Γ a b A) : Judgment E Δ Γ a a A := h.trans h.symm

theorem right (h : Judgment E Δ Γ a b A) : Judgment E Δ Γ b b A := h.symm.left

theorem conv (e : Judgment E Δ Γ A B (.sort u)) (h : Judgment E Δ Γ a b A) :
    Judgment E Δ Γ a b B := by
  refine ⟨.defeqDF e.eq h.eq, h.agrees, fun v => ?_⟩
  rw [← e.agrees v.refl, ← name_eq (v.refl.type e.eq) (v.refl.sub h.eq.left)]
  exact h.fixed v

theorem erased (h : Judgment E Δ Γ a a A) (w : Admissible E Δ Γ σ ρ)
    (e : decodeProp E (eval E Δ A σ ρ) = eval E Δ A σ ρ) :
    eval E Δ a σ ρ = ⊥ := by
  have k := project_decodeProp E Δ (name E Δ (A.subst σ) (a.subst σ))
    (eval E Δ A σ ρ) (eval E Δ a σ ρ)
  rwa [e, h.fixed w] at k

theorem empty (h : Judgment E Δ Γ a a A) (p : Judgment E Δ Γ A A .prop)
    (v : Admissible E Δ Γ σ ρ) : eval E Δ a σ ρ = ⊥ := by
  have e := p.fixed v
  rw [eval_eq E Δ .prop, evaluate, project_unfold] at e
  exact h.erased v (by simpa [next, reflect] using e)

theorem proofIrrel (p : Judgment E Δ Γ A A .prop)
    (h : Judgment E Δ Γ a a A) (k : Judgment E Δ Γ b b A) : Judgment E Δ Γ a b A :=
  ofRight (.proofIrrel p.eq h.eq k.eq) k fun v => (h.empty p v).trans (k.empty p v).symm

theorem ofSort (h : E[Γ] ⊢ a ≡ b : .sort u)
    (e : ∀ {σ τ ρ}, Related E Δ Γ σ τ ρ → eval E Δ a σ ρ = eval E Δ b τ ρ)
    (p : ∀ {σ ρ}, Admissible E Δ Γ σ ρ → u = .zero →
      decodeProp E (eval E Δ a σ ρ) = eval E Δ a σ ρ) :
    Judgment E Δ Γ a b (.sort u) := by
  refine ⟨h, e, fun v => ?_⟩
  rw [eval_eq E Δ (.sort u), evaluate, project_unfold, next, unpack_pack, reflect]
  by_cases hu : u = .zero
  · simpa [hu, reflect] using p v hu
  · simp [hu]

theorem var {i : Var m} (h : E[Γ] ⊢ Γ.get i : .sort u) :
    Judgment E Δ Γ (.var i) (.var i) (Γ.get i) := by
  refine ⟨.var h, fun v => ?_, fun v => ?_⟩
  · simp [eval_eq E Δ (.var _), evaluate]
  · rw [eval_eq E Δ (.var _), evaluate]
    exact v.fixed i

theorem sort (u : Level ℓ) : Judgment E Δ Γ (.sort u) (.sort u) (.sort u.succ) := by
  apply ofSort .sortDF
  · intro σ τ ρ v
    simp [eval_eq E Δ (.sort _), evaluate]
  · intro σ ρ v h
    have e := congrArg (Level.eval (fun _ => 0)) h
    simp at e

end Judgment

end Metalean
