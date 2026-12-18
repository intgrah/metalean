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

def Context (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m) : Prop :=
  Γ.Forall fun Θ T => ∃ u, Judgment E Δ Θ T T (.sort u)

theorem Context.wf (h : Context E Δ Γ) : E[Γ] ⊢ ok :=
  Tele.Forall.mono (fun _ ⟨u, ht⟩ => ⟨u, ht.eq⟩) h

theorem eval_wk_comp (t : Expr ζ ℓ m) (ξ : Subst ζ ℓ (m + 1) n)
    (x : Val ζ ℓ n (m + 1)) :
    eval E Δ t.wk ξ x = eval E Δ t (Subst.wk.comp ξ) (Fin.init x) := by
  simpa using eval_wk E Δ t (Subst.wk.comp ξ) (Fin.init x) (ξ (Fin.last m)) (x (Fin.last m))

theorem Admissible.wk_comp {ξ : Subst ζ ℓ (m + 1) n} {x : Val ζ ℓ n (m + 1)}
    (v : Admissible E Δ (Γ.snoc A) ξ x) :
    Admissible E Δ Γ (Subst.wk.comp ξ) (Fin.init x) := by
  have .snoc hw _ := v.source
  exact ⟨hw, v.target, v.typed.wk_comp, fun i => by
    simpa [Expr.wk_subst, eval_wk_comp, Fin.init] using v.fixed i.castSucc⟩

theorem Related.wk_comp {ξ ψ : Subst ζ ℓ (m + 1) n} {x : Val ζ ℓ n (m + 1)}
    (v : Related E Δ (Γ.snoc A) ξ ψ x) :
    Related E Δ Γ (Subst.wk.comp ξ) (Subst.wk.comp ψ) (Fin.init x) :=
  ⟨v.left.wk_comp, v.right.wk_comp, v.eq.wk_comp⟩

theorem Admissible.related_snoc {ξ ψ : Subst ζ ℓ (m + 1) n} {x : Val ζ ℓ n (m + 1)}
    (v : Admissible E Δ (Γ.snoc A) ξ x) (hA : Judgment E Δ Γ A A (.sort u))
    (e : E[Δ] ⊢ ξ ≡ ψ ⊣ Γ.snoc A)
    (w : Related E Δ Γ (Subst.wk.comp ξ) (Subst.wk.comp ψ) (Fin.init x)) :
    Related E Δ (Γ.snoc A) ξ ψ x := by
  have et : E[Δ] ⊢ ξ (Fin.last m) ≡ ψ (Fin.last m) : A.subst (Subst.wk.comp ξ) := by
    simpa [Expr.wk_subst] using e (Fin.last m)
  simpa using w.extend hA et (x := x (Fin.last m))
    (by simpa [Expr.wk_subst, eval_wk_comp] using v.fixed (Fin.last m))

theorem Context.related (h : Context E Δ Γ) (v : Admissible E Δ Γ σ ρ)
    (e : E[Δ] ⊢ σ ≡ τ ⊣ Γ) : Related E Δ Γ σ τ ρ := by
  induction h with
  | nil =>
    have : σ = τ := funext fun i => i.elim0
    subst τ
    exact v.refl
  | snoc _ ht ih =>
    have ⟨_, ht⟩ := ht
    exact v.related_snoc ht e (ih v.wk_comp e.wk_comp)

theorem Admissible.comp {k : Nat} {Θ : Ctx ζ ℓ 0 k} {ψ : Subst ζ ℓ k m}
    (v : Admissible E Δ Γ σ ρ) (h : E[Θ] ⊢ ok)
    (j : ∀ i, Judgment E Δ Γ (ψ i) (ψ i) ((Θ.get i).subst ψ)) :
    Admissible E Δ Θ (ψ.comp σ) (fun i => eval E Δ (ψ i) σ ρ) := by
  refine ⟨h, v.target, ?_, fun i => ?_⟩
  · intro i
    simpa using v.refl.sub (j i).eq
  · simpa [eval_subst] using (j i).fixed v

theorem Related.comp {k : Nat} {Θ : Ctx ζ ℓ 0 k} {ψ : Subst ζ ℓ k m}
    (v : Related E Δ Γ σ τ ρ) (h : E[Θ] ⊢ ok)
    (j : ∀ i, Judgment E Δ Γ (ψ i) (ψ i) ((Θ.get i).subst ψ)) :
    Related E Δ Θ (ψ.comp σ) (ψ.comp τ) (fun i => eval E Δ (ψ i) σ ρ) := by
  have hv := v.right.comp h j
  rw [← funext fun i => (j i).agrees v] at hv
  exact ⟨v.left.comp h j, hv, SubstEq.comp v.left.source (fun i => (j i).eq) v.eq⟩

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

theorem substitution {p : Nat} {Θ : Ctx ζ ℓ 0 p} {ψ : Subst ζ ℓ m p}
    (h : Judgment E Δ Γ a b A) (hΓ : E[Γ] ⊢ ok)
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ψ i) ((Γ.get i).subst ψ)) :
    Judgment E Δ Θ (a.subst ψ) (b.subst ψ) (A.subst ψ) := by
  refine ⟨h.eq.substitution (fun i => (j i).eq), fun v => ?_, fun v => ?_⟩
  · rw [eval_subst, eval_subst, ← funext fun i => (j i).agrees v]
    exact h.agrees (v.comp hΓ j)
  · simpa [eval_subst] using h.fixed (v.comp hΓ j)

theorem substitution_congr {p : Nat} {Θ : Ctx ζ ℓ 0 p} {ψ₁ ψ₂ : Subst ζ ℓ m p}
    (h : Judgment E Δ Γ a b A) (hΓ : Context E Δ Γ)
    (j : ∀ i, Judgment E Δ Θ (ψ₁ i) (ψ₂ i) ((Γ.get i).subst ψ₁)) :
    Judgment E Δ Θ (a.subst ψ₁) (b.subst ψ₂) (A.subst ψ₁) := by
  have hj : E[Θ] ⊢ ψ₁ ≡ ψ₂ ⊣ Γ := fun i => (j i).eq
  have hl := h.left.substitution hΓ.wf (fun i => (j i).left)
  refine ⟨h.eq.substitution_congr hΓ.wf hj, fun v => ?_, hl.fixed⟩
  rw [eval_subst, eval_subst, ← funext fun i => (j i).agrees v]
  exact h.agrees (hΓ.related (v.left.comp hΓ.wf fun i => (j i).left)
    (SubstEq.comp v.left.source hj v.eq))

theorem wkN {k : Nat} {Ξ : Ctx ζ ℓ m (m + k)}
    (h : Judgment E Δ Γ a b A) :
    Judgment E Δ (Γ ++ Ξ) (a.wkN k) (b.wkN k) (A.wkN k) := by
  induction Ξ using Tele.addInduction with
  | nil => exact h
  | snoc k Ξ t ih =>
    exact ⟨ih.eq.wk t, (fun v => by
      simpa [Expr.wkN, eval_wk_comp] using ih.agrees v.wk_comp),
      fun v => by simpa [Expr.wkN, Expr.wk_subst, eval_wk_comp] using ih.fixed v.wk_comp⟩

theorem var_wkN {k : Nat} (hΓ : E[Γ] ⊢ ok) (Ξ : Ctx ζ ℓ m (m + k)) (i : Var m) :
    Judgment E Δ (Γ ++ Ξ) (Subst.wkN k i) (Subst.wkN k i) ((Γ.get i).subst (Subst.wkN k)) := by
  have ⟨_, hi⟩ := hΓ.get i
  simpa [Expr.wkN_eq_subst, -Expr.subst_vars] using! (Judgment.var hi).wkN (Ξ := Ξ)

theorem liftN {p k : Nat} {Θ : Ctx ζ ℓ 0 p} {ψ ξ : Subst ζ ℓ m p}
    {Ξ : Ctx ζ ℓ m (m + k)} (hΞ : TeleWF E (fun _ => True) Γ Ξ)
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ξ i) ((Γ.get i).subst ψ)) (i : Var (m + k)) :
    Judgment E Δ (Θ ++ Ξ.substN ψ k) (ψ.liftN k i) (ξ.liftN k i)
      (((Γ ++ Ξ).get i).subst (ψ.liftN k)) := by
  induction Ξ using Tele.addInduction with
  | nil => exact j i
  | snoc k Ξ t ih =>
    have .snoc hΞ ⟨u, _, ht⟩ := hΞ
    cases i using Fin.lastCases with
    | last =>
      have hs : E[Θ ++ Ctx.substN ψ k Ξ] ⊢ ψ.liftN k ⊣ Γ ++ Ξ :=
        SubstEq.liftN hΞ (fun i => (j i).eq.left)
      have ht' := ht.substitution hs
      simp [Ctx.substN, Subst.liftN]
      convert Judgment.var ?_ using 1
      · simp
      · exact u
      · rw [Ctx.get_last]
        exact ht'.wk _
    | cast i =>
      simpa [Ctx.substN, Subst.liftN, Expr.wkN] using
        (ih hΞ i).wkN (Ξ := .snoc .nil (t.subst (ψ.liftN k)))

theorem extendFamily {p k : Nat} {Θ : Ctx ζ ℓ 0 p} {ψ ξ : Subst ζ ℓ m p}
    {Ξ : Ctx ζ ℓ m (m + k)} {xs ys : Fin k → Expr ζ ℓ p}
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ξ i) ((Γ.get i).subst ψ))
    (hx : ∀ i, Judgment E Δ Θ (xs i) (ys i)
      ((Ξ.entry (by omega) (by omega)).subst
        (Fin.append ψ fun q : Fin i.val => xs (q.castLE i.isLt.le)))) (i : Var (m + k)) :
    Judgment E Δ Θ (Fin.append ψ xs i) (Fin.append ξ ys i)
      (((Γ ++ Ξ).get i).subst (Fin.append ψ xs)) := by
  cases i using Fin.addCases with
  | left i => simpa using j i
  | right i => simpa [Ctx.get_subst_append_right] using hx i

end Judgment

end Metalean
