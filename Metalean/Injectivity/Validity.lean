/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Denotation
public import Metalean.Model.Block
public import Metalean.Model.Map

@[expose] public noncomputable section

namespace Metalean

section Valuation

variable {ζ : Sigs} {ℓ n m : Nat}

/--
In well-formed contexts, `σ` is a well-typed substitution and each value in `ρ` is fixed
by projection at the corresponding substituted variable and its interpreted type.
-/
structure Admissible (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) : Prop where
  source : E[Γ] ⊢ ok
  target : E[Δ] ⊢ ok
  typed : E[Δ] ⊢ σ ⊣ Γ
  fixed : ∀ i, project E Δ (name E Δ ((Γ.get i).subst σ) (σ i))
    (eval E Δ (Γ.get i) σ ρ, ρ i) = ρ i

/-- Two admissible assignments share a valuation and have definitionally equal substitutions. -/
structure Related (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (σ τ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) : Prop where
  left : Admissible E Δ Γ σ ρ
  right : Admissible E Δ Γ τ ρ
  eq : E[Δ] ⊢ σ ≡ τ ⊣ Γ

variable {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {a b A : Expr ζ ℓ m} {u : Level ℓ}

theorem Admissible.refl (v : Admissible E Δ Γ σ ρ) : Related E Δ Γ σ σ ρ :=
  ⟨v, v, v.typed⟩

theorem Related.symm (v : Related E Δ Γ σ τ ρ) : Related E Δ Γ τ σ ρ :=
  ⟨v.right, v.left, v.eq.symm v.left.source⟩

theorem Related.sub (v : Related E Δ Γ σ τ ρ) (h : E[Γ] ⊢ a ≡ b : A) :
    E[Δ] ⊢ a.subst σ ≡ b.subst τ : A.subst σ :=
  h.substitution_congr (.ofEq v.left.source v.eq)

theorem Related.type (v : Related E Δ Γ σ τ ρ) (h : E[Γ] ⊢ a ≡ b : .sort u) :
    E[Δ] ⊢ a.subst σ ≡ b.subst τ typ :=
  .ofDefEq (v.sub h)

theorem Related.name (v : Related E Δ Γ σ τ ρ) (h : E[Γ] ⊢ a ≡ b : A) :
    name E Δ (A.subst σ) (a.subst σ) = name E Δ (A.subst τ) (b.subst τ) :=
  name_eq ((IsType.typeEq h.regular).substitution_congr (.ofEq v.left.source v.eq)) (v.sub h)

theorem Admissible.extend (v : Admissible E Δ Γ σ ρ) {t : Expr ζ ℓ n} {x : V ζ ℓ n}
    (hA : E[Γ] ⊢ A typ) (ht : E[Δ] ⊢ t : A.subst σ)
    (hx : project E Δ (name E Δ (A.subst σ) t) (eval E Δ A σ ρ, x) = x) :
    Admissible E Δ (Γ.snoc A) (σ.extend t) (Fin.snoc ρ x) := by
  refine ⟨.snoc v.source hA, v.target, SubstEq.extend ht v.typed, ?_⟩
  intro i
  cases i using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend, eval_wk]
  | cast i => simpa [Expr.wk_subst_extend, eval_wk] using v.fixed i

end Valuation

section Judgment

variable {ζ : Sigs} {ℓ n m : Nat}

/--
At target `Δ`, `a` and `b` are definitionally equal at `A` and have equal values at
related assignments. Projection at `A` fixes the common value, so it can be assigned
to a fresh variable of type `A`.
-/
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

theorem Context.wf (h : Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) Γ) : E[Γ] ⊢ ok :=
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

theorem Context.related (h : Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) Γ) (v : Admissible E Δ Γ σ ρ)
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

theorem substitution {p : Nat} {Θ : Ctx ζ ℓ 0 p} {ψ : Subst ζ ℓ m p}
    (h : Judgment E Δ Γ a b A) (hΓ : E[Γ] ⊢ ok)
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ψ i) ((Γ.get i).subst ψ)) :
    Judgment E Δ Θ (a.subst ψ) (b.subst ψ) (A.subst ψ) := by
  refine ⟨h.eq.substitution (fun i => (j i).eq), fun v => ?_, fun v => ?_⟩
  · rw [eval_subst, eval_subst, ← funext fun i => (j i).agrees v]
    exact h.agrees (v.comp hΓ j)
  · simpa [eval_subst] using h.fixed (v.comp hΓ j)

theorem substitution_congr {p : Nat} {Θ : Ctx ζ ℓ 0 p} {ψ₁ ψ₂ : Subst ζ ℓ m p}
    (h : Judgment E Δ Γ a b A) (hΓ : Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) Γ)
    (j : ∀ i, Judgment E Δ Θ (ψ₁ i) (ψ₂ i) ((Γ.get i).subst ψ₁)) :
    Judgment E Δ Θ (a.subst ψ₁) (b.subst ψ₂) (A.subst ψ₁) := by
  have hj : E[Θ] ⊢ ψ₁ ≡ ψ₂ ⊣ Γ := fun i => (j i).eq
  have hl := h.left.substitution (Context.wf hΓ) (fun i => (j i).left)
  refine ⟨h.eq.substitution_congr (.ofEq (Context.wf hΓ) hj), fun v => ?_, hl.fixed⟩
  rw [eval_subst, eval_subst, ← funext fun i => (j i).agrees v]
  exact h.agrees (Context.related hΓ (v.left.comp (Context.wf hΓ) fun i => (j i).left)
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
      ((Ξ.proj i).subst
        (Fin.append ψ fun q : Fin i.val => xs (q.castLE i.isLt.le)))) (i : Var (m + k)) :
    Judgment E Δ Θ (Fin.append ψ xs i) (Fin.append ξ ys i)
      (((Γ ++ Ξ).get i).subst (Fin.append ψ xs)) := by
  cases i using Fin.addCases with
  | left i => simpa using j i
  | right i => simpa [Ctx.get_subst_append_right] using hx i

end Judgment

end Judgment

section Binder

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m : Nat} {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
  {A A₁ A₂ a : Expr ζ ℓ m} {B B₁ B₂ b : Expr ζ ℓ (m + 1)} {u v : Level ℓ}

def body (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ m) (B : Expr ζ ℓ (m + 1))
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) : Body ζ ℓ n :=
  family E Δ (typeName E Δ (A.subst σ)) (eval E Δ A σ ρ) fun t =>
    .ofFun fun x => eval E Δ B (σ.extend t) (Fin.snoc ρ x)

theorem eval_pi :
    eval E Δ (.forallE A B) σ ρ =
      pi (typeName E Δ (A.subst σ)) (typeName E (Δ.snoc (typeName E Δ (A.subst σ))) (B.subst σ.lift))
        (eval E Δ A σ ρ) (body E Δ A B σ ρ) := eval_eq ..

theorem eval_lam :
    eval E Δ (.lam A b) σ ρ = lam (typeName E Δ (A.subst σ)) (body E Δ A b σ ρ) := eval_eq ..

theorem eval_app {f : Expr ζ ℓ m} :
    eval E Δ (.app f a) σ ρ = app (eval E Δ f σ ρ) (a.subst σ) (eval E Δ a σ ρ) := eval_eq ..

theorem Related.projected (w : Related E Δ Γ σ τ ρ) (hA : Judgment E Δ Γ A A (.sort u))
    {t : Expr ζ ℓ n} (ht : E[Δ] ⊢ t : typeName E Δ (A.subst σ))
    (hn : Metalean.name E Δ (typeName E Δ (A.subst σ)) t = t) (d : V ζ ℓ n) :
    Related E Δ (Γ.snoc A) (σ.extend t) (τ.extend t) (Fin.snoc ρ (project E Δ t (eval E Δ A σ ρ, d))) := by
  have e := eq_typeName (w.type hA.eq).left
  have h := e.symm.conv ht
  apply w.extend hA h
  rw [name_eq e h, hn, project_idempotent]

theorem body_agrees (w : Related E Δ Γ σ τ ρ) (hA : Judgment E Δ Γ A₁ A₂ (.sort u))
    (hB : ∀ {σ τ ρ}, Related E Δ (Γ.snoc A₁) σ τ ρ → eval E Δ B₁ σ ρ = eval E Δ B₂ τ ρ) :
    body E Δ A₁ B₁ σ ρ = body E Δ A₂ B₂ τ ρ := by
  unfold body family
  rw [← typeName_eq (w.type hA.eq), ← hA.agrees w]
  apply bind_ext
  exact fun _ ht hn d => hB (w.projected hA.left ht hn d)

theorem body_apply {t : Expr ζ ℓ n} {x : V ζ ℓ n} (ht : E[Δ] ⊢ t : A.subst σ)
    (hf : project E Δ (name E Δ (A.subst σ) t) (eval E Δ A σ ρ, x) = x) :
    body E Δ A B σ ρ t x =
      eval E Δ B (σ.extend (name E Δ (A.subst σ) t)) (Fin.snoc ρ x) := by
  have e := eq_typeName (IsType.typeEq ht.regular).left
  simp [body, family, bind_typed _ (e.conv ht), ← name_eq e ht, hf]

theorem body_at (w : Admissible E Δ Γ σ ρ) (hA : Judgment E Δ Γ A A (.sort u))
    (hb : Judgment E Δ (Γ.snoc A) b b B) (ha : Judgment E Δ Γ a a A) :
    body E Δ A b σ ρ (a.subst σ) (eval E Δ a σ ρ) = eval E Δ (b.inst a) σ ρ := by
  have h := w.refl.sub ha.eq
  rw [eval_inst, body_apply h (ha.fixed w)]
  exact (hb.agrees (w.refl.extend hA (eq_name h) (ha.fixed w))).symm

theorem body_point {t : Expr ζ ℓ n} (ht : E[Δ] ⊢ t : typeName E Δ (A.subst σ))
    (hn : name E Δ (typeName E Δ (A.subst σ)) t = t) (d : V ζ ℓ n) :
    body E Δ A B σ ρ t (project E Δ t (eval E Δ A σ ρ, d)) =
      eval E Δ B (σ.extend t) (Fin.snoc ρ (project E Δ t (eval E Δ A σ ρ, d))) := by
  simp [body, family, bind_typed _ ht, hn]

theorem Judgment.pi (hA : Judgment E Δ Γ A₁ A₂ (.sort u))
    (hB : Judgment E Δ (Γ.snoc A₁) B₁ B₂ (.sort v))
    (hB₂ : E[Γ.snoc A₂] ⊢ B₁ ≡ B₂ : .sort v) :
    Judgment E Δ Γ (.forallE A₁ B₁) (.forallE A₂ B₂) (.sort (.imax u v)) := by
  apply ofSort (.forallEDF hA.eq hB.eq hB₂)
  · intro σ τ ρ w
    have ha : E[Γ] ⊢ A₁ typ := ⟨_, hA.eq.left⟩
    have e := hB.eq.substitution_congr (.ofEq (.snoc w.left.source ha) (w.eq.lift ha))
    have k := (eq_typeName (w.type hA.eq).left).snocConvTy (.ofDefEq e)
    rw [eval_pi, eval_pi, ← typeName_eq (w.type hA.eq), typeName_eq k, hA.agrees w,
      body_agrees w hA hB.agrees]
  · intro σ ρ w h
    have hv := (Level.imax_eq_zero_iff _ _).mp h
    subst v
    rw [eval_pi, decodeProp_pi]
    apply congrArg (pi _ _ _)
    ext t d : 2
    unfold body family bind
    split
    · rename_i ht
      have e := eq_name ht
      have hn := (name_eq (IsType.typeEq ht.regular) e).symm
      have wp := w.refl.projected hA.left e.right hn d
      have k := hB.fixed wp.left
      rw [eval_eq E Δ (.sort _), evaluate, project_unfold] at k
      simp [next, reflect] at k
      exact k
    · exact decodeProp_bot E

end Binder

section Pi

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m : Nat} {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {u v : Level ℓ}

section

variable {A f a : Expr ζ ℓ n} {B b : Expr ζ ℓ (n + 1)}

theorem app_name (ha : E[Δ] ⊢ a : A) (hb : E[Δ.snoc A] ⊢ B : .sort v)
    (hf : E[Δ] ⊢ f : .forallE A B) :
    name E Δ (B.inst a) (.app f a) =
      name E Δ ((typeName E (Δ.snoc (typeName E Δ A)) B).inst (name E Δ A a))
        (.app (name E Δ (.forallE A B) f) (name E Δ A a)) := by
  have ⟨u, hA⟩ := ha.regular
  have e := eq_typeName (IsType.typeEq (t := A) ⟨u, hA⟩).left
  have k := e.snocConvTy (TypeEq.ofDefEq hb)
  have hσ := SubstCongr.extend .id ha.regular (by simpa using eq_name ha)
  exact name_eq ((e.symm.snocConvTy (eq_typeName k.left)).substitution_congr hσ)
    ((eq_name hf).app (eq_name ha))

theorem beta_name (ha : E[Δ] ⊢ a : A) (hb : E[Δ.snoc A] ⊢ b : B)
    (hn : name E Δ A a = a) :
    name E Δ ((typeName E (Δ.snoc (typeName E Δ A)) B).inst a)
      (.app (name E Δ (.forallE A B) (.lam A b)) a) = name E Δ (B.inst a) (b.inst a) := by
  have ⟨_, hA⟩ := ha.regular
  have ⟨_, hB⟩ := hb.regular
  have e := app_name ha hB (.lamDF hA hB hB hb hb)
  rw [hn] at e
  have hβ := hb.beta_inst ha
  exact e.symm.trans (name_eq (IsType.typeEq hβ.regular) hβ)

theorem project_pi (s : Expr ζ ℓ n) (d : V ζ ℓ n) (g : Body ζ ℓ n) (x : V ζ ℓ n) :
    project E Δ s (pi A B d g, x) =
      lam A (bind E Δ A fun t => .ofFun fun y =>
        let z := project E Δ t (d, y)
        project E Δ (name E Δ (B.inst t) (.app s t)) (g t z, app x t z)) := by
  rw [project_unfold]
  simp [next, pi, reflect]

theorem app_equation {s : Expr ζ ℓ n} {d x : V ζ ℓ n} {g : Body ζ ℓ n}
    (hf : project E Δ s (pi A B d g, x) = x) (ha : E[Δ] ⊢ a : A) (y : V ζ ℓ n) :
    app x a y =
      let t := name E Δ A a
      let z := project E Δ t (d, y)
      project E Δ (name E Δ (B.inst t) (.app s t)) (g t z, app x t z) := by
  rw [project_pi] at hf
  simpa [bind_typed _ ha] using congrArg (fun f => app f a y) hf.symm

end

variable {A A₁ A₂ f f₁ f₂ a a₁ a₂ : Expr ζ ℓ m} {B b b₁ b₂ : Expr ζ ℓ (m + 1)}

theorem Judgment.application (hA : Judgment E Δ Γ A A (.sort u))
    (hB : Judgment E Δ (Γ.snoc A) B B (.sort v))
    (hf : Judgment E Δ Γ f₁ f₂ (.forallE A B)) (ha : Judgment E Δ Γ a₁ a₂ A)
    (hi : E[Γ] ⊢ B.inst a₁ ≡ B.inst a₂ : .sort v) :
    Judgment E Δ Γ (.app f₁ a₁) (.app f₂ a₂) (B.inst a₁) := by
  refine ⟨.appDF hA.eq hB.eq hf.eq ha.eq hi, fun {σ τ ρ} w => ?_, fun {σ ρ} w => ?_⟩
  · have p := hf.fixed w.left
    rw [eval_pi] at p
    have e := (eq_typeName (w.type hA.eq).left).conv (w.sub ha.eq)
    rw [eval_app, eval_app, ← hf.agrees w, ← ha.agrees w,
      app_equation p e.left, app_equation p e.right, name_eq (IsType.typeEq e.regular) e]
  · have p := hf.fixed w
    rw [eval_pi] at p
    have t := w.refl.sub ha.eq.left
    have e := eq_typeName (w.refl.type hA.eq).left
    have b' := hB.eq.substitution (w.typed.lift ⟨_, hA.eq⟩)
    have k := app_name t b' (w.refl.sub hf.eq.left)
    have q := app_equation p (e.conv t) (eval E Δ a₁ σ ρ)
    dsimp only at q
    rw [← name_eq e t, ha.fixed w] at q
    have j := (w.refl.extend hA (eq_name t) (ha.fixed w))
    have d := body_point (B := B) (ρ := ρ) (e.conv (eq_name t).right)
      (name_eq e (eq_name t)).symm
      (eval E Δ a₁ σ ρ)
    rw [ha.fixed w, ← hB.agrees j, ← eval_inst] at d
    rw [d] at q
    rw [eval_app, Expr.inst_subst, Expr.subst, k, q]
    exact project_idempotent ..

theorem Judgment.lambda (hA : Judgment E Δ Γ A₁ A₂ (.sort u))
    (hB : E[Γ.snoc A₁] ⊢ B : .sort v) (hB' : E[Γ.snoc A₂] ⊢ B : .sort v)
    (hb : Judgment E Δ (Γ.snoc A₁) b₁ b₂ B) (hb' : E[Γ.snoc A₂] ⊢ b₁ ≡ b₂ : B) :
    Judgment E Δ Γ (.lam A₁ b₁) (.lam A₂ b₂) (.forallE A₁ B) := by
  refine ⟨.lamDF hA.eq hB hB' hb.eq hb', fun w => ?_, fun {σ ρ} w => ?_⟩
  · rw [eval_lam, eval_lam, typeName_eq (w.type hA.eq), body_agrees w hA hb.agrees]
  rw [eval_pi, eval_lam, project_pi]
  apply congrArg (lam _)
  conv => rhs; unfold body family
  apply bind_ext
  intro t ht hn d
  have e := eq_typeName (w.refl.type hA.eq).left
  have h := e.symm.conv ht
  have k := beta_name h (hb.eq.left.substitution (w.typed.lift ⟨_, hA.eq.left⟩))
    ((name_eq e h).trans hn)
  rw [Expr.inst_subst_lift, Expr.inst_subst_lift] at k
  simp only [Expr.subst, ContinuousHom.ofFun_apply, k, app_lam, body_point ht hn]
  exact hb.fixed (w.refl.projected hA.left ht hn d).left

end Pi

section Telescope

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k p : Nat} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem eval_apps (f : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ m) :
    eval E Δ (f.apps xs) σ ρ =
      apps (eval E Δ f σ ρ) (fun i => (xs i).subst σ) (fun i => eval E Δ (xs i) σ ρ) := by
  induction k with
  | zero => simp [apps]
  | succ k ih => simp [Expr.apps_last, eval_app, ih, apps_last, Fin.init_def]

theorem eval_wkN (e : Expr ζ ℓ m) (ts : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) :
    eval E Δ (e.wkN k) (Fin.append σ ts) (Fin.append ρ xs) = eval E Δ e σ ρ := by
  induction k with
  | zero => simp [Expr.wkN]
  | succ k ih =>
    rw [Expr.wkN, ← Fin.snoc_init_self ts, ← Fin.snoc_init_self xs,
      Fin.append_snoc, Fin.append_snoc]
    exact (eval_wk E Δ _ _ _ _ _).trans (ih _ _)

theorem eval_liftN (e : Expr ζ ℓ (p + k)) (ψ : Subst ζ ℓ p m)
    (ts : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) :
    eval E Δ (e.subst (ψ.liftN k)) (Fin.append σ ts) (Fin.append ρ xs) =
      eval E Δ e (Fin.append (ψ.comp σ) ts) (Fin.append (fun i => eval E Δ (ψ i) σ ρ) xs) := by
  rw [eval_subst, Subst.liftN_comp_append]
  apply congrArg (eval E Δ e _)
  funext i
  cases i using Fin.addCases with
  | left i => simp [eval_wkN]
  | right i => rw [Subst.liftN_var, eval_eq, evaluate, Fin.append_right, Fin.append_right]

theorem apps_lam (Θ : Ctx ζ ℓ m (m + k)) (e : Expr ζ ℓ (m + k))
    (ts us : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k)
    (h : ∀ i, let A := Θ.proj i
      let τ := Fin.append σ (fun j : Fin i.val => us (j.castLE i.isLt.le))
      let y := Fin.append ρ (fun j : Fin i.val => xs (j.castLE i.isLt.le))
      E[Δ] ⊢ ts i : A.subst τ ∧ name E Δ (A.subst τ) (ts i) = us i ∧
        project E Δ (us i) (eval E Δ A τ y, xs i) = xs i) :
    apps (eval E Δ (Θ.lam e) σ ρ) ts xs =
      eval E Δ e (Fin.append σ us) (Fin.append ρ xs) := by
  induction Θ using Tele.addInduction with
  | nil => simp [apps, Ctx.lam]
  | snoc k Θ A ih =>
    have ⟨ht, hn, hx⟩ := h (Fin.last k)
    have e' (j : Fin k) (h : k ≤ k + 1) : j.castLE h = j.castSucc := rfl
    simp [e', ← Fin.init_def] at ht hn hx
    have q := ih (.lam A e) (Fin.init ts) (Fin.init us) (Fin.init xs)
      (fun i => by simpa [Fin.init] using h i.castSucc)
    rw [← hn] at hx
    rw [apps_last, Ctx.lam, Tele.foldr_snoc, q, eval_lam, app_lam, body_apply ht hx, hn]
    simp [Subst.extend, ← Fin.append_snoc]

inductive Spine (σ : Subst ζ ℓ m n) (z : V ζ ℓ n) :
    {p : Nat} → Ctx ζ ℓ m p → Subst ζ ℓ p n → Subst ζ ℓ p n → V ζ ℓ n → V ζ ℓ n → Prop where
  | nil (τ : Subst ζ ℓ m n) : Spine σ z .nil σ τ z z
  | snoc {p : Nat} {Θ : Ctx ζ ℓ m p} {β γ : Subst ζ ℓ p n} {x y : V ζ ℓ n} (B : Expr ζ ℓ p)
    (a b : Expr ζ ℓ n) (d : V ζ ℓ n) :
    Spine σ z Θ β γ x y →
    Spine σ z (Θ.snoc B) (β.extend a) (γ.extend b) (app x a d) (app y b d)

variable {z x y : V ζ ℓ n} {β γ : Subst ζ ℓ p n}

theorem Spine.append {Θ : Ctx ζ ℓ m p} (h : Spine σ z Θ β γ x y)
    (Ξ : Ctx ζ ℓ p (p + k)) (ts us : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) :
    Spine σ z (Θ ++ Ξ) (Fin.append β ts) (Fin.append γ us) (apps x ts xs) (apps y us xs) := by
  induction Ξ using Tele.addInduction with
  | nil => simpa [apps]
  | snoc k Ξ A ih =>
    have q := (ih (Fin.init ts) (Fin.init us) (Fin.init xs)).snoc A
      (ts (Fin.last k)) (us (Fin.last k)) (xs (Fin.last k))
    simp [Subst.extend, ← Fin.append_snoc] at q
    rwa [apps_last, apps_last]

theorem Spine.agree {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ m p}
    {t : Expr ζ ℓ n} {A : Expr ζ ℓ p} (s : Spine σ z Θ β γ x y)
    (h : E[Γ ++ Θ] ⊢ ok)
    (e : E[Δ] ⊢ β ≡ γ ⊣ Γ ++ Θ)
    (hf : project E Δ t (eval E Δ (Θ.pi A) σ ρ, z) = z) :
    x = y ∧ ∃ τ w u, E[Δ] ⊢ β ≡ τ ⊣ Γ ++ Θ ∧ project E Δ u (eval E Δ A τ w, x) = x := by
  induction s with
  | nil => exact ⟨rfl, σ, ρ, t, e.left, hf⟩
  | @snoc k Θ β γ x y B a b l s ih =>
    have .snoc hw hB := h
    have p : E[Δ] ⊢ β ≡ γ ⊣ Γ ++ Θ := by
      intro i
      simpa [Expr.wk_subst_extend] using e i.castSucc
    have ⟨eq, τ, w, u, d, f⟩ := ih (A := .forallE B A) hw p hf
    have g : E[Δ] ⊢ a ≡ b : B.subst β := by
      simpa [Expr.wk_subst_extend] using e (Fin.last k)
    have ad := hB.typeEq.substitution_congr (.ofEq hw d)
    have bd := eq_typeName ad.right
    have g' := (ad.trans bd).conv g
    rw [eval_pi] at f
    have hf₁ := app_equation f g'.left l
    have hf₂ := app_equation f g'.right l
    dsimp only at hf₁ hf₂
    rw [← name_eq bd.right.typeEq g'] at hf₂
    refine ⟨by rw [← eq, hf₁, hf₂], ?_⟩
    have b := eq_name g'.left
    rw [hf₁]
    have hb := (name_eq bd.right.typeEq b).symm
    simp only [body, family, bind_typed _ b.right, hb,
      OmegaCompletePartialOrder.ContinuousHom.ofFun_apply, project_idempotent]
    exact ⟨_, _, _, d.extend ((ad.trans bd).symm.conv b), project_idempotent ..⟩

theorem lam_agree {Γ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ 0 p} {Θ : Ctx ζ ℓ p (p + k)}
    {τ : Subst ζ ℓ m n} {ψ : Subst ζ ℓ p m} {y : Val ζ ℓ n p}
    (v : Related E Δ Ξ (ψ.comp σ) (ψ.comp τ) y)
    (e : E[Δ] ⊢ σ ≡ τ ⊣ Γ) (j : Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) (Ξ ++ Θ))
    (a : Expr ζ ℓ (m + k))
    (ha : ∀ ts xs, Related E Δ (Ξ ++ Θ) (Fin.append (ψ.comp σ) ts)
      (Fin.append (ψ.comp τ) ts) (Fin.append y xs) →
      E[Δ] ⊢ Fin.append σ ts ≡ Fin.append τ ts ⊣ Γ ++ Θ.substN ψ k →
      eval E Δ a (Fin.append σ ts) (Fin.append ρ xs) =
        eval E Δ a (Fin.append τ ts) (Fin.append ρ xs))
    (hy : y = fun i => eval E Δ (ψ i) σ ρ)
    (hy' : y = fun i => eval E Δ (ψ i) τ ρ) :
    eval E Δ ((Θ.substN ψ k).lam a) σ ρ = eval E Δ ((Θ.substN ψ k).lam a) τ ρ := by
  induction Θ using Tele.addInduction with
  | nil => simpa [Ctx.lam] using ha Fin.elim0 Fin.elim0 (by simpa using v) (by simpa using e)
  | snoc k Θ B ih =>
    have .snoc j ⟨_, jb⟩ := j
    refine ih j _ ?_
    intro ts xs w d
    have h := w.type jb.eq
    have q := jb.agrees w
    rw [eval_lam, eval_lam]
    simp only [Expr.subst_subst, Subst.liftN_comp_append, ← typeName_eq h]
    apply congrArg (lam _)
    unfold body family
    simp only [Expr.subst_subst, Subst.liftN_comp_append, eval_liftN, ← hy, ← hy',
      ← typeName_eq h, ← q]
    apply bind_ext
    intro t ht hn z
    have ht' := (eq_typeName h.left).symm.conv ht
    have b := w.projected jb ht hn z
    have d' := d.extend (t := B.subst (ψ.liftN k)) (e₁ := t) (e₂ := t) (by
      rw [Expr.subst_subst, Subst.liftN_comp_append]
      exact ht')
    simp only [OmegaCompletePartialOrder.ContinuousHom.ofFun_apply]
    simpa [Subst.extend, ← Fin.append_snoc] using
      ha (Fin.snoc ts t) (Fin.snoc xs (project E Δ t
        (eval E Δ B (Fin.append (ψ.comp σ) ts) (Fin.append y xs), z)))
        (by simpa [Subst.extend, ← Fin.append_snoc] using b)
        (by simpa [Ctx.substN, Subst.extend, ← Fin.append_snoc] using d')

variable {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ m p}

/-- Each type in `Ξ` is valid at target `Δ` over `Γ` and the preceding declarations. -/
def TeleJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m) (Ξ : Ctx ζ ℓ m p) : Prop :=
  Ξ.Forall fun Φ A => ∃ u, Judgment E Δ (Γ ++ Φ) A A (.sort u)

theorem TeleJudgment.wf (h : TeleJudgment E Δ Γ Ξ) : TeleWF E (fun _ => True) Γ Ξ :=
  Tele.Forall.mono (fun _ ⟨u, ht⟩ => ⟨u, trivial, ht.eq⟩) h

theorem Context.substN {Ξ : Ctx ζ ℓ m (m + k)} {ψ : Subst ζ ℓ m p} (h : Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) (Γ ++ Ξ))
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ψ i) ((Γ.get i).subst ψ)) :
    TeleJudgment E Δ Θ (Ξ.substN ψ k) := by
  induction Ξ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Ξ B ih =>
    have .snoc h ⟨u, hB⟩ := h
    have hw := Context.wf h
    have hΞ : TeleWF E (fun _ => True) Γ Ξ := by
      simpa using hw.teleWF.of_append.2
    exact .snoc (ih h) ⟨u, hB.substitution hw (Judgment.liftN hΞ j)⟩

theorem TeleJudgment.appendCtx (h : TeleJudgment E Δ Γ Ξ) (hΓ : Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) Γ) :
    Interpretation.Context (fun Γ a A => Judgment E Δ Γ a a A) (Γ ++ Ξ) := by
  induction h with
  | nil => exact hΓ
  | snoc _ hB ih => exact .snoc ih hB

theorem TeleJudgment.related {ξ ψ : Subst ζ ℓ p n} {x : Val ζ ℓ n p}
    (h : TeleJudgment E Δ Γ Ξ) (v : Admissible E Δ (Γ ++ Ξ) ξ x)
    (e : E[Δ] ⊢ ξ ≡ ψ ⊣ Γ ++ Ξ)
    (w : Related E Δ Γ (fun i => ξ (i.castLE Ξ.le)) (fun i => ψ (i.castLE Ξ.le))
      (fun i => x (i.castLE Ξ.le))) :
    Related E Δ (Γ ++ Ξ) ξ ψ x := by
  induction h with
  | nil => exact w
  | snoc _ ht ih =>
    have ⟨_, hB⟩ := ht
    exact v.related_snoc hB e (ih v.wk_comp e.wk_comp w)

theorem TeleJudgment.apps_lam {Ξ : Ctx ζ ℓ m (m + k)} (h : TeleJudgment E Δ Γ Ξ)
    {a : Expr ζ ℓ (m + k)} {ts : Subst ζ ℓ k n} {xs : Val ζ ℓ n k}
    (j : ∀ {σ τ ρ}, Related E Δ (Γ ++ Ξ) σ τ ρ → eval E Δ a σ ρ = eval E Δ a τ ρ)
    (v : Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs)) :
    apps (eval E Δ (Ξ.lam a) σ ρ) ts xs =
      eval E Δ a (Fin.append σ ts) (Fin.append ρ xs) := by
  induction Ξ using Tele.addInduction with
  | nil => simp [apps, Ctx.lam]
  | snoc k Ξ B ih =>
    have .snoc h ⟨_, hB⟩ := h
    cases ts using Fin.snocCases
    cases xs using Fin.snocCases
    simp only [apps_last, Fin.init_snoc, Fin.snoc_last, Ctx.lam, Tele.foldr_snoc]
    rw [Fin.append_snoc, ← Subst.extend, Fin.append_snoc] at v ⊢
    have v' := v.wk_comp
    have ht := v.typed (Fin.last (m + k))
    have hf := v.fixed (Fin.last (m + k))
    simp [Expr.wk_subst_extend, eval_wk] at v' ht hf
    have q := ih h (fun w => by
      rw [eval_lam, eval_lam, typeName_eq (w.type hB.eq), body_agrees w hB j]) v'
    rw [q, eval_lam, app_lam, body_apply ht hf]
    exact (j (v'.refl.extend hB (eq_name ht) hf)).symm

end Telescope

section Approximation

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k p : Nat}

/--
At related assignments, evaluating either substituted term with `r` gives a value
below the full interpretation of the other.
-/
structure Approximates (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n)
    (Γ : Ctx ζ ℓ 0 m) (a b : Expr ζ ℓ m) : Prop where
  le : ∀ {k} (ψ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) {τ : Subst ζ ℓ m n},
    let xs := fun i => eval E Δ (ψ i) σ ρ
    Related E Δ Γ (ψ.comp σ) τ xs →
    r k (a.subst ψ) σ ρ ≤ eval E Δ b τ xs ∧ r k (b.subst ψ) σ ρ ≤ eval E Δ a τ xs

variable {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {r r₁ r₂ : Evaluation ζ ℓ n}
  {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {a b A A₁ A₂ : Expr ζ ℓ m}

theorem Approximates.of_agrees
    (h : ∀ {σ τ ρ}, Related E Δ Γ σ τ ρ → eval E Δ a σ ρ = eval E Δ b τ ρ)
    (hr : r ≤ fun _ => eval E Δ) : Approximates E Δ r Γ a b := by
  constructor
  intro k ψ σ ρ τ xs w
  exact ⟨(hr _ _ σ ρ).trans_eq ((eval_subst E Δ a ψ σ ρ).trans (h w)),
    (hr _ _ σ ρ).trans_eq ((eval_subst E Δ b ψ σ ρ).trans (h w.symm).symm)⟩

theorem Judgment.approximates (h : Judgment E Δ Γ a b A) (hr : r ≤ fun _ => eval E Δ) :
    Approximates E Δ r Γ a b :=
  .of_agrees h.agrees hr

namespace Approximates

theorem bot : Approximates E Δ ⊥ Γ a b :=
  ⟨fun _ _ _ _ _ => ⟨bot_le, bot_le⟩⟩

theorem of_ωSup {c : Chain (Evaluation ζ ℓ n)}
    (h : ∀ i, Approximates E Δ (c i) Γ a b) : Approximates E Δ (ωSup c) Γ a b := by
  constructor
  intro k ψ σ ρ τ xs w
  simp only [Pi.ωSup_apply, ContinuousHom.ωSup_def, ContinuousHom.ωSup_apply, ωSup_le_iff]
  exact ⟨fun i => ((h i).le ψ σ ρ w).1, fun i => ((h i).le ψ σ ρ w).2⟩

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
    (by simpa [Subst.comp_assoc, eval_subst] using w₁)).1
  have h₂ := (h.le (ξ₂.comp ψ) σ ρ
    (by simpa [Subst.comp_assoc, eval_subst] using w₂)).2
  simp only [Subst.comp, eval_subst] at h₁ h₂
  rw [Expr.subst_subst, Expr.subst_subst, eval_subst, eval_subst, ← he w, he w.symm]
  exact ⟨h₁, h₂⟩

theorem substitution_eq {ξ : Subst ζ ℓ m p} (h : Approximates E Δ r Γ a b)
    (hΓ : E[Γ] ⊢ ok)
    (hj : ∀ i, Judgment E Δ Θ (ξ i) (ξ i) ((Γ.get i).subst ξ)) :
    Approximates E Δ r Θ (a.subst ξ) (b.subst ξ) :=
  h.substitution (fun w => funext fun i => (hj i).agrees w) (fun w => w.comp hΓ hj)

theorem substitution_tele {q : Nat} {Ξ : Ctx ζ ℓ m q} {a b : Expr ζ ℓ q} {ξ₁ ξ₂ : Subst ζ ℓ q p}
    (h : Approximates E Δ r (Γ ++ Ξ) a b) (hΓ : E[Γ] ⊢ ok) (hΞ : TeleJudgment E Δ Γ Ξ)
    (j : ∀ i, Judgment E Δ Θ (ξ₁ i) (ξ₂ i) (((Γ ++ Ξ).get i).subst ξ₁))
    (hv : ∀ {σ τ ρ}, Related E Δ Θ σ τ ρ →
      Related E Δ Γ (fun i => ξ₁.comp σ (i.castLE Ξ.le)) (fun i => ξ₂.comp τ (i.castLE Ξ.le))
        (fun i => eval E Δ (ξ₁ (i.castLE Ξ.le)) σ ρ)) :
    Approximates E Δ r Θ (a.subst ξ₁) (b.subst ξ₂) :=
  h.substitution (fun w => funext fun i => (j i).agrees w) fun w =>
    hΞ.related (w.left.comp (hΞ.wf.appendCtxWF hΓ) fun i => (j i).left)
      (SubstEq.comp w.left.source (fun i => (j i).eq) w.eq) (hv w)

theorem wkN {Ξ : Ctx ζ ℓ m (m + k)} (h : Approximates E Δ r Γ a b) (hΓ : E[Γ] ⊢ ok) :
    Approximates E Δ r (Γ ++ Ξ) (a.subst (Subst.wkN k)) (b.subst (Subst.wkN k)) :=
  h.substitution_eq hΓ (Judgment.var_wkN hΓ Ξ)

theorem wkN_liftN {Φ : Ctx ζ ℓ m (m + p)} {a b : Expr ζ ℓ (m + p)}
    (h : Approximates E Δ r (Γ ++ Φ) a b) (hΓ : E[Γ] ⊢ ok)
    (hΦ : TeleWF E (fun _ => True) Γ Φ) (Ξ : Ctx ζ ℓ m (m + k)) :
    Approximates E Δ r ((Γ ++ Ξ) ++ Φ.substN (Subst.wkN k) p)
      (a.subst ((Subst.wkN k).liftN p)) (b.subst ((Subst.wkN k).liftN p)) :=
  h.substitution_eq (hΦ.appendCtxWF hΓ) (Judgment.liftN hΦ (Judgment.var_wkN hΓ Ξ))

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
    have hd := hb.substitution_congr (.ofEq (.snoc w'.left.source ht) (w'.eq.lift ht))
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

end Approximation

section Quotient

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}

theorem liftSpine_congr {η : Head ζ .init_quot} {u v : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ : Expr ζ ℓ n} (hE : EnvWF E)
    (hα : E[Δ] ⊢ α₁ ≡ α₂ : .sort u) (hr : E[Δ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Δ] ⊢ β₁ ≡ β₂ : .sort v) (hf : E[Δ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (hh : E[Δ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead v α₁ r₁ β₁ f₁) :
    liftSpine E Δ η u v α₁ r₁ β₁ f₁ h₁ = liftSpine E Δ η u v α₂ r₂ β₂ f₂ h₂ := by
  unfold liftSpine
  rw [name_eq (.ofDefEq .sortDF) hα, name_eq (.ofDefEq (Quot.relType_congr hα)) hr,
    name_eq (.ofDefEq .sortDF) hβ,
    name_eq (.ofDefEq (.forallEDF hα (hβ.wk α₁) (hβ.wk α₂))) hf,
    name_eq (.ofDefEq (Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf)) hh]

end Quotient

namespace Domain

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat}

/-- The domain interpretation compares terms at related assignments into `Δ`. -/
def model (Δ : Ctx ζ ℓ 0 n) (pre : Env.Prefix E₀ E) : Interpretation E₀ ℓ :=
  .comap pre (fun {_} => Judgment E Δ)

end Domain

end Metalean
