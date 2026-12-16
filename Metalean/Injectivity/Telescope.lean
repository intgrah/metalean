/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Pi

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k p : Nat} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

def apps (d : V ζ ℓ n) (ts : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) : V ζ ℓ n :=
  Fin.foldl k (fun f i => app f (ts i) (xs i)) d

theorem eval_apps (f : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ m) :
    eval E Δ (f.apps xs) σ ρ =
      apps (eval E Δ f σ ρ) (fun i => (xs i).subst σ) (fun i => eval E Δ (xs i) σ ρ) := by
  induction k with
  | zero => simp [apps]
  | succ k ih =>
    rw [Expr.apps_last, eval_app, ih, apps, apps, Fin.foldl_succ_last]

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
    (h : ∀ i, let A := Θ.entry (p := m + i.val) (by omega) (by omega)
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
    simp [e'] at ht hn hx
    have q := ih (.lam A e) (fun i => ts i.castSucc) (fun i => us i.castSucc) (fun i => xs i.castSucc)
      (fun i => by simpa using h i.castSucc)
    rw [apps, Fin.foldl_succ_last]
    unfold apps at q
    rw [show Ctx.lam e (Θ.snoc A) = Ctx.lam (.lam A e) Θ from rfl, q, eval_lam, app_lam]
    have d := eq_typeName (IsType.typeEq ht.regular).left
    unfold body family
    simp only [bind_typed _ (d.conv ht), ← name_eq d ht, hn,
      OmegaCompletePartialOrder.ContinuousHom.ofFun_apply, hx]
    simp [Subst.extend, ← Fin.append_snoc, ← Fin.init_def]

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
    simp [apps, Fin.foldl_succ_last]
    exact q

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
    have ad := hB.typeEq.substitution_congr hw d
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
    (e : E[Δ] ⊢ σ ≡ τ ⊣ Γ) (j : Context E Δ (Ξ ++ Θ))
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

end Metalean
