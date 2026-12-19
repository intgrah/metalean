/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Binder

@[expose] public noncomputable section

namespace Metalean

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
  exact name_eq (TypeEq.inst_congr₂ (e.symm.snocConvTy (eq_typeName k.left)) (eq_name ha))
    (.appDF hA hb (eq_name hf) (eq_name ha) (hb.inst_congr (eq_name ha)))

theorem beta_name (ha : E[Δ] ⊢ a : A) (hb : E[Δ.snoc A] ⊢ b : B)
    (hn : name E Δ A a = a) :
    name E Δ ((typeName E (Δ.snoc (typeName E Δ A)) B).inst a)
      (.app (name E Δ (.forallE A B) (.lam A b)) a) = name E Δ (B.inst a) (b.inst a) := by
  have ⟨_, hA⟩ := ha.regular
  have ⟨_, hB⟩ := hb.regular
  have e := app_name ha hB (.lamDF hA hB hB hb hb)
  rw [hn] at e
  exact e.symm.trans (name_eq (.ofDefEq (hB.inst_congr ha))
    (.beta hA hB hb ha (hB.inst_congr ha) (hb.inst_congr ha)))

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

theorem Judgment.beta (hA : Judgment E Δ Γ A A (.sort u))
    (hB : E[Γ.snoc A] ⊢ B : .sort v) (hb : Judgment E Δ (Γ.snoc A) b b B)
    (ha : Judgment E Δ Γ a a A) (hi : E[Γ] ⊢ B.inst a : .sort v)
    (h : Judgment E Δ Γ (b.inst a) (b.inst a) (B.inst a)) :
    Judgment E Δ Γ (.app (.lam A b) a) (b.inst a) (B.inst a) := by
  apply ofRight (.beta hA.eq hB hb.eq ha.eq hi h.eq) h
  intro σ ρ w
  rw [eval_app, eval_lam, app_lam, body_at w hA hb ha]

theorem Judgment.eta (hA : E[Γ] ⊢ A : .sort u) (hB : E[Γ.snoc A] ⊢ B : .sort v)
    (hw : E[Γ.snoc A] ⊢ A.wk : .sort u)
    (hk : E[Γ.snoc A] ⊢ f.wk : .forallE A.wk (B.wkFrom m))
    (hf : Judgment E Δ Γ f f (.forallE A B)) :
    Judgment E Δ Γ (.lam A (.app f.wk (.var (Fin.last m)))) f (.forallE A B) := by
  apply ofRight (.eta hA hB hw hk hf.eq) hf
  intro σ ρ w
  have p := hf.fixed w
  rw [eval_pi] at p
  have e := p
  rw [project_pi] at e
  rw [eval_lam]
  refine Eq.trans ?_ e
  apply congrArg (lam _)
  conv => lhs; unfold body family
  apply bind_ext
  intro t ht hn d
  have k := app_equation p ht (project E Δ t (eval E Δ A σ ρ, d))
  simp only [hn, project_idempotent] at k
  simpa [eval_app, eval_wk, eval_eq E Δ (.var _), evaluate] using k

end Metalean
