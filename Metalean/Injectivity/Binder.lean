/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Judgment

@[expose] public noncomputable section

namespace Metalean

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
    have e := hB.eq.substitution_congr (.snoc w.left.source ha) (w.eq.lift ha)
    have k := (eq_typeName (w.type hA.eq).left).snocConvTy (.ofDefEq e)
    rw [eval_pi, eval_pi, ← typeName_eq (w.type hA.eq), typeName_eq k, hA.agrees w,
      body_agrees w hA hB.agrees]
  · intro σ ρ w h
    have hv := (Level.imax_eq_zero_iff _ _).mp h
    subst v
    rw [eval_pi, decodeProp_pi]
    apply congrArg (Metalean.pi _ _ _)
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

end Metalean
