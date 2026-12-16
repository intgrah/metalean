/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Model.Domains

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat}
  {Γ : Ctx ζ ℓ 0 n} {f : Expr ζ ℓ n}

theorem Computable.of_appsData {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)}
    {ρ : Subst ζ ℓ m n} {B : Expr ζ ℓ (m + p)}
    (hE : EnvWF E) (wf : ComputableSubst E Θ Γ ρ) (hr : DataType E Γ ((Ξ.pi B).subst ρ))
    (hf : E[Γ] ⊢ f : (Ξ.pi B).subst ρ)
    (hn : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ {q} {Ξ' : Ctx ζ ℓ m (m + q)}, Initial Ξ' Ξ →
      ∀ xs, ComputableSubst E (Θ ++ Ξ') Δ (Fin.append (ρ.comp σ) xs) →
      ∃ t, E[Δ] ⊢ (f.subst σ).apps xs ↠ t)
    (he : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ xs, ComputableSubst E (Θ ++ Ξ) Δ (Fin.append (ρ.comp σ) xs) →
      let C := B.subst (Fin.append (ρ.comp σ) xs)
      let g := (f.subst σ).apps xs
      DataType E Δ C → E[Δ] ⊢ g : C → E[Δ] ⊩ g : C) :
    E[Γ] ⊩ f : (Ξ.pi B).subst ρ := by
  induction Ξ using Tele.addInduction with
  | nil =>
    have h := he (.id wf.target) Fin.elim0 (by simpa using wf)
    simp at h
    exact h hr hf
  | snoc p Ξ A ih =>
    refine ih (B := .forallE A B) hr hf (fun {_ _ _} hσ {_ _} h => hn hσ (.snoc h)) ?_
    intro j Δ σ hσ xs w C g hπ hg
    simp only [C, Expr.subst] at hg hπ ⊢
    have ⟨_, hb, heq⟩ := hπ.pi_inv hE hσ.target
    rw [heq]
    refine ⟨hg, hn hσ (.snoc .refl) xs w, ?_⟩
    intro l Ω τ hτ a ha
    let ys := fun i => (xs i).subst τ
    have ht := hb hτ a ha
    have happ := (hg.substitution hτ.typed).app ha.typed
    have h := he (hσ.comp hτ) (Fin.snoc ys a) (by
      rw [← Subst.comp_assoc]
      exact w.snocFamily hτ ha)
    simp only [Expr.subst_subst, Subst.lift_comp_extend, Subst.append_comp] at ht ⊢
    simp [g, ys, Expr.apps_last, Fin.append_snoc, Expr.inst_subst_lift, Subst.extend, Subst.comp]
      at h ht happ ⊢
    exact h ht happ

end Metalean.Normalisation
