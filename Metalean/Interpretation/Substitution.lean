/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Interpretation.Expr
public import Metalean.Syntax.Substitution

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {ℓ n m k : Nat} (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

private theorem extend_precomp (σ : Subst ζ ℓ k n) (ξ : Ren m k) (t : Expr ζ ℓ n) :
    (σ.extend t).precomp ξ.lift = (σ.precomp ξ).extend t := by
  funext v
  cases v using Fin.lastCases <;> simp [Subst.precomp]

private theorem snoc_lift (ρ : Val ζ ℓ n k) (ξ : Ren m k) (x : V ζ ℓ n) :
    (Fin.snoc ρ x : Val ζ ℓ n (k + 1)) ∘ ξ.lift = Fin.snoc (ρ ∘ ξ) x := by
  funext v
  cases v using Fin.lastCases <;> simp

private theorem map_args {ι : IndSig} {s : Fin ι.nsorts}
    (ps : Fin ι.nparams → Expr ζ ℓ m) (ms : Fin ι.nsorts → Expr ζ ℓ m)
    (mins : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ m)
    (is : Fin (ι.nindices s) → Expr ζ ℓ m) (maj : Expr ζ ℓ m)
    (f : Expr ζ ℓ m → Expr ζ ℓ k) :
    Inductive.recrSubst (fun i => f (ps i)) (fun i => f (ms i)) (fun i j => f (mins i j))
      (fun i => f (is i)) (f maj) = fun v => f (Inductive.recrSubst ps ms mins is maj v) := by
  funext v
  obtain ⟨b, rfl⟩ := IndSig.RecrBinder.resolve_surjective v
  cases b <;> simp

theorem eval_rename (e : Expr ζ ℓ m) (ξ : Ren m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) :
    eval E Γ (e.rename ξ) σ ρ = eval E Γ e (σ.precomp ξ) (ρ ∘ ξ) := by
  induction e generalizing k with
  | recr η s ls l ps ms mins is maj hp hm hc hi ha =>
    have h := Inductive.forall_recrSubst_image
      (motive := fun e => eval E Γ (e.rename ξ) σ ρ = eval E Γ e (σ.precomp ξ) (ρ ∘ ξ))
      (fun i => hp i ξ σ ρ) (fun i => hm i ξ σ ρ) (fun i j => hc i j ξ σ ρ)
      (fun i => hi i ξ σ ρ) (ha ξ σ ρ)
    rw [eval_eq, eval_eq]
    simp [evaluate, map_args ps ms mins is maj (Expr.rename ξ), h]
    congr 1
    funext i
    exact Expr.rename_subst σ ξ _
  | _ =>
    rw [eval_eq, eval_eq]
    simp [evaluate, *, extend_precomp, snoc_lift]

theorem eval_wk (e : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    eval E Γ e.wk (σ.extend t) (Fin.snoc ρ x) = eval E Γ e σ ρ := by
  rw [Expr.wk, Expr.wkFrom, eval_rename]
  have h : (σ.extend t).precomp (Ren.wkFrom m) = σ := by
    funext v
    simp [Subst.precomp, v.isLt]
  rw [h]
  apply congrArg (eval E Γ e σ)
  funext v
  simp [v.isLt]

private theorem lift_valuation (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
      Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [eval_eq E Γ (.var _), evaluate]
  | cast => simp [eval_wk]

theorem eval_subst (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) :
    eval E Γ (e.subst τ) σ ρ = eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) := by
  induction e generalizing k with
  | var => rw [Expr.subst, eval_eq E Γ (.var _)]; rfl
  | recr η s ls l ps ms mins is maj hp hm hc hi ha =>
    have h := Inductive.forall_recrSubst_image
      (motive := fun e => eval E Γ (e.subst τ) σ ρ = eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ))
      (fun i => hp i τ σ ρ) (fun i => hm i τ σ ρ) (fun i j => hc i j τ σ ρ)
      (fun i => hi i τ σ ρ) (ha τ σ ρ)
    rw [eval_eq, eval_eq]
    simp [evaluate, map_args ps ms mins is maj (Expr.subst τ), h]
    congr 1
    funext i
    exact Expr.subst_subst τ σ _
  | _ =>
    rw [eval_eq, eval_eq]
    simp [evaluate, *, lift_valuation]

theorem eval_inst (e : Expr ζ ℓ (m + 1)) (t : Expr ζ ℓ m)
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ (e.inst t) σ ρ = eval E Γ e (σ.extend (t.subst σ)) (Fin.snoc ρ (eval E Γ t σ ρ)) := by
  rw [Expr.inst, eval_subst]
  have h : (Subst.id.extend t).comp σ = σ.extend (t.subst σ) := by
    funext i
    cases i using Fin.lastCases <;> simp [Subst.comp, Subst.id]
  rw [h]
  apply congrArg (eval E Γ e _)
  funext i
  cases i using Fin.lastCases <;> simp [Subst.id, eval_eq E Γ (.var _), evaluate]

theorem eval_closed (e : Expr ζ ℓ 0) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ e.wkClosed σ ρ = eval E Γ e Fin.elim0 ⊥ := by
  rw [← Expr.subst_closed e Fin.elim0, eval_subst]
  exact congrArg₂ (fun σ ρ => eval E Γ e σ ρ) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end Metalean
