/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Basic

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p d : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)} {Δ : Ctx ζ ℓ m d}
  {σ : Subst ζ ℓ m n} {xs : Subst ζ ℓ p n} {f : Expr ζ ℓ n}

variable (hE : EnvWF E)
include hE

private theorem Initial.prefixHead {B : Expr ζ ℓ d} (h : Initial Ξ Δ)
    (w : ComputableSubst E (Θ ++ Ξ) Γ (Fin.append σ xs))
    (hr : DataType E Γ ((Δ.pi B).subst σ))
    (hf : E[Γ] ⊩ f : (Δ.pi B).subst σ)
    (hb : ∀ {τ : Subst ζ ℓ d n}, DataType E Γ (B.subst τ) →
      E[Γ] ⊩ f.apps xs : B.subst τ → ∃ t, E[Γ] ⊢ f.apps xs ↠ t) :
    ∃ t, E[Γ] ⊢ f.apps xs ↠ t := by
  induction h with
  | refl =>
    have ⟨ht, ha⟩ := hr.apps hE w.target w.entry
    exact hb ht (ha hf)
  | @snoc _ _ A _ ih =>
    refine ih (B := .forallE A B) hr hf ?_
    intro τ ht hg
    rw [Expr.subst] at ht hg
    rw [(ht.pi_inv hE w.target).2.2] at hg
    exact hg.rel.head

theorem Computable.prefixHead {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ d}
    {is : Fin (ι.nindices s) → Expr ζ ℓ d} (h : Initial Ξ Δ)
    (w : ComputableSubst E (Θ ++ Ξ) Γ (Fin.append σ xs))
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hf : E[Γ] ⊩ f : (Δ.pi (.ind η s ls ps is)).subst σ) :
    ∃ t, E[Γ] ⊢ f.apps xs ↠ t := by
  refine h.prefixHead hE w (hf.piIndData hz) hf ?_
  intro τ _ hg
  have .intro hr ha := hg
  obtain ⟨_, _, _, _, rfl⟩ := hr.ind_inv hz
  exact ha.rel.head

end Metalean.Normalisation
