/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.World

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}

inductive Initial (Ξ : Ctx ζ ℓ m (m + p)) : {n : Nat} → Ctx ζ ℓ m n → Prop where
  | refl : Initial Ξ Ξ
  | snoc {n : Nat} {Δ : Ctx ζ ℓ m n} {A : Expr ζ ℓ n} :
    Initial Ξ Δ → Initial Ξ (Δ.snoc A)

abbrev Args (ζ : Sigs) (ℓ n p : Nat) := Subst ζ ℓ p n → Prop

structure FieldDomains (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (ι : IndSig) where
  ordinary {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Args ζ ℓ m (ι.ctors s c).nfields
  recursive {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.ctors s c).nfields m)
    (r : Fin (ι.ctors s c).nrecFields) {p : Nat}
    (Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)) :
    Args ζ ℓ m p

variable {W : FieldDomains E Γ ι} {σ : Subst ζ ℓ n m}

def FieldDomains.map (hσ : Embedding E Γ Δ σ) (W : FieldDomains E Γ ι) : FieldDomains E Δ ι where
  ordinary hτ := W.ordinary (hσ.comp hτ)
  recursive hτ := W.recursive (hσ.comp hτ)

@[simp] theorem FieldDomains.map_map {p : Nat} {Θ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p}
    (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    (W.map hσ).map hτ = W.map (hσ.comp hτ) := by
  simp only [FieldDomains.map, FieldDomains.mk.injEq]
  constructor <;> funext k Ξ ρ hρ
  all_goals
    congr 1
    · exact (Subst.comp_assoc σ τ ρ).symm
    · exact Subsingleton.helim (by rw [Subst.comp_assoc]) _ _

structure FieldDomains.Agree (W₁ W₂ : FieldDomains E Γ ι)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) : Prop where
  ordinary : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) s c,
    W₁.ordinary hσ s c = W₂.ordinary hσ s c
  recursive : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) s c fs,
    W₁.ordinary hσ s c fs →
    ∀ r {p : Nat}
      (Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)),
    Initial Ξ (((E.get η).block.ctors s c).recursive r).tele{ls} →
    W₁.recursive hσ s c fs r Ξ = W₂.recursive hσ s c fs r Ξ

variable {W₁ W₂ : FieldDomains E Γ ι}

theorem FieldDomains.Agree.symm (h : W₁.Agree W₂ η ls) : W₂.Agree W₁ η ls where
  ordinary hσ s c := (h.ordinary hσ s c).symm
  recursive {_ _ _} hσ s c fs hf r {_} Ξ hΞ :=
    (h.recursive hσ s c fs ((h.ordinary hσ s c).symm ▸ hf) r Ξ hΞ).symm

theorem FieldDomains.Agree.map (hσ : Embedding E Γ Δ σ) (h : W₁.Agree W₂ η ls) :
    (W₁.map hσ).Agree (W₂.map hσ) η ls where
  ordinary hτ := h.ordinary (hσ.comp hτ)
  recursive hτ := h.recursive (hσ.comp hτ)

end Metalean.Normalisation
