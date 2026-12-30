/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Locals

import Metalean.Injectivity.Inversion
import Metalean.Strengthening.Basic
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena}
  {ρ : Nat → Option Nat} {Γ : Ctx ζ ℓ 0 n} {i j r : ExprId}

def ExprId.Equivalent (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (i j : ExprId) :
    Prop :=
  i = j ∨ ∃ ℓ n, ∃ Γ : Ctx ζ ℓ 0 n, ∃ ρ e₁ e₂ t,
    Locals a D Γ ρ ∧ E[Γ] ⊢ ok ∧
    Denotes a D ρ 0 i e₁ ∧ Denotes a D ρ 0 j e₂ ∧ E[Γ] ⊢ e₁ ≡ e₂ : t

namespace ExprId.Equivalent

theorem of_defeq {e₁ e₂ t : Expr ζ ℓ n}
    (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (hi : Denotes a D ρ 0 i e₁) (hj : Denotes a D ρ 0 j e₂)
    (hd : E[Γ] ⊢ e₁ ≡ e₂ : t) : i.Equivalent a D E j :=
  .inr ⟨_, _, _, _, _, _, _, hρ, hΓ, hi, hj, hd⟩

theorem mono {b : LocalArena} (h : i.Equivalent a D E j) (he : b.Extends a) :
    i.Equivalent b D E j := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, hρ, hΓ, h₁, h₂, hd⟩
  · exact .inl rfl
  exact .of_defeq (hρ.mono he) hΓ (h₁.mono he) (h₂.mono he) hd

theorem map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    (h : i.Equivalent a D₁ E₁ j) (pre : E₁.Prefix E₂) (he : D₂.Extends pre.sigs D₁) :
    i.Equivalent a D₂ E₂ j := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, hρ, hΓ, h₁, h₂, hd⟩
  · exact .inl rfl
  exact .of_defeq (hρ.map he) (hΓ.map pre) (h₁.map he) (h₂.map he) (hd.map pre)

theorem symm (h : i.Equivalent a D E j) : j.Equivalent a D E i := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, hρ, hΓ, h₁, h₂, hd⟩
  · exact .inl rfl
  exact .of_defeq hρ hΓ h₂ h₁ hd.symm

theorem trans (hE : E ⊢ ok) (h₁ : i.Equivalent a D E j) (h₂ : j.Equivalent a D E r) :
    i.Equivalent a D E r := by
  rcases h₁ with rfl | ⟨ℓ₁, _, _, _, _, _, _, hρ₁, hΓ₁, hi, hj₁, hd₁⟩
  · exact h₂
  rcases h₂ with rfl | ⟨ℓ₂, _, _, _, _, _, _, hρ₂, hΓ₂, hj₂, hr, hd₂⟩
  · exact .of_defeq hρ₁ hΓ₁ hi hj₁ hd₁
  have hl₁ := le_max_left ℓ₁ ℓ₂
  have hl₂ := le_max_right ℓ₁ ℓ₂
  have ⟨_, _, _, _, _, hρ, hm₁, hm₂, hσ, ⟨w⟩⟩ :=
    (hρ₁.castLE hl₁).amalgamate (hρ₂.castLE hl₂) (hΓ₁.instLevel _) (hΓ₂.instLevel _)
  have he := ((hj₁.castLE hl₁).subst hm₁).unique ((hj₂.castLE hl₂).subst hm₂)
  have h₁ := (hd₁.instLevel _).substitution hσ
  have h₂ := (hd₂.instLevel _).substitution w.typed
  rw [← he] at h₂
  exact .of_defeq hρ w.target ((hi.castLE hl₁).subst hm₁) ((hr.castLE hl₂).subst hm₂)
    (h₁.trans (Defeq.retype hE w.target h₂ h₁.right))

theorem equivalence (hE : E ⊢ ok) : Equivalence (Equivalent a D E) :=
  ⟨fun _ => .inl rfl, symm, trans hE⟩

theorem defeq {e₁ e₂ t₁ : Expr ζ ℓ n}
    (h : i.Equivalent a D E j) (hρ : Locals a D Γ ρ)
    (hi : Denotes a D ρ 0 i e₁) (hj : Denotes a D ρ 0 j e₂) :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e₁ : t₁ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ := by
  intro hE hΓ ht₁
  rcases h with rfl | ⟨ℓ', _, _, _, _, _, _, hρ', hΓ', hi', hj', hd⟩
  · exact (hi.unique hj) ▸ ht₁
  have hl' := le_max_left ℓ' ℓ
  have hl := le_max_right ℓ' ℓ
  have ⟨_, _, _, _, _, _, hm', hm, hσ, ⟨w⟩⟩ :=
    (hρ'.castLE hl').amalgamate (hρ.castLE hl) (hΓ'.instLevel _) (hΓ.instLevel _)
  have he := (hd.instLevel _).substitution hσ
  rw [((hi'.castLE hl').subst hm').unique ((hi.castLE hl).subst hm),
    ((hj'.castLE hl').subst hm').unique ((hj.castLE hl).subst hm)] at he
  have ht := ht₁.instLevel (Level.param ∘ Fin.castLE hl)
  have ⟨_, ht₂⟩ := (Strengthens.of_embedding hE (hΓ.instLevel _) w
    (e₂{Level.param ∘ Fin.castLE hl})).infer he.right
  have hr := reflectDefeq hE (hΓ.instLevel _) w.toExtension ht ht₂
    (Defeq.retype hE w.target he (ht.substitution w.typed))
  have ⟨ls, hls⟩ := (Fin.castLE_injective hl).surjective_comp_right'
    (fun _ => Level.zero) (@Level.param ℓ)
  have hv : (fun p : Fin ℓ => Level.param (p.castLE hl)){ls} = Level.param := hls
  change (fun p : Fin ℓ => ls (p.castLE hl)) = Level.param at hls
  simpa [Function.comp_def, hls, hv] using hr.instLevel ls

end ExprId.Equivalent

end Metalean.Checker.Fast
