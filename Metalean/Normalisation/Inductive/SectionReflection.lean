/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Reflected
public import Metalean.Normalisation.Inductive.Section

import Metalean.Injectivity.Inversion
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Lifting ζ ℓ n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {A x : Expr ζ ℓ n}

theorem Section.reflects (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Section E Γ a) :
    Reflects E Γ a := by
  induction h with
  | computed hc => exact ⟨fun x hx _ => hc x hx⟩
  | pi ht hb _ ih => exact .pi hE hΓ ht hb (fun hσ x hx => ih hσ x hx hσ.target)
  | @eliminate n m Γ Δ σ ι F s is hΓ' hF w hi _ ih =>
    have hr : ReflectsInputs E Δ (F.subst σ) :=
      ⟨fun i {_ _ _} hτ xs hx => ih i hτ xs hx hτ.target⟩
    exact Reflects.ofEliminator (F := F.subst σ) (s := s) (is := is)
      hE hΓ (hF.computable hE hΓ' w hr) hi (hF.reflected hE hΓ' w hr s is hi)

theorem InputSections.reflects (hE : EnvWF E) (h : InputSections E Γ F) :
    ReflectsInputs E Γ F :=
  ⟨fun i {_ _ _} hσ xs hx => (h.input i hσ xs hx).reflects hE hσ.target⟩

theorem Section.atomic {u : Level ℓ} {y : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : Section E Γ a)
    (hn : E[Γ] ⊢ A ⇓ y : .sort u) (hy : Atomic u y)
    (he : E[Γ] ⊢ A ≡ a.type typ) (hx : E[Γ] ⊩ x : a.type) :
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x := by
  have ⟨v, ht⟩ : ∃ v, E[Γ] ⊩ a.type : .sort v := by
    have .intro hr _ := hx
    exact ⟨_, .universe hr⟩
  have ⟨z, hz⟩ := ht.reify hE hΓ
  have eu := he.level_eq hE hΓ hn.typed ht.typed
  have ey := hn.eq_of_defeq hE hΓ (he.sortEq hE hΓ hn.typed) hz
  subst z
  by_cases hu : u = .zero
  · rw [← eu, hu] at ht
    exact (h.reflects hE hΓ).apply _ hx (.proof ht)
  cases h with
  | computed hc => exact hc _ hx
  | pi =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv hz
    cases hy
    exact (hu rfl).elim
  | eliminate =>
    obtain ⟨_, _, _, _, rfl⟩ := hz.ind_inv
    cases hy
    exact (hu rfl).elim

end Metalean.Normalisation
