/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization

public section

universe u

namespace Metalean

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m k : Nat} {ν : Param ℓ → Nat}
  {ε : SemEnv.{u} ζ ℓ} {ε₁ : SemEnv.{u} ζ₁ ℓ} {ε₂ : SemEnv.{u} ζ₂ ℓ}
  {Γ : Ctx ζ ℓ 0 n} {γ : Slots.{u} n} {Δ : Ctx ζ ℓ n (n + k)} {xs : Slots.{u} k}

theorem SemCtx.map (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    {Γ : Ctx ζ₁ ℓ 0 n} :
    ε₂[ν] ⊨ γ : Γ.map pre ↔ ε₁[ν] ⊨ γ : Γ := by
  unfold SemCtx Domains.Fits
  simp [← Ctx.entry_map, Expr.denote_map pre hmap]

theorem Ctx.domains_map (pre : Sigs.Prefix ζ₁ ζ₂) (hmap : SemEnv.Agrees pre ε₁ ε₂)
    (Γ : Ctx ζ₁ ℓ 0 n) (Δ : Ctx ζ₁ ℓ n (n + k)) :
    Ctx.domains ε₂ ν (Γ.map pre) (Δ.map pre) γ = Ctx.domains ε₁ ν Γ Δ γ := by
  funext i ys
  have h : (ε₂[ν] ⊨ γ : Γ.map pre) ↔ ε₁[ν] ⊨ γ : Γ := SemCtx.map pre hmap
  by_cases hγ : ε₁[ν] ⊨ γ : Γ
  · simp [Ctx.domains, hγ, h.mpr hγ, Ctx.proj_eq_entry, ← Ctx.entry_map, Expr.denote_map pre hmap]
  · simp [Ctx.domains, hγ, mt h.mp hγ]

theorem SemCtx.substN {Ξ : Ctx ζ ℓ 0 m} {δ : Slots.{u} m}
    (σ : Subst ζ ℓ n m) (hσ : (ε[ν; δ]⟦σ ·⟧) = γ)
    (hγ : ε[ν] ⊨ γ : Γ) (hδ : ε[ν] ⊨ δ : Ξ)
    (hxs : (Ctx.domains ε ν Γ Δ γ).Fits xs) :
    ε[ν] ⊨ Fin.append δ xs : (Ξ ++ Δ.substN σ k) := by
  apply hδ.append
  intro i
  have h := hxs i
  simp only [Ctx.domains, ite_eq_left hγ] at h
  simp only [Ctx.domains, ite_eq_left hδ]
  rw [Ctx.proj_eq_entry, Ctx.entry_substN σ k Δ i.val (by omega) (by omega) (by omega) (by omega),
    Expr.denote_substLiftN_append, hσ, ← Ctx.proj_eq_entry i Δ]
  exact h

variable {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Subst ζ ℓ ι.nparams n}

theorem SemCtx.params (hp : ∀ p, ε[ν; γ]⟦ps p⟧ ∈ ε[ν; γ]⟦I.paramType ls ps p⟧) :
    ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls} := by
  intro p
  have h := hp p
  rw [Inductive.paramType, Expr.denote_subst, Ctx.entry_instL] at h
  exact h

theorem SemCtx.input {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) n}
    (hp : ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls})
    (hx : ∀ j, ε[ν; γ]⟦xs j⟧ ∈ ε[ν; γ]⟦I.inputType ls ps i xs j⟧) :
    (Ctx.domains ε ν I.params{ls} (I.inputs i){ls} (ε[ν; γ]⟦ps ·⟧)).Fits (ε[ν; γ]⟦xs ·⟧) := by
  intro j
  simp only [Ctx.domains, ite_eq_left hp]
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry j (I.inputs i)]
  have h := hx j
  rw [Inductive.inputType, Expr.denote_subst, Fin.append_comp] at h
  exact h

theorem SemCtx.ordinary {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {C : Ctor ζ ι s c}
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    (hp : ε[ν] ⊨ (ε[ν; γ]⟦ps ·⟧) : I.params{ls})
    (hf : ∀ f, ε[ν; γ]⟦fs f⟧ ∈ ε[ν; γ]⟦C.ordinaryFieldExpr ls ps fs f⟧) :
    (Ctx.domains ε ν I.params{ls} C.ordinaryTele{ls} (ε[ν; γ]⟦ps ·⟧)).Fits (ε[ν; γ]⟦fs ·⟧) := by
  intro f
  simp only [Ctx.domains, ite_eq_left hp]
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries]
  have h := hf f
  rw [Ctor.ordinaryFieldExpr, Ctor.fieldType, Expr.denote_subst, Fin.append_comp] at h
  exact h

end Metalean
