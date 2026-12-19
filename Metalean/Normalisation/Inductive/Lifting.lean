/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Constructor

import Metalean.Normalisation.Inductive.Motive
import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {t f : Expr ζ ℓ n} {u v : Level ℓ} {b : Lifting ζ ℓ (n + 1)}

structure ValidPredicate (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) (a : Lifting ζ ℓ n) : Prop where
  type : E[Γ] ⊨ a.type : .sort u
  predicate : E[Γ.snoc a.type] ⊨ a.predicate : .sort a.level

theorem ValidPredicate.pi (hE : EnvWF E) (ht : E[Γ] ⊨ t : .sort u)
    (h : ValidPredicate E (Γ.snoc t) v b) :
    ValidPredicate E Γ (.imax u v) (.pi t u b) := by
  let T := Expr.forallE t b.type
  let Ω := Γ.snoc T
  let Ξ := Ω.snoc (t.subst Subst.wk)
  let x : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  let y : Expr ζ ℓ (n + 2) := .var (Fin.last (n + 1))
  have hσ : ValidSubst E Γ Ω Subst.wk := .wkN (Θ := .snoc .nil T)
  have hτ : ValidSubst E Ω Ξ Subst.wk := .wkN (Θ := .snoc .nil (t.subst Subst.wk))
  have hx : E[Ω] ⊨ x : T.subst Subst.wk := by
    simpa [Expr.subst_wk, Ω, x] using Valid.var (E := E) (Γ := Ω) (Fin.last n)
  have hy : E[Ξ] ⊨ y : (t.subst Subst.wk).subst Subst.wk := by
    simpa [Expr.subst_wk, Ξ, y] using Valid.var (E := E) (Γ := Ξ) (Fin.last (n + 1))
  have hB := (h.type.substitution (hσ.lift t)).substitution (hτ.lift (t.subst Subst.wk))
  have hz : E[Ξ] ⊨ x.applyBound 1 : b.type.subst Subst.wk.lift := by
    have ha := Valid.app hE ((ht.substitution hσ).substitution hτ) hB (hx.substitution hτ) hy
    rw [Expr.inst_subst_lift, Subst.extend_wk, Expr.subst_id] at ha
    simpa [Expr.applyBound, Expr.subst_wk] using ha
  have hψ : ValidSubst E ((Γ.snoc t).snoc b.type) Ξ (Subst.wk.lift.extend (x.applyBound 1)) := by
    refine ⟨fun {p Ξ' ρ} w => ?_⟩
    have he : (Subst.wk.lift.extend (x.applyBound 1)).comp ρ =
        (Subst.wk.lift.comp ρ).extend ((x.applyBound 1).subst ρ) :=
      Fin.comp_snoc (Expr.subst ρ) Subst.wk.lift (x.applyBound 1)
    rw [he]
    exact ((hσ.lift t).comp w).snoc (by simpa using hz.subst w)
  refine ⟨ht.forallE hE h.type, ?_⟩
  simpa [Lifting.pi, Expr.subst_wk] using
    (ht.substitution hσ).forallE hE (h.predicate.substitution hψ)

theorem Computable.piValue (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ t : .sort u)
    (h : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ x, E[Δ] ⊩ x : t.subst σ →
      let a := b.subst (σ.extend x)
      let y := (f.subst σ).app x
      E[Δ] ⊩ a.predicate.inst y : .sort b.level ∧ E[Δ] ⊩ a.value.inst y : a.predicate.inst y) :
    E[Γ] ⊩ (Lifting.pi t u b).predicate.inst f : .sort (Lifting.pi t u b).level ∧
    E[Γ] ⊩ (Lifting.pi t u b).value.inst f : (Lifting.pi t u b).predicate.inst f := by
  let ψ : Subst ζ ℓ (n + 2) (n + 2) := Subst.wk.lift.extend ((Expr.var (Fin.last n)).applyBound 1)
  let P := (b.predicate.subst ψ).subst (Subst.id.extend f).lift
  let V := (b.value.subst ψ).subst (Subst.id.extend f).lift
  have hp := Computable.lam (B := P) (e := V) hE hΓ ht (fun {_ _ σ} hσ x hx => by
    have hρ : (Subst.id.extend f).comp σ = σ.extend (f.subst σ) :=
      Fin.comp_snoc (Expr.subst σ) Subst.id f
    have he : (ψ.comp (Subst.id.extend f).lift).comp (σ.extend x) =
        (σ.extend x).extend ((f.subst σ).app x) := by
      rw [Subst.comp_assoc, Subst.lift_comp_extend, hρ]
      funext i
      cases i using Fin.lastCases with
      | last => simp [ψ, Subst.comp, Expr.applyBound, Expr.subst]
      | cast i =>
        have e := congrFun (Subst.lift_comp_extend Subst.wk (σ.extend (f.subst σ)) x) i
        rw [Subst.wk_comp_extend] at e
        simpa [ψ, Subst.comp] using e
    simpa [P, V, he, Lifting.subst, Expr.inst_subst_lift] using h hσ x hx)
  simpa [Lifting.pi, Expr.inst, Expr.subst, Expr.wk_subst_extend, P, V, ψ] using hp

end Metalean.Normalisation
