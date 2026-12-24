/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat}

/-- The carriers are equal and the predicates agree at a common level over the first carrier. -/
structure PredicateEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ)
    (a₁ a₂ : Lifting ζ ℓ n) : Prop where
  type : E[Γ] ⊢ a₁.type ≡ a₂.type : .sort u
  level : a₁.level = a₂.level
  predicate : E[Γ.snoc a₁.type] ⊢ a₁.predicate ≡ a₂.predicate : .sort a₁.level

/-- The predicates agree and their sections are definitionally equal at the first predicate. -/
structure LiftingEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ)
    (a₁ a₂ : Lifting ζ ℓ n) : Prop extends PredicateEq E Γ u a₁ a₂ where
  value : E[Γ.snoc a₁.type] ⊢ a₁.value ≡ a₂.value : a₁.predicate

variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {m k : Nat}
  {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ n m} {u : Level ℓ} {a₁ a₂ : Lifting ζ ℓ n}

theorem PredicateEq.left (h : PredicateEq E Γ u a₁ a₂) : PredicateEq E Γ u a₁ a₁ :=
  ⟨h.type.left, rfl, h.predicate.left⟩

theorem PredicateEq.subst_renames (hσ : Subst.Renames Γ Δ σ₁) :
    PredicateEq E Γ u a₁ a₂ →
    PredicateEq E Δ u (a₁.subst σ₁) (a₂.subst σ₁) := by
  intro h
  exact ⟨h.type.subst_renames hσ, h.level, h.predicate.subst_renames hσ.lift⟩

theorem PredicateEq.substitution_congr (hΓ : E[Γ] ⊢ ok) :
    PredicateEq E Γ u a₁ a₂ →
    E[Δ] ⊢ σ₁ ≡ σ₂ ⊣ Γ →
    PredicateEq E Δ u (a₁.subst σ₁) (a₂.subst σ₂) := by
  intro h hσ
  exact ⟨h.type.substitution_congr (.ofEq hΓ hσ), h.level,
    h.predicate.substitution_congr (.ofEq (hΓ.snoc ⟨_, h.type.left⟩) (hσ.lift ⟨_, h.type.left⟩))⟩

theorem LiftingEq.substitution_congr (hΓ : E[Γ] ⊢ ok) :
    LiftingEq E Γ u a₁ a₂ →
    E[Δ] ⊢ σ₁ ≡ σ₂ ⊣ Γ →
    LiftingEq E Δ u (a₁.subst σ₁) (a₂.subst σ₂) := by
  intro h hσ
  exact ⟨h.toPredicateEq.substitution_congr hΓ hσ,
    h.value.substitution_congr (.ofEq (hΓ.snoc ⟨_, h.type.left⟩) (hσ.lift ⟨_, h.type.left⟩))⟩

private theorem Lifting.pi_substWF {t : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)}
    {u v : Level ℓ} (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ t : .sort u →
    E[Γ.snoc t] ⊢ b : .sort v →
    E[(Γ.snoc (.forallE t b)).snoc t.wk] ⊢
      Subst.wk.lift.extend ((Expr.var (Fin.last n)).applyBound 1) ⊣ (Γ.snoc t).snoc b := by
  intro ht hb
  let T : Expr ζ ℓ n := .forallE t b
  have hΓT : E[Γ.snoc T] ⊢ ok := hΓ.snoc ⟨_, .forallEDF ht hb hb⟩
  have hw := ht.wk T
  have hσ : E[(Γ.snoc T).snoc t.wk] ⊢ Subst.wk.lift ⊣ Γ.snoc t := by
    rw [← Expr.subst_wk]
    exact SubstEq.lift ⟨u, ht⟩ (SubstWF.wk T hΓ)
  let x : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  have hx : E[(Γ.snoc T).snoc t.wk] ⊢ x.applyBound 1 : b.subst Subst.wk.lift := by
    apply Ctx.pi_applyBound (Δ := .snoc .nil t.wk) (hΓT.snoc ⟨_, hw⟩)
    have hf : E[Γ.snoc T] ⊢ x : T.wk := hΓT.varLast
    simpa [T, Expr.wk, Expr.wkFrom_eq_subst n b, Subst.wkFrom_eq_lift_wk] using hf
  exact SubstEq.extend hx hσ

theorem PredicateEq.pi {t₁ t₂ : Expr ζ ℓ n} {u v : Level ℓ}
    {b₁ b₂ : Lifting ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u →
    PredicateEq E (Γ.snoc t₁) v b₁ b₂ →
    PredicateEq E Γ (.imax u v) (.pi t₁ u b₁) (.pi t₂ u b₂) := by
  intro ht hb
  have hw := ht.wk (.forallE t₁ b₁.type)
  have hp := hb.predicate.substitution (Lifting.pi_substWF hΓ ht.left hb.type.left)
  exact ⟨.forallEDF ht hb.type (ht.snocConv hb.type), congrArg (Level.imax u) hb.level,
    .forallEDF hw hp (hw.snocConv hp)⟩

theorem LiftingEq.pi {t₁ t₂ : Expr ζ ℓ n} {u v : Level ℓ}
    {b₁ b₂ : Lifting ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok) :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u →
    LiftingEq E (Γ.snoc t₁) v b₁ b₂ →
    LiftingEq E Γ (.imax u v) (.pi t₁ u b₁) (.pi t₂ u b₂) := by
  intro ht hb
  have hw := ht.wk (.forallE t₁ b₁.type)
  have hσ := Lifting.pi_substWF hΓ ht.left hb.type.left
  have hp := hb.predicate.left.substitution hσ
  have hv := hb.value.substitution hσ
  exact ⟨PredicateEq.pi hΓ ht hb.toPredicateEq, .lamDF hw hp (hw.snocConv hp) hv (hw.snocConv hv)⟩

theorem Defeq.wkN_lift {Δ : Ctx ζ ℓ n (n + k)} {t : Expr ζ ℓ n}
    {e₁ e₂ T : Expr ζ ℓ (n + 1)} :
    E[Γ.snoc t] ⊢ e₁ ≡ e₂ : T →
    E[(Γ ++ Δ).snoc (t.subst (Subst.wkN k))] ⊢
      e₁.subst (Subst.wkN k).lift ≡ e₂.subst (Subst.wkN k).lift : T.subst (Subst.wkN k).lift :=
  Defeq.subst_renames (Subst.renames_wkN Δ).lift

theorem Lifting.tele_congr {as₁ as₂ : Fin k → Lifting ζ ℓ n} {us : Fin k → Level ℓ} :
    (∀ j, PredicateEq E Γ (us j) (as₁ j) (as₂ j)) →
    TeleEq E Γ (tele as₁) (tele as₂) := by
  intro has
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ha := has (Fin.last k)
    have ht := ha.type.wkN (Δ := tele fun j : Fin k => as₁ j.castSucc)
    rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Expr.wkN_sort] at ht
    have hp := ha.predicate.wkN_lift (Δ := tele fun j : Fin k => as₁ j.castSucc)
    exact .snoc (.snoc (ih fun j => has j.castSucc) ⟨_, ht⟩) ⟨_, hp⟩

end Metalean
