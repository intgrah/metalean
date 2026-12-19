/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Approximation
public import Metalean.Injectivity.Field

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {r : Evaluation ζ ℓ n}

theorem Context.approximates_lam {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ : Expr ζ ℓ (m + k)}
    (h : Context E Δ (Θ ++ Ξ)) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hp : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hb : Approximates E Δ r (Γ ++ Ξ.substN ψ₁ k) b₁ b₂) :
    Approximates E Δ r Γ ((Ξ.substN ψ₁ k).lam b₁) ((Ξ.substN ψ₂ k).lam b₂) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ t ih =>
    have .snoc h ⟨_, ht⟩ := h
    have hw : TeleWF E (fun _ => True) Θ Ξ := by
      simpa using (Context.wf h).teleWF.of_append.2
    have jt := ht.substitution_congr h (Judgment.liftN hw hp)
    exact ih h (Approximates.lambda hr he jt hb)

theorem Approximates.lam_ofTypes {ts₁ ts₂ : Subst ζ ℓ k m} {b₁ b₂ : Expr ζ ℓ (m + k)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (ht : ∀ i, ∃ u, Judgment E Δ Γ (ts₁ i) (ts₂ i) (.sort u))
    (hb : Approximates E Δ r (Γ ++ Ctx.ofTypes ts₁) b₁ b₂) :
    Approximates E Δ r Γ ((Ctx.ofTypes ts₁).lam b₁) ((Ctx.ofTypes ts₂).lam b₂) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have ⟨u, h⟩ := ht (Fin.last k)
    have hw : Judgment E Δ (Γ ++ Ctx.ofTypes fun i : Fin k => ts₁ i.castSucc)
        ((ts₁ (Fin.last k)).wkN k) ((ts₂ (Fin.last k)).wkN k) (.sort u) := by
      simpa using h.wkN (Ξ := Ctx.ofTypes fun i : Fin k => ts₁ i.castSucc)
    exact ih (fun i => ht i.castSucc) (Approximates.lambda hr he hw hb)

theorem Approximates.fieldLam (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {c : Fin (ι.nctors s)} {b₁ b₂ : Expr ζ ℓ (m + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (hΓ : E[Γ] ⊢ ok)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hb : Approximates E Δ r (Γ ++ ((E.get a₁.head).block.ctors s c).fieldTele a₁) b₁ b₂) :
    Approximates E Δ r Γ ((((E.get a₁.head).block.ctors s c).fieldTele a₁).lam b₁)
      ((((E.get a₂.head).block.ctors s c).fieldTele a₂).lam b₂) := by
  let I := (E.get a₁.head).block
  rw [IndArgs.fieldTele_eq, ← Tele.append_assoc] at hb
  have hb₁ := Approximates.lam_ofTypes hr he
    (fun f => ⟨_, j.recField hE hΓ hη hl hp ha c f⟩) hb
  have ⟨_, _, _, _, jo, _, _⟩ := j
  have h := jo a₁.levels s c
  rw [Ctx.instL_append] at h
  have hp₀ := (I.forall_paramSubst a₁.levels (Judgment E Δ Γ)).mpr hp
  have heq := h.approximates_lam hr he hp₀ hb₁
  rw [IndArgs.fieldTele_eq, IndArgs.fieldTele_eq, ← hη, ← hl]
  simpa [Ctx.lam, Tele.foldr_append, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] using heq

theorem Judgment.boundFields {a : IndArgs ζ ℓ m ι}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) :
    let C := (E.get a.head).block.ctors s c
    let χ := ι.ctors s c
    let b := (a.subst (Subst.wkN χ.nfields)).subst (Subst.wkN χ.nrecFields)
    (∀ f, Judgment E Δ (Γ ++ C.fieldTele a) (χ.fieldOrdinary f) (χ.fieldOrdinary f)
      (C.ordinaryFieldExpr b.levels b.params χ.fieldOrdinary f)) ∧
    (∀ j, Judgment E Δ (Γ ++ C.fieldTele a) (χ.fieldRecursive j) (χ.fieldRecursive j)
      (C.recursiveFieldExpr b χ.fieldOrdinary j)) := by
  intro C χ b
  have hc := (hE.entryWF a.head).block.ctors s c
  have hw := (hc.fieldTele hE hΓ hp ha).appendCtxWF hΓ
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hw ⊢
  constructor
  · intro f
    have hv := Judgment.id (Δ := Δ) hw ((f.natAdd m).castAdd χ.nrecFields)
    rw [Expr.subst_id, Ctx.get_append, Ctor.ordinaryFieldTele_get, Expr.wkN_eq_subst,
      Ctor.ordinaryFieldExpr_subst] at hv
    exact hv
  · intro j
    have hv := Judgment.id (Δ := Δ) hw (j.natAdd (m + χ.nfields))
    rw [Expr.subst_id, Ctor.recursiveFieldTeleAux, Ctx.get_append_ofTypes,
      Expr.wkN_eq_subst, Ctor.recursiveFieldExpr_subst] at hv
    exact hv

end Metalean
