/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Block
public import Metalean.Injectivity.Telescope

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

theorem Judgment.id (hΓ : E[Γ] ⊢ ok) (v : Var m) :
    Judgment E Δ Γ (Subst.id v) (Subst.id v) ((Γ.get v).subst Subst.id) := by
  have ⟨_, ht⟩ := hΓ.get v
  rw [Expr.subst_id]
  exact .var ht

theorem Judgment.inputs_wkN {Ξ : Ctx ζ ℓ m (m + k)} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (i : Fin ι.nnestables) :
    let b₁ := a₁.subst (Subst.wkN k)
    let b₂ := a₂.subst (Subst.wkN k)
    Judgment E Δ ((Γ ++ Ξ) ++ (E.get a₁.head).block.inputTele a₁.levels b₁.params i)
      (b₁.inputs i) (b₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) := by
  intro b₁ b₂
  have hΘ := (hE.entryWF a₁.head).block.inputTele i hp
  have h := (ha i).substitution (hΘ.appendCtxWF hΓ) (Judgment.liftN hΘ (Judgment.var_wkN hΓ Ξ))
  simpa [b₁, b₂, IndArgs.subst] using h

theorem Judgment.input_apply (hΓ : E[Γ] ⊢ ok) {i : Fin ι.nnestables}
    {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) m}
    (h : TeleJudgment E Δ Γ ((E.get a₁.head).block.inputTele a₁.levels a₁.params i))
    (ha : Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hx : ∀ j, Judgment E Δ Γ (xs₁ j) (xs₂ j)
      ((E.get a₁.head).block.inputType a₁.levels a₁.params i xs₁ j)) :
    Judgment E Δ Γ ((a₁.inputs i).subst (Fin.append Subst.id xs₁))
      ((a₂.inputs i).subst (Fin.append Subst.id xs₂))
      (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) := by
  let Ξ := (E.get a₁.head).block.inputTele a₁.levels a₁.params i
  let ψ₁ : Subst ζ ℓ (m + ι.arity i) m := Fin.append Subst.id xs₁
  let ψ₂ : Subst ζ ℓ (m + ι.arity i) m := Fin.append Subst.id xs₂
  have hΓ' := h.wf.appendCtxWF hΓ
  have hx' (j : Fin (ι.arity i)) :
      Judgment E Δ Γ (xs₁ j) (xs₂ j)
        ((Ξ.entry (by omega) (by omega)).subst
          (Fin.append Subst.id fun q : Fin j.val => xs₁ (q.castLE j.isLt.le))) := by
    simpa [Ξ] using hx j
  have hj (v : Var (m + ι.arity i)) :
      Judgment E Δ Γ (ψ₁ v) (ψ₂ v) (((Γ ++ Ξ).get v).subst ψ₁) :=
    Judgment.extendFamily (Judgment.id hΓ) hx' v
  have he : E[Γ] ⊢ ψ₁ ≡ ψ₂ ⊣ Γ ++ Ξ := fun v => (hj v).eq
  have hleft := ha.left.substitution hΓ' fun v => (hj v).left
  refine ⟨ha.eq.substitution_congr hΓ' he, fun {σ τ ρ} w => ?_, hleft.fixed⟩
  have v := w.left.comp hΓ' fun i => (hj i).left
  have e := SubstEq.comp w.left.source he w.eq
  rw [eval_subst, eval_subst, ← funext fun i => (hj i).agrees w]
  simp only [ψ₁, ψ₂, Subst.append_comp, Subst.id_comp,
    Fin.append_comp _ _ (fun e => eval E Δ e σ ρ), eval_id] at v e ⊢
  exact ha.agrees (h.related v e (by simpa using w))

end Metalean
