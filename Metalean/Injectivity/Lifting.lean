/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Approximation
public import Metalean.Injectivity.Input

import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k p : Nat} {Δ : Ctx ζ ℓ 0 n} {r : Evaluation ζ ℓ n}
  {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {a b : Expr ζ ℓ m} {u v : Level ℓ}

theorem Approximates.subst {ψ : Subst ζ ℓ m p}
    (h : Approximates E Δ r Γ a b) (hΓ : E[Γ] ⊢ ok)
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ψ i) ((Γ.get i).subst ψ)) :
    Approximates E Δ r Θ (a.subst ψ) (b.subst ψ) :=
  h.substitution (fun w => funext fun i => (j i).agrees w) fun w => w.comp hΓ j

theorem Approximates.pi {t₁ t₂ : Expr ζ ℓ m} {b₁ b₂ : Lifting ζ ℓ (m + 1)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ) (hΓ : E[Γ] ⊢ ok)
    (ht : Judgment E Δ Γ t₁ t₂ (.sort u))
    (hB : Judgment E Δ (Γ.snoc t₁) b₁.type b₁.type (.sort v))
    (hb : Approximates E Δ r ((Γ.snoc t₁).snoc b₁.type) b₁.value b₂.value) :
    Approximates E Δ r (Γ.snoc (.forallE t₁ b₁.type))
      (Lifting.pi t₁ u b₁).value (Lifting.pi t₂ u b₂).value := by
  let T : Expr ζ ℓ m := .forallE t₁ b₁.type
  let A := t₁.wk
  let B := b₁.type.subst Subst.wk.lift
  let Ω := Γ.snoc T
  let Ξ := Ω.snoc A
  let x : Expr ζ ℓ (m + 1) := .var (Fin.last m)
  let y : Expr ζ ℓ (m + 2) := .var (Fin.last (m + 1))
  let ψ := Subst.wk.lift.extend (x.applyBound 1)
  have hforall {k : Nat} (t : Expr ζ ℓ k) (C : Expr ζ ℓ (k + 1)) :
      (Expr.forallE t C).wk = .forallE t.wk (C.subst Subst.wk.lift) := by
    rw [← Expr.subst_wk (.forallE t C), Expr.subst, Expr.subst_wk]
  have hlift {k : Nat} {Γ₀ : Ctx ζ ℓ 0 k} (hΓ₀ : E[Γ₀] ⊢ ok) (s t : Expr ζ ℓ k)
      (ht : E[Γ₀] ⊢ t : .sort u) (i : Var (k + 1)) :
      Judgment E Δ ((Γ₀.snoc s).snoc t.wk) (Subst.wk.lift i) (Subst.wk.lift i)
        (((Γ₀.snoc t).get i).subst Subst.wk.lift) := by
    have ht' : TeleWF E (fun _ => True) Γ₀ (.snoc .nil t) := .snoc .nil ⟨u, trivial, ht⟩
    simpa [Ctx.substN, Subst.liftN, ← Expr.subst_wk] using!
      Judgment.liftN ht' (Judgment.var_wkN hΓ₀ (.snoc .nil s)) i
  have hΓt : E[Γ.snoc t₁] ⊢ ok := .snoc hΓ ⟨_, ht.eq.left⟩
  have hΩ : E[Ω] ⊢ ok := .snoc hΓ ⟨_, .forallEDF ht.eq.left hB.eq hB.eq⟩
  have ht' : Judgment E Δ Ω A t₂.wk (.sort u) := ht.wkN (Ξ := .snoc .nil T)
  have hΞ : E[Ξ] ⊢ ok := .snoc hΩ ⟨_, ht'.eq.left⟩
  have hB' : Judgment E Δ Ξ B B (.sort v) :=
    hB.substitution hΓt (hlift hΓ T t₁ ht.eq.left)
  have hB'' : Judgment E Δ (Ξ.snoc A.wk) (B.subst Subst.wk.lift) (B.subst Subst.wk.lift) (.sort v) :=
    hB'.substitution hΞ (hlift hΩ A A ht'.eq.left)
  have hx : Judgment E Δ Ω x x (.forallE A B) := by
    simpa [Ω, T, A, B, x, hforall] using! Judgment.id (Δ := Δ) hΩ (Fin.last m)
  have hx' : Judgment E Δ Ξ x.wk x.wk (.forallE A.wk (B.subst Subst.wk.lift)) := by
    rw [← hforall]
    exact hx.wkN (Ξ := .snoc .nil A)
  have hy : Judgment E Δ Ξ y y A.wk := by
    simpa [Ξ, y] using! Judgment.id (Δ := Δ) hΞ (Fin.last (m + 1))
  have hi : (B.subst Subst.wk.lift).inst y = B := by
    rw [← Subst.wkFrom_eq_lift_wk, ← Expr.wkFrom_eq_subst]
    exact Expr.inst_wkFrom_last B
  have hz : Judgment E Δ Ξ (x.applyBound 1) (x.applyBound 1) B := by
    rw [← hi]
    exact Judgment.application (ht'.left.wkN (Ξ := .snoc .nil A)) hB'' hx' hy
      (hi.symm ▸ hB'.eq)
  have hψ (i : Var (m + 2)) : Judgment E Δ Ξ (ψ i) (ψ i)
      ((((Γ.snoc t₁).snoc b₁.type).get i).subst ψ) := by
    cases i using Fin.lastCases with
    | last => simpa [ψ, B, Expr.wk_subst_extend] using hz
    | cast i => simpa [ψ, Ξ, Ω, A, Expr.wk_subst_extend] using hlift hΓ T t₁ ht.eq.left i
  exact Approximates.lambda hr he ht' (hb.subst (.snoc hΓt ⟨_, hB.eq⟩) hψ)

theorem Approximates.input {Ξ : Ctx ζ ℓ m (m + k)} {xs₁ xs₂ : Subst ζ ℓ k m}
    {A : Expr ζ ℓ (m + k)} {b₁ b₂ : Expr ζ ℓ (m + k + 1)}
    (hΓ : E[Γ] ⊢ ok) (hΞ : TeleJudgment E Δ Γ Ξ)
    (hA : Judgment E Δ (Γ ++ Ξ) A A (.sort u))
    (hb : Approximates E Δ r ((Γ ++ Ξ).snoc A) b₁ b₂)
    (hx : ∀ i, Judgment E Δ Γ (xs₁ i) (xs₂ i)
      ((Ξ.entry (by omega) (by omega)).subst
        (Fin.append Subst.id fun q : Fin i.val => xs₁ (q.castLE i.isLt.le)))) :
    Approximates E Δ r (Γ.snoc (A.subst (Fin.append Subst.id xs₁)))
      (b₁.subst (Subst.lift (Fin.append Subst.id xs₁)))
      (b₂.subst (Subst.lift (Fin.append Subst.id xs₂))) := by
  let ψ₁ := Subst.lift (Fin.append Subst.id xs₁)
  let ψ₂ := Subst.lift (Fin.append Subst.id xs₂)
  let B := A.subst (Fin.append Subst.id xs₁)
  have j (i) : Judgment E Δ (Γ.snoc B) (ψ₁ i) (ψ₂ i) ((((Γ ++ Ξ).snoc A).get i).subst ψ₁) :=
    Judgment.liftN (.snoc .nil ⟨_, trivial, hA.eq⟩) (Judgment.extendFamily (Judgment.id hΓ) hx) i
  have h : TeleJudgment E Δ Γ (Ξ.snoc A) := .snoc hΞ ⟨_, hA⟩
  have hw := h.wf.appendCtxWF hΓ
  apply hb.substitution fun w => funext fun i => (j i).agrees w
  intro σ τ ρ w
  have hv := w.left.comp hw fun i => (j i).left
  have he := SubstEq.comp w.left.source (fun i => (j i).eq) w.eq
  apply h.related hv he
  simpa [ψ₁, ψ₂, Subst.lift_append, Subst.comp, Subst.wk, eval_eq E Δ (.var _),
    evaluate, Fin.init] using! w.wk_comp

theorem Approximates.sections_wkN {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι}
    {Ξ : Ctx ζ ℓ m (m + k)} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels})
    (hs : ∀ i, Approximates E Δ r
      ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
      (F₁.sections i) (F₂.sections i)) (i : Fin ι.nnestables) :
    let G₁ := F₁.subst (Subst.wkN k)
    let G₂ := F₂.subst (Subst.wkN k)
    Approximates E Δ r
      (((Γ ++ Ξ) ++ (E.get G₁.args.head).block.inputTele G₁.args.levels G₁.args.params i).snoc
        (G₁.args.inputs i))
      (G₁.sections i) (G₂.sections i) := by
  let I := (E.get F₁.args.head).block
  let Φ := (I.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i)
  have hΦ : TeleWF E (fun _ => True) Γ Φ :=
    .snoc ((hE.entryWF F₁.args.head).block.inputTele i hp) ⟨_, trivial, ha i⟩
  have h := (hs i).subst (hΦ.appendCtxWF hΓ)
    (Judgment.liftN (k := ι.arity i + 1) hΦ (Judgment.var_wkN hΓ Ξ))
  simpa [Φ, I, Ctx.substN, Subst.liftN, Eliminator.subst, IndArgs.subst] using h

end Metalean
