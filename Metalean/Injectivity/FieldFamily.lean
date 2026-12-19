/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Input
public import Metalean.Injectivity.Approximation

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

theorem Context.lam_congr {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ B : Expr ζ ℓ (m + k)}
    (h : Context E Δ (Θ ++ Ξ))
    (hp : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hb : Judgment E Δ (Γ ++ Ξ.substN ψ₁ k) b₁ b₂ B) :
    Judgment E Δ Γ ((Ξ.substN ψ₁ k).lam b₁) ((Ξ.substN ψ₂ k).lam b₂)
      ((Ξ.substN ψ₁ k).pi B) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ t ih =>
    have .snoc h ⟨u, ht⟩ := h
    have hw : TeleWF E (fun _ => True) Θ Ξ := by
      simpa using (Context.wf h).teleWF.of_append.2
    have jt := ht.substitution_congr h (Judgment.liftN hw hp)
    have ⟨_, hB⟩ := hb.eq.regular
    exact ih h (jt.lambda hB (jt.eq.snocConv hB) hb (jt.eq.snocConv hb.eq))

theorem Context.approximates_lam {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ : Expr ζ ℓ (m + k)} {r : Evaluation ζ ℓ n}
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

theorem Approximates.input_apply {i : Fin ι.nnestables} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) m}
    {r : Evaluation ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (h : TeleJudgment E Δ Γ ((E.get a₁.head).block.inputTele a₁.levels a₁.params i))
    (ha : Approximates E Δ r (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i))
    (hx : ∀ j, Judgment E Δ Γ (xs₁ j) (xs₂ j)
      ((E.get a₁.head).block.inputType a₁.levels a₁.params i xs₁ j)) :
    Approximates E Δ r Γ ((a₁.inputs i).subst (Fin.append Subst.id xs₁))
      ((a₂.inputs i).subst (Fin.append Subst.id xs₂)) := by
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
  apply ha.substitution (fun w => funext fun i => (hj i).agrees w)
  intro σ τ ρ w
  have v := w.left.comp hΓ' fun i => (hj i).left
  have e := SubstEq.comp w.left.source he w.eq
  simp only [ψ₁, ψ₂, Subst.append_comp, Subst.id_comp,
    Fin.append_comp _ _ (fun e => eval E Δ e σ ρ), eval_id] at v e ⊢
  exact h.related v e (by simpa using w)

theorem Block.fieldFamily_agrees (d : Block E Δ (E.get a₁.head).block)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields)
    {u : Level ℓ}
    (hb : Judgment E Δ (Γ ++ ((E.get a₁.head).block.ctors s c).ordinaryFieldTele a₁.levels a₁.params)
      ((a₁.recField E s c j).type (a₁.subst (Subst.wkN _)))
      ((a₂.recField E s c j).type (a₂.subst (Subst.wkN _))) (.sort u))
    {σ τ ρ} (w : Related E Δ Γ σ τ ρ) :
    eval E Δ (fieldFamily E a₁ s c j) σ ρ = eval E Δ (fieldFamily E a₂ s c j) τ ρ := by
  have ⟨_, _, _, _, ho, _, _⟩ := d
  have h := ho a₁.levels s c
  rw [Ctx.instL_append] at h
  have e := h.lam_congr (((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp) hb
  simp only [fieldFamily, ← hη, ← hl]
  exact e.agrees w

variable {b : IndArgs ζ ℓ m ι}
    {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
    {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {σ ρ}
    (w : Admissible E Δ Γ σ ρ)
    (h : TeleJudgment E Δ Γ (((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs i))
    (ef : ∀ i, E[Δ] ⊢ (fs i).subst σ ≡ ts i :
      ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels (b.params.comp σ) (fs.comp σ) i)

include w h hf ef

theorem Admissible.ordinaryFields :
    Related E Δ (Γ ++ ((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params)
      (Fin.append σ (fs.comp σ)) (Fin.append σ ts) (Fin.append ρ fun i => eval E Δ (fs i) σ ρ) := by
  apply h.related
  · have hv := w.comp (ψ := Fin.append Subst.id fs) (h.wf.appendCtxWF w.source)
      (Judgment.extendFamily (Judgment.id w.source) fun i => by simpa using hf i)
    simpa [Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] using hv
  · exact SubstEq.extendFamily w.typed fun i => by simpa using ef i
  · simpa using w.refl

theorem apps_fieldFamily {u : Level ℓ} (j : Fin (ι.ctors s c).nrecFields)
    (hb : Judgment E Δ (Γ ++ ((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params)
      ((b.recField E s c j).type (b.subst (Subst.wkN _)))
      ((b.recField E s c j).type (b.subst (Subst.wkN _))) (.sort u)) :
    apps (eval E Δ (fieldFamily E b s c j) σ ρ) ts (fun i => eval E Δ (fs i) σ ρ) =
      eval E Δ (((E.get b.head).block.ctors s c).recursiveFieldExpr b fs j) σ ρ := by
  have hw := w.ordinaryFields h hf ef
  have he : ((b.recField E s c j).type (b.subst (Subst.wkN _))).subst (Fin.append Subst.id fs) =
      ((E.get b.head).block.ctors s c).recursiveFieldExpr b fs j := by
    simp [IndArgs.recField, Ctor.recursiveFieldExpr, RecField.instantiatedType]
  rw [fieldFamily, h.apps_lam hb.agrees hw.right, ← hb.agrees hw, ← he, eval_subst]
  simp [Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]

end Metalean
