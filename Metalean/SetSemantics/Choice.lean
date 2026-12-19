/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Validity
public import Metalean.SetSemantics.Interpretation
public import Metalean.SetSemantics.Block

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {F : Eliminator ζ 0 n ι} {s : Fin ι.nsorts}

structure SemChoiceEq (E : Env ζ) (ε : SemEnv.{u} ζ 0) (Γ : Ctx ζ 0 0 n)
    (F : Eliminator ζ 0 n ι) {d : FieldSig ι.toIndArity}
    (fd : RecField ζ 0 n d) (q₁ q₂ : FieldElim ζ 0 n d) : Prop where
  hyp : ∀ {γ : Slots n} {X : ι.Key → Set ZFSet} {as : ι.Inputs}
    {r : ι.Key → ZFSet → ZFSet} {hs : ι.Sections},
    ε[![]] ⊨ γ : Γ →
    ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels} →
    SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ) →
    SemField E ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧) γ fd →
    X ≤ F.args.denote ε ![] γ →
    as ≤ F.args.denoteInputs ε ![] γ →
    (∀ key, ∀ x ∈ X key, F.denote ε ![] γ key x = r key x ∧
      F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x) →
    (∀ i xs, (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.inputs i){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits xs →
      ∀ x ∈ as i xs, F.denoteSections ε ![] γ i xs x = hs i xs x ∧
      F.denoteSections ε ![] γ i xs x ∈ ε[Fin.snoc (Fin.append γ xs) x]⟦F.predicates i⟧) →
    ∀ x ∈ fd.values ε ![] X as γ,
      ε[γ.snoc x]⟦(fd.interpret E F q₁).value⟧ = fd.hyp ε ![] r hs γ (q₂.denote ε ![] γ) x ∧
      ε[γ.snoc x]⟦(fd.interpret E F q₁).value⟧ ∈ ε[γ.snoc x]⟦(fd.interpret E F q₁).predicate⟧

theorem SemChoiceEq.subst {m : Nat} {Δ : Ctx ζ 0 0 m} {δ : Slots m} {σ : Subst ζ 0 n m}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ 0 m d} {q₁ q₂}
    {X : ι.Key → Set ZFSet} {as : ι.Inputs} {r : ι.Key → ZFSet → ZFSet} {hs : ι.Sections}
    (h : SemChoiceEq E ε Δ (F.subst σ) fd q₁ q₂) (hσ : (ε[δ]⟦σ ·⟧) = γ)
    (hδ : ε[![]] ⊨ δ : Δ)
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (ha : SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ))
    (hd : SemField E ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧) δ fd)
    (hx : X ≤ F.args.denote ε ![] γ) (hb : as ≤ F.args.denoteInputs ε ![] γ)
    (hr : ∀ key, ∀ x ∈ X key, F.denote ε ![] γ key x = r key x ∧
      F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x)
    (hh : ∀ i ys, (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.inputs i){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits ys →
      ∀ x ∈ as i ys, F.denoteSections ε ![] γ i ys x = hs i ys x ∧
      F.denoteSections ε ![] γ i ys x ∈ ε[Fin.snoc (Fin.append γ ys) x]⟦F.predicates i⟧)
    (x : ZFSet) (hm : x ∈ fd.values ε ![] X as δ) :
    let L := fd.interpret E (F.subst σ) q₁
    ε[δ.snoc x]⟦L.value⟧ = fd.hyp ε ![] r hs δ (q₂.denote ε ![] δ) x ∧
    ε[δ.snoc x]⟦L.value⟧ ∈ ε[δ.snoc x]⟦L.predicate⟧ := by
  have he := h.hyp (X := X) (as := as) (r := r) (hs := hs) hδ
  simp only [Eliminator.denote_subst, Eliminator.denoteSections_subst, hσ] at he
  simp only [Eliminator.subst, IndArgs.denote_subst, IndArgs.denoteInputs_subst, hσ] at he
  simp only [IndArgs.subst, Subst.comp, Expr.denote_subst, Expr.denote_substLift,
    Expr.denote_substLiftN, Fin.append_left, Fin.append_right, hσ] at he
  exact he hp ha hd hx hb hr hh x hm

theorem SemChoiceEq.skip {d : FieldSig ι.toIndArity} {fd : RecField ζ 0 n d} :
    SemChoiceEq E ε Γ F fd .skip .skip := by
  constructor
  intro γ X as r hs hγ hp ha hf hX has hr hh x hx
  have hx' := fd.values_mono hX has hx
  rw [← RecField.denote_type fd F.args] at hx'
  simpa [RecField.skip, Lifting.const, FieldElim.denote, Expr.denote] using hx'

theorem SemChoiceEq.leaf {is : Subst ζ 0 (ι.nindices s) n} :
    SemChoiceEq E ε Γ F (.leaf is) .leaf .leaf := by
  constructor
  intro γ X as r hs hγ hp ha hf hX has hr hh x hx
  rw [RecField.denote_interpret]
  simpa [RecField.hyp, FieldElim.denote, RecField.interpret, Lifting.ofEliminator,
    IndSig.applyMotive, Expr.denote] using hr ⟨s, (ε[γ]⟦is ·⟧)⟩ x hx

theorem SemChoiceEq.input {i} {xs : Subst ζ 0 (ι.arity i) n} :
    SemChoiceEq E ε Γ F (.input xs) .input .input := by
  constructor
  intro γ X as r hs hγ hp ha hf hX has hr hh x hx
  cases hf with
  | input hxs =>
    rw [RecField.denote_interpret]
    simpa [RecField.hyp, FieldElim.denote, RecField.interpret, Lifting.subst, inputLifting,
      Expr.denote_substLift, Fin.append_comp, Subst.id, Expr.denote]
      using hh i (ε[γ]⟦xs ·⟧) hxs x hx

theorem SemChoiceEq.pi {d : FieldSig ι.toIndArity} {t l}
    {b : RecField ζ 0 (n + 1) d} {q₁ q₂}
    (h : SemChoiceEq E ε (Γ.snoc t) (F.subst Subst.wk) b q₁ q₂) :
    SemChoiceEq E ε Γ F (.pi t l b) (.pi q₁) (.pi q₂) := by
  constructor
  intro γ X as r hs hγ hp ha hf hX has hr hh x hx
  cases hf with
  | pi ht hb =>
    have ⟨f, hfb, hfx⟩ := hx
    let G := F.subst Subst.wk
    have hpoint (z : ZFSet) (hz : z ∈ ε[γ]⟦t⟧) :
        ε[(γ.snoc z).snoc (Aczel.app x z)]⟦(b.interpret E G q₁).value⟧ =
          b.hyp ε ![] r hs (γ.snoc z) (q₂.denote ε ![] (γ.snoc z)) (Aczel.app x z) ∧
        ε[(γ.snoc z).snoc (Aczel.app x z)]⟦(b.interpret E G q₁).value⟧ ∈
          ε[(γ.snoc z).snoc (Aczel.app x z)]⟦(b.interpret E G q₁).predicate⟧ := by
      apply h.subst (Subst.denote_wk γ z) (hγ.snoc hz) hp ha (hb z hz) hX has hr hh
      rw [hfx, Aczel.app_lam hz]
      exact hfb z hz
    rw [RecField.interpret, Lifting.denote_pi]
    simp only [RecField.hyp, FieldElim.denote]
    refine ⟨Aczel.lam_congr fun z hz => (hpoint z hz).1, ?_⟩
    simp only [Lifting.pi, Expr.denote, Expr.denote_wk, Expr.denote_subst, Lifting.denote_pi_subst]
    apply Aczel.lam_mem_pi
    exact fun z hz => (hpoint z hz).2

end Metalean
