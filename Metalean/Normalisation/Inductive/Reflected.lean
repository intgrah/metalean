/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Recursor

import Metalean.Injectivity.Inversion
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
  {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

theorem ComputableSubst.extendOrdinary (w : ComputableSubst E Γ Δ σ)
    (hf : ∀ f, E[Δ] ⊩ fs f : ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr
      F.args.levels (F.args.params.comp σ) fs f) :
    ComputableSubst E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      Δ (Fin.append σ fs) :=
  w.extendFamily fun f => by simpa using hf f

theorem ofEliminator_inst (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (x : Expr ζ ℓ n) :
    (Lifting.ofEliminator F s is).predicate.inst x = motiveResult (F.motive s) is x ∧
    (Lifting.ofEliminator F s is).value.inst x = F.apply s is x := by
  have hi : Subst.comp (fun i => (is i).wk) (Subst.id.extend x) = is := by
    funext i
    simp [Subst.comp, Expr.wk_subst_extend]
  simp [Lifting.ofEliminator, Expr.inst, Expr.wk_subst_extend, hi]

theorem Reflects.ofEliminator (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : ComputableEliminator E Γ F)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (he : ∀ x, E[Γ] ⊩ x : F.args.ind s is →
      ((E.get F.args.head).block.level{F.args.levels} ≠ .zero → ∃ A z, E[Γ] ⊢ x ⇓ₙₑ z : A) →
      E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x) :
    Reflects E Γ (.ofEliminator F s is) := by
  constructor
  intro x hx hr
  have ⟨hp, hv⟩ := ofEliminator_inst F s is x
  rw [hp, hv]
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  exact ⟨ht, he x hx fun hz => by
    cases hr with
    | neutral hn => exact ⟨_, _, hn⟩
    | proof h₀ =>
      have hA := Computable.ind hE hΓ h.block h.args hi
      exact (hz ((Defeq.uniqTy hE hΓ hA.typed h₀.typed).sort_inj hE hΓ)).elim⟩

theorem ValidEliminator.reflected (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hr : ReflectsInputs E Δ (F.subst σ))
    (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) m)
    (hi : ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType
      F.args.levels s (F.args.params.comp σ) is i)
    (x : Expr ζ ℓ m) (hx : E[Δ] ⊩ x : (F.args.subst σ).ind s is)
    (hn : (E.get F.args.head).block.level{F.args.levels} ≠ .zero → ∃ A z, E[Δ] ⊢ x ⇓ₙₑ z : A) :
    E[Δ] ⊩ (F.subst σ).apply s is x : motiveResult ((F.motive s).subst σ) is x := by
  induction h using ValidEliminator.rec
    (motive_2 := fun {n} Γ {ι} F {d} fd q _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m},
      E[Γ] ⊨ ok → ValidMotives E Γ F → ComputableSubst E Γ Δ σ →
      ReflectsInputs E Δ (F.subst σ) → d.Nonrecursive →
      Reflects E Δ ((fd.interpret E F q).subst σ))
    generalizing m with
  | @intro n Γ ι F hF hl hc hq ih =>
    have h : ValidEliminator E Γ F := .intro hF hl hc hq
    have hh := h.computable hE hΓ w hr
    apply hh.reflected hE w.target hi hx hn
    intro c hs j
    let fs := fun f => hs.projTerm (F.subst σ).args f x
    have hf := (hh.projections hE w.target hx hs hn).1
    have hΞ := hF.args.ordinaryCtx hΓ s c
    have hw := w.extendOrdinary (F := F) (s := s) (c := c) (fs := fs) hf
    have hr' : ReflectsInputs E Δ
        ((F.subst (Subst.wkN (ι.ctors s c).nfields)).subst (Fin.append σ fs)) := by
      rw [Eliminator.subst_subst, Subst.wkN_comp_append]
      exact hr
    have hj := ih s c j hΞ (hF.substitution .wkN) hw hr' (hs.no_recursive j)
    change Reflects E Δ (((F.subst σ).field E s c j).subst (Fin.append Subst.id fs))
    rw [← Eliminator.field_subst, Lifting.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
    exact hj
  | skip ht _ _ w _ _ =>
    rw [RecField.interpret_skip, RecField.skip, Lifting.const_subst]
    exact .const (ht.subst w)
  | @pi n Γ ι F d t u b q ht hb ih m Δ σ hΓ hF w hr hd =>
    have .pi hd := hd
    have hw : ValidSubst E Γ (Γ.snoc t) Subst.wk := ValidSubst.wkN (Θ := .snoc .nil t)
    have hF' := hF.substitution hw
    have hp := hb.predicate hE hF'
    rw [RecField.interpret, Lifting.pi_subst]
    apply Reflects.pi (v := b.level E (E.get F.args.head).block F.args.levels) hE w.target (ht.subst w)
    · intro k Θ τ hτ x hx
      have hx' := hx
      rw [Expr.subst_subst] at hx'
      change E[Θ] ⊩ (((b.interpret E (F.subst Subst.wk) q).type.subst σ.lift).subst
        (τ.extend x)) : _
      rw [Expr.subst_subst, Subst.lift_comp_extend]
      exact hp.type.subst ((w.map hτ).snoc hx')
    intro k Θ τ hτ x hx
    rw [Lifting.subst_subst, Subst.lift_comp_extend]
    rw [Expr.subst_subst] at hx
    apply ih (.snoc hΓ ⟨_, ht⟩) hF' ((w.map hτ).snoc hx) _ hd
    rw [Eliminator.subst_subst, Subst.wk_comp_extend, ← Eliminator.subst_subst]
    exact hr.map hτ
  | leaf _ _ _ _ _ hd => cases hd
  | @input n Γ ι F i xs hx m Δ σ _ _ w hr _ =>
    rw [RecField.interpret_subst, RecField.subst, FieldElim.subst, RecField.interpret]
    exact hr.input i (.id w.target) (xs.comp σ) fun j => by
      have hj := (hx j).subst w
      rw [Inductive.inputType_subst] at hj
      rw [Subst.comp_id]
      exact hj
  | @nested n Γ ι F κ fields t η ds args ls ps is u ms cs qs es _ hG hi ih ihG m Δ σ hΓ hF w hr hd =>
    have .nested hd := hd
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    have .intro hm _ _ _ := hG
    have hr' : ReflectsInputs E Δ (G.subst σ) := by
      constructor
      intro i k Θ τ hτ xs hx
      have hw := (w.map hτ).extendFamily (Δ := (E.get η).block.inputTele ls ps i) (xs := xs)
        fun j => by
          rw [Inductive.inputTele_entry_subst]
          have hj : E[Θ] ⊩ xs j : (E.get η).block.inputType ls ((ps.comp σ).comp τ) i xs j := hx j
          rw [Subst.comp_assoc] at hj
          exact hj
      rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
      apply ih i (hm.args.inputCtx hΓ i) (hF.substitution .wkN) hw _ (hd i)
      rw [Eliminator.subst_subst, Subst.wkN_comp_append, ← Eliminator.subst_subst]
      exact hr.map hτ
    have hj i : E[Δ] ⊩ (is.comp σ) i : (E.get η).block.indexType ls t (ps.comp σ) (is.comp σ) i := by
      have hh := (hi i).subst w
      rw [Inductive.indexType_subst] at hh
      exact hh
    rw [RecField.interpret, Lifting.ofEliminator_subst]
    exact Reflects.ofEliminator (F := G.subst σ) (s := t) (is := is.comp σ)
      hE w.target (hG.computable hE hΓ w hr') hj (ihG hΓ w hr' t (is.comp σ) hj)

end Metalean.Normalisation
