/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Constructor
public import Metalean.Injectivity.Eta
public import Metalean.Injectivity.Iota

import Metalean.Syntax.Structure.Naturality
import Metalean.Typing.Map

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ m}

private theorem liftSpine_congr {η : Head ζ .init_quot} {u v : Level ℓ}
    {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ : Expr ζ ℓ n} (hE : EnvWF E)
    (hα : E[Δ] ⊢ α₁ ≡ α₂ : .sort u) (hr : E[Δ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (hβ : E[Δ] ⊢ β₁ ≡ β₂ : .sort v) (hf : E[Δ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (hh : E[Δ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead v α₁ r₁ β₁ f₁) :
    liftSpine E Δ η u v α₁ r₁ β₁ f₁ h₁ = liftSpine E Δ η u v α₂ r₂ β₂ f₂ h₂ := by
  unfold liftSpine
  rw [name_eq (.ofDefEq .sortDF) hα, name_eq (.ofDefEq (Quot.relType_congr hα)) hr,
    name_eq (.ofDefEq .sortDF) hβ,
    name_eq (.ofDefEq (.forallEDF hα (hβ.wk α₁) (hβ.wk α₂))) hf,
    name_eq (.ofDefEq (Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf)) hh]

attribute [local irreducible] Env.find in
theorem interpret {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E) (pre : Env.Prefix E₀ E)
    (blocks : ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block) :
    Interprets Δ pre := by
  intro m Γ a b A h
  have wk : ∀ {n}, (Subst.wk : Subst ζ₀ ℓ n (n + 1)).map pre.sigs = Subst.wk :=
    fun {_} => rfl
  induction h using Defeq.rec
    (motive_2 := fun {_} Γ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ _ =>
      FieldElim.Rel E (fun {_} => Judgment E Δ) (Γ.map pre.sigs) (F₁.map pre.sigs) (F₂.map pre.sigs)
        (fd₁.map pre.sigs) (fd₂.map pre.sigs) (q₁.map pre.sigs) (q₂.map pre.sigs)) with
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map,
      ← Entry.constType_map, ← Entry.defValue_map, ← Entry.eqHead_map,
      ← Entry.block_map, ← Env.get_map pre, posField_map pre, wk,
      Projectible.projectionType_map (pre := pre), PosField.interpret_map pre,
      Eliminator.motiveType_map pre, Eliminator.caseFnType_map (pre := pre),
      Eliminator.iotaType_map (pre := pre), Eliminator.iotaLhs_map (pre := pre),
      Eliminator.iotaRhs_map (pre := pre),
      -Eliminator.ofLiftings_subst,
      PosField.map, Inductive.motiveResult, pre.level, pre.ctor, pre.target, eqInputs_map, pre.inputLevel] at *
  | var _ ih => exact .var ih.eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | sortDF => exact .sort _
  | constDF _ ht =>
    refine ⟨.constDF ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.const ..), evaluate]
    · simp [eval_eq E Δ (.const ..), evaluate, eval_closed, Expr.wkClosed_subst]
  | indDF hη hl _ _ _ ip ia ii =>
    exact Block.ind hE (blocks _) rfl ⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩ ii
  | ctorDF hη hl _ _ _ _ _ _ _ ip ia jf jg jt ju ji =>
    exact .ctor hE (blocks _) ⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩ jf jg
      (fun i => (jt i).eq) (fun i => (ju i).eq) ji.eq
  | @projDF _ _ _ _ a₂ _ _ _ _ _ _ h hη hl _ _ _ _ ip ia im it =>
    exact .projDF (a₂ := a₂.map pre.sigs) hE (blocks _) h ⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩ im it
  | @projCtor _ _ _ _ _ _ f _ _ _ h _ _ _ _ _ _ _ ip ia jf jg it ij ik =>
    cases f <;> exact .projCtor hE (blocks _) h ⟨rfl, rfl, ip, ia⟩ jf jg it.eq ij.eq ik
  | recrDF hη hl _ _ hv _ _ hu hr _ _ _ _ _ _ ip ia iP ih im ic iq ii ix _ =>
    exact .recr hE (blocks _) ⟨⟨congrArg (Head.map pre.sigs) hη, hl, ip, ia⟩, hv,
      fun i => (iP i).eq, fun i => (ih i).eq, fun i => (ih i).approximates le_rfl,
      hu, pre.allowed hr, im, ic, iq⟩ ii ix
  | appDF _ _ _ _ _ ia ib iff ix hi => exact .application ia ib iff ix hi.eq
  | lamDF _ _ _ _ _ ia hB hB' ib hb' => exact .lambda ia hB.eq hB'.eq ib hb'.eq
  | forallEDF _ _ _ ia ib hB' => exact .pi ia ib hB'.eq
  | defeqDF _ _ ia ib => exact .conv ia ib
  | beta _ _ _ _ _ _ ia hB ib ix hi ih => exact .beta ia hB.eq ib ix hi.eq ih
  | zeta _ _ _ _ ht hv hr ih =>
    apply Judgment.ofRight (.zeta ht.eq hv.eq hr.eq ih.eq) ih
    intro σ ρ w
    rw [eval_eq E Δ (.letE ..), evaluate, eval_inst]
  | eta _ _ _ _ _ ha hb hw hk ih => exact .eta ha.eq hb.eq hw.eq hk.eq ih
  | etaStruct h _ _ _ _ ip ia im ir =>
    exact .etaStruct hE (blocks _) h ⟨rfl, rfl, ip, ia⟩ im ir.eq
  | proofIrrel _ _ _ ip ia ib => exact .proofIrrel ip ia ib
  | iota hal _ _ _ _ _ _ _ _ _ _ _ _ ip ia iP ih im ic iq jf jg it il ir =>
    have hal := pre.large hal
    exact .iota hE (blocks _) ⟨⟨rfl, rfl, ip, ia⟩, rfl, fun i => (iP i).eq,
      fun i => (ih i).eq, fun i => (ih i).approximates le_rfl, rfl, .inl hal, im, ic, iq⟩
      jf jg hal it il ir
  | @quotDF _ _ η u _ _ _ _ _ _ iα ir =>
    have hα := iα.eq
    have hr := ir.eq
    apply Judgment.ofSort (.quotDF hα hr)
    · intro σ τ ρ w
      rw [eval_eq, eval_eq, evaluate, evaluate]
      have e := quotName_eq (η := η.map pre.sigs) (w.sub hα) (by
        simpa [Quot.relType] using w.sub hr)
      simp only [quotName, Expr.quot.injEq, true_and] at e
      rw [e.1, e.2]
    · intro σ ρ w e
      have h := congrArg (Level.eval fun _ => 0) e
      simp at h
  | quotMkDF _ _ _ iα ir ia =>
    have hα := iα.eq
    have hr := ir.eq
    have ha := ia.eq
    refine ⟨.quotMkDF hα hr ha, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotMk ..), evaluate, name_eq (w.type hα) (w.sub ha), ia.agrees w]
    · rw [eval_eq E Δ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect]
  | @quotLiftDF _ Γ η _ v α _ r _ β _ f _ h₁ h₂ _ _ _ _ _ _ _ _ iα ir ib iff ih ia =>
    have hh : E[Γ.map pre.sigs] ⊢ h₁.map pre.sigs ≡ h₂.map pre.sigs :
        Quot.compatType (E.get (η.map pre.sigs)).eqHead v (α.map pre.sigs) (r.map pre.sigs)
          (β.map pre.sigs) (f.map pre.sigs) := ih.eq
    have h := Defeq.quotLiftDF iα.eq ir.eq ib.eq iff.eq ih.eq ia.eq
    refine ⟨h, fun w => ?_, fun w => ?_⟩
    · have e := name_eq (w.type ib.eq) (w.sub h)
      simp only [eval_eq E Δ (.quotLift ..), evaluate, e,
        ib.agrees w, iff.agrees w, ia.agrees w]
      rw [liftSpine_congr hE (w.sub iα.eq) (by simpa [Quot.relType] using w.sub ir.eq)
        (w.sub ib.eq) (by simpa using w.sub iff.eq)
        (by
          have hs := w.sub hh
          rw [Quot.compatType_subst] at hs
          exact hs)]
    · rw [eval_eq E Δ (.quotLift ..), evaluate, project_idempotent]
  | quotIndDF _ _ _ _ _ _ hα hr hβ hf ha ht =>
    refine ⟨.quotIndDF hα.eq hr.eq hβ.eq hf.eq ha.eq ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotInd ..), evaluate]
    · have e := ht.fixed w
      rw [eval_eq E Δ .prop, evaluate, project_unfold, next, unpack_pack, reflect] at e
      simp at e
      rw [eval_eq E Δ (.quotInd ..), evaluate, ← e, project_decodeProp]
  | @quotIota _ _ η u v α r β f h a _ _ _ _ _ _ _ _ iα ir ib iF ih ia il ik =>
    have hα := iα.eq
    have ha := ia.eq
    have e := Defeq.quotIota hα ir.eq ib.eq iF.eq ih.eq ha il.eq ik.eq
    apply Judgment.ofRight e ik
    intro σ ρ w
    have p := iF.fixed w
    rw [eval_pi] at p
    have t := w.refl.sub ha
    have d := eq_typeName (w.refl.type hα).left
    have eq (b : Expr ζ ℓ n) (hb : E[Δ] ⊢ (a.map pre.sigs).subst σ ≡ b : (α.map pre.sigs).subst σ) :
        app (eval E Δ (f.map pre.sigs) σ ρ) b (eval E Δ (a.map pre.sigs) σ ρ) =
          eval E Δ (.app (f.map pre.sigs) (a.map pre.sigs)) σ ρ := by
      rw [eval_app, app_equation p (d.conv hb.right), app_equation p (d.conv t),
        name_eq d.right.typeEq (d.conv hb)]
    simp only [eval_eq E Δ (.quotLift ..), evaluate, w.refl.name e,
      eval_eq E Δ (.quotMk ..), evaluate, unpack_pack, liftAt, eq _ (eq_name t)]
    exact ik.fixed w
  | @delta _ _ _ η ls _ _ _ ht ih =>
    let η := η.map pre.sigs
    have h := Defeq.delta ht.eq ih.eq
    apply Judgment.ofRight h ih
    intro σ ρ w
    have e := w.refl.name h
    simp only [Expr.subst, Expr.wkClosed_subst] at e
    have k := ih.fixed w
    simp only [eval_closed, Expr.wkClosed_subst] at k
    simp only [eval_eq E Δ (.const ..), evaluate, eval_closed, e]
    have d : constant (fun _ => eval E Δ) η ls (E.get η) =
        eval E Δ (E.get η).defValue{ls} Fin.elim0 ⊥ := by cases E.get η; rfl
    rwa [d]
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ie im ic iq => exact .nested ie (pre.allowed hr) im ic iq

theorem interpret_prefix {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E) (pre : Env.Prefix E₀ E) :
    Interprets Δ pre ∧ ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block := by
  have blocks {ι} (η : Head ζ₀ (.inductive ι)) : Block E Δ (E.get (η.map pre.sigs)).block := by
    have ⟨ζ₂, E₂, pre₂, I, hl, hi, e⟩ := (hE.comap pre).block_spec pre η
    rw [e]
    have ⟨j, bs⟩ := interpret_prefix hE (pre₂.trans pre)
    exact .ofMap (pre := pre₂.trans pre) j bs hi
  exact ⟨interpret hE pre blocks, blocks⟩
termination_by ζ₀.length

theorem sound (hE : EnvWF E) (h : E[Γ] ⊢ a ≡ b : A) : Judgment E Δ Γ a b A := by
  simpa using (interpret_prefix (Δ := Δ) hE .refl).1 h

end Metalean
