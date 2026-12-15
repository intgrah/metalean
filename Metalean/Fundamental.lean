/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Iota
import Metalean.Typing.Map

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ m}

theorem arguments {k} {Θ : Ctx ζ ℓ 0 k} {ψ ξ : Subst ζ ℓ k m}
    {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} (w : Related E Δ Γ σ τ ρ)
    (h : ∀ i, Judgment E Δ Γ (ψ i) (ξ i) ((Θ.get i).subst ψ)) :
    E[Δ] ⊢ ψ.comp σ ≡ ξ.comp τ ⊣ Θ ∧
      (fun i => eval E Δ (ψ i) σ ρ) = (fun i => eval E Δ (ξ i) τ ρ) :=
  ⟨SubstEq.comp w.left.source (fun i => (h i).eq) w.eq, funext fun i => (h i).agrees w⟩

theorem parameterNames_eq {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} (hE : EnvWF E)
    (p : ∀ i, E[Δ] ⊢ ps₁ i ≡ ps₂ i : (E.get η).block.paramType ls ps₁ i) :
    parameterNames E Δ η ls ps₁ = parameterNames E Δ η ls ps₂ :=
  funext fun i => name_eq (Inductive.paramType_congr (hE.entryWF η).block i p) (p i)

private theorem liftSpine_congr {η : Head ζ .quot} {u v : Level ℓ}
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

open CategoryTheory

theorem interpret {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E) (pre : E₀.as ⟶ E.as)
    (blocks : ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block) :
    Interprets Δ pre := by
  intro m Γ a b A h
  induction h with simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one] at *
  | var _ ih =>
    rw [← Ctx.get_map] at ih ⊢
    exact .var ih.eq
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | sortDF => exact .sort _
  | constDF _ ht =>
    rw [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply, ← Env.get_map pre] at ht ⊢
    refine ⟨.constDF ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.const ..), evaluate]
    · simp [eval_eq E Δ (.const ..), evaluate, eval_closed, Expr.wkClosed_subst]
  | @indDF _ _ ι η s ls ps₁ ps₂ is₁ is₂ _ _ ip ii =>
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at ip ii
    have hp (i) := (ip i).eq
    have hi (i) := (ii i).eq
    have he : (E.get (η.map pre.sigs)).block.level = (E₀.get η).block.level := by
      simp [Env.get_map, Inductive.map]
    rw [← he]
    apply Judgment.ofSort (.indDF hp hi)
    · intro σ τ ρ w
      have p (i) := w.sub (hp i)
      have q (i) := w.sub (hi i)
      simp only [Inductive.paramType_subst, Inductive.indexType_subst] at p q
      have e := indName_eq hE p q
      simp only [indName, Expr.ind.injEq, heq_eq_eq, true_and] at e
      simp only [eval_eq E Δ (.ind ..), evaluate, inductiveCode, funext fun i => (ip i).agrees w]
      congr 2
      · exact e.1
      · exact e.2
      · funext c i ts
        ext ys : 1
        simp [parameterNames_eq hE p]
    · intro σ ρ w e
      rw [eval_eq E Δ (.ind ..), evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict]
      simp [e]
  | @ctorDF _ _ _ η s c ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ ip jf jg jt ju ji =>
    have e : ((E₀.get η).block.ctors s c).map pre.sigs =
        (E.get (η.map pre.sigs)).block.ctors s c := by simp [Env.get_map, Inductive.map]
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at ip
    rw [e] at jf jg jt ju ji ⊢
    rw [show (E₀.get η).block.level = (E.get (η.map pre.sigs)).block.level by
      simp [Env.get_map, Inductive.map]] at ji
    have h := Defeq.ctorDF (fun i => (ip i).eq) (fun i => (jf i).eq) (fun i => (jg i).eq)
      (fun i => (jt i).eq) (fun i => (ju i).eq) ji.eq
    refine ⟨h, fun {σ τ ρ} w => ?_, fun {σ ρ} w => ?_⟩
    · have p (i) := w.sub (ip i).eq
      simp only [Inductive.paramType_subst] at p
      have ef (i) := name_eq (w.type (jt i).eq) (w.sub (jf i).eq)
      have eg (i) := name_eq (w.type (ju i).eq) (w.sub (jg i).eq)
      simp only [Ctor.ordinaryFieldExpr_subst, Ctor.recursiveFieldExpr_subst] at ef eg
      simp only [eval_eq E Δ (.ctor ..), evaluate, constructorValue,
        parameterNames_eq hE p, ef, eg, funext fun i => (jf i).agrees w, funext fun i => (jg i).agrees w]
    · let η' := η.map pre.sigs
      by_cases hl : (E.get η').block.level{ls}.rel
      · by_cases hs : (E.get η').block.IsStructure s c
        · exact record_fixed hE (blocks _) hs hl w (fun i => (ip i).left) (fun i => (jf i).left) h.left
        have e : ¬ ∃ d, (E.get η').block.IsStructure s d := by
          rintro ⟨d, hd⟩
          exact hs ((hd.ctor_unique c).symm ▸ hd)
        rw [eval_eq E Δ (.ind ..), evaluate, project_unfold, next, inductiveCode, unpack_pack,
          reflect, ite_eq_left hl, dite_eq_right e]
      · rw [eval_eq E Δ (.ctor ..), evaluate, constructorValue, ite_eq_right hl,
          eval_eq E Δ (.ind ..), evaluate, project_unfold, next, inductiveCode, unpack_pack,
          reflect, ite_eq_right hl]
  | @recrDF _ Γ _ η s ls l _ _ _ _ _ _ _ _ _ _ hal _ _ _ _ _ _ ip im ic ii ia it =>
    have hal := (Inductive.recAllowed_map _ pre.sigs _ _).mpr hal
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre] at hal ip im ic ii
    have h := Defeq.recrDF hal (fun i => (ip i).eq) (fun i => (im i).eq)
      (fun i k => (ic i k).eq) (fun i => (ii i).eq) ia.eq it.eq
    refine ⟨h, fun w => ?_, fun w => ?_⟩
    · have ⟨e, k⟩ := arguments (Θ := (E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls l) w
        (Inductive.forall_recrSubst (motive := fun _ => Judgment E Δ (Γ.map pre.sigs)) ip im ic ii ia)
      have j := name_eq (w.type it.eq) (w.sub h)
      rw [eval_eq, eval_eq, evaluate, evaluate]
      simp only [recursor, ← eval_subst, ← Expr.subst_subst, IndSig.recrBody_subst]
      rw [j, it.agrees w, canonical_eq hE e, k]
    · rw [eval_eq E Δ (.recr ..), evaluate]
      simp [recursor, ← eval_subst, ← Expr.subst_subst]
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
  | @etaStruct _ _ _ η _ _ _ _ _ _ h _ _ _ ip ia ir =>
    have hb : (E.get (η.map pre.sigs)).block = (E₀.get η).block.map pre.sigs := by
      simp [Env.get_map]
    generalize h.map pre.sigs = hs at ir ⊢
    generalize e : (E₀.get η).block.map pre.sigs = I at hs ip ir ⊢
    obtain rfl := hb.trans e
    exact .etaStruct hE (blocks η) hs ip ia ir.eq
  | proofIrrel _ _ _ ip ia ib => exact .proofIrrel ip ia ib
  | @iota _ _ _ η s c ls l _ _ _ _ _ hal _ _ _ _ _ _ _ _ ip im ic jf jg it ia ib =>
    have al := (Inductive.recAllowed_map _ pre.sigs _ _).mpr hal
    rw [← dsimp% (Entry.blockNatTrans _).naturality_apply, ← Env.get_map pre]
      at al ip im ic it ia ib
    rw [show ((E₀.get η).block.ctors s c).map pre.sigs =
      (E.get (η.map pre.sigs)).block.ctors s c by simp [Env.get_map, Inductive.map]] at jf jg
    simpa [Env.get_map] using Judgment.iota (s := s) (c := c) hE (blocks η) al ip im ic jf jg it ia ib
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
      subst u
      rw [eval_eq E Δ (.quot ..), evaluate, decodeProp_unfold, unpack_pack, restrict]
      simp
  | quotMkDF _ _ _ iα ir ia =>
    have hα := iα.eq
    have hr := ir.eq
    have ha := ia.eq
    refine ⟨.quotMkDF hα hr ha, fun w => ?_, fun w => ?_⟩
    · simp only [eval_eq E Δ (.quotMk ..), evaluate, quotMk, name_eq (w.type hα) (w.sub ha), ia.agrees w]
    · rw [eval_eq E Δ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect]
      split
      · rfl
      · rw [eval_eq E Δ (.quotMk ..), evaluate, quotMk, ite_eq_right ‹_›]
  | quotLiftDF _ _ _ _ _ _ iα ir ib iff ih ia =>
    rw [← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Env.get_map pre] at ih
    have h := Defeq.quotLiftDF iα.eq ir.eq ib.eq iff.eq ih.eq ia.eq
    refine ⟨h, fun w => ?_, fun w => ?_⟩
    · have e := name_eq (w.type ib.eq) (w.sub h)
      simp only [eval_eq E Δ (.quotLift ..), evaluate, typeName_eq (w.type iα.eq), e,
        ib.agrees w, iff.agrees w, ia.agrees w]
      rw [liftSpine_congr hE (w.sub iα.eq) (by simpa [Quot.relType] using w.sub ir.eq)
        (w.sub ib.eq) (by simpa using w.sub iff.eq)
        (by simpa [Quot.compatType, Quot.eqApp, Expr.subst, Fin.fun_vecCons, Fin.fun_vecEmpty,
          Fin.const_fin_one] using w.sub ih.eq)]
    · rw [eval_eq E Δ (.quotLift ..), evaluate, quotLift, project_idempotent]
  | quotIndDF _ _ _ _ _ _ hα hr hβ hf ha ht =>
    refine ⟨.quotIndDF hα.eq hr.eq hβ.eq hf.eq ha.eq ht.eq, fun w => ?_, fun w => ?_⟩
    · simp [eval_eq E Δ (.quotInd ..), evaluate]
    · have e := ht.fixed w
      rw [eval_eq E Δ .prop, evaluate, project_unfold, next, unpack_pack, reflect] at e
      simp at e
      rw [eval_eq E Δ (.quotInd ..), evaluate, ← e, project_decodeProp]
  | @quotIota _ _ η u v α r β f h a _ _ _ _ _ _ _ _ iα ir ib iF ih ia il ik =>
    rw [← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Env.get_map pre] at ih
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
    rw [eval_eq E Δ (.quotLift ..), evaluate, quotLift, w.refl.name e]
    split
    · rename_i hu
      rw [eval_eq E Δ (.quotMk ..), evaluate, quotMk, ite_eq_left hu]
      simp only [unpack_pack, liftAt, eq _ (eq_name t)]
      exact ik.fixed w
    · rename_i hu
      simp at hu
      subst u
      have ht := Classical.epsilon_spec (p := fun b => E[Δ] ⊢ b : typeName E Δ ((α.map pre.sigs).subst σ))
        ⟨_, d.conv t⟩
      have q := eq _ (.proofIrrel (w.refl.sub hα) t (d.symm.conv ht))
      rw [ia.empty iα w] at q
      rw [q]
      exact ik.fixed w
  | @delta _ _ _ η ls _ _ _ ht ih =>
    rw [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply, ← Env.get_map pre] at ht
    rw [← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Entry.defValueNatTrans _).naturality_apply, ← Env.get_map pre] at ih ⊢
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

theorem interpret_prefix {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : EnvWF E) (pre : E₀.as ⟶ E.as) :
    Interprets Δ pre := by
  apply interpret hE
  intro ι η
  have ⟨ζ₂, E₂, pre₂, I, hl, hi, e⟩ := (hE.comap pre).block_spec pre η
  rw [e]
  exact .ofMap (interpret_prefix hE (pre₂ ≫ pre)) hi
termination_by ζ₀.length

theorem sound (hE : EnvWF E) (h : E[Γ] ⊢ a ≡ b : A) : Judgment E Δ Γ a b A := by
  have e (t : Expr ζ ℓ m) : t.map (Env.Prefix.sigs (𝟙 E.as)) = t :=
    (Expr.functor ℓ m).map_id_apply ζ t
  have k : Γ.map (Env.Prefix.sigs (𝟙 E.as)) = Γ := (Ctx.functor ℓ 0 m).map_id_apply ζ Γ
  simpa [e, k] using interpret_prefix (Δ := Δ) hE (𝟙 E.as) h

end Metalean
