/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs

import Metalean.Syntax.Structure.Naturality

@[expose] public section

namespace Metalean

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ n : Nat} {Γ : Ctx ζ₁ ℓ 0 n} {e₁ e₂ t : Expr ζ₁ ℓ n}

theorem posField_map {ι : IndSig} (pre : E₁.Prefix E₂) (a : IndArgs ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nposFields) :
    (a.posField E₁ s c j).map pre.sigs = (a.map pre.sigs).posField E₂ s c j := by
  simp [IndArgs.posField, Env.get_map pre, Inductive.map, Ctor.map]

theorem eqInputs_map (pre : ζ₁ ≤ ζ₂)
    (as : (i : Fin Eq.sig.nnestables) → Expr ζ₁ ℓ (n + Eq.sig.arity i)) :
    (fun i => (as i).map pre) = nofun :=
  funext nofun

theorem Env.Prefix.level (pre : Env.Prefix E₁ E₂) {ι} (η : Head ζ₁ (.inductive ι)) :
    (E₁.get η).block.level = (E₂.get (η.map pre.sigs)).block.level := by
  simp [Env.get_map pre, Inductive.map]

theorem Env.Prefix.inputLevel (pre : Env.Prefix E₁ E₂) {ι}
    (η : Head ζ₁ (.inductive ι)) (i : Fin ι.nnestables) :
    (E₁.get η).block.inputLevels i = (E₂.get (η.map pre.sigs)).block.inputLevels i := by
  simp [Env.get_map pre, Inductive.map]

theorem Env.Prefix.ctor (pre : Env.Prefix E₁ E₂) {ι} (η : Head ζ₁ (.inductive ι)) (s k) :
    ((E₁.get η).block.ctors s k).map pre.sigs =
      (E₂.get (η.map pre.sigs)).block.ctors s k := by
  simp [Env.get_map pre, Inductive.map]

theorem Env.Prefix.large (pre : Env.Prefix E₁ E₂) {ι} {η : Head ζ₁ (.inductive ι)} :
    (E₁.get η).block.LargeElim E₁ →
    (E₂.get (η.map pre.sigs)).block.LargeElim E₂ := by
  simp [Env.get_map pre, Inductive.largeElim_map _ pre]

theorem Env.Prefix.allowed (pre : Env.Prefix E₁ E₂) {ι} {η : Head ζ₁ (.inductive ι)} {u : Level ℓ} :
    (E₁.get η).block.RecAllowed E₁ u →
    (E₂.get (η.map pre.sigs)).block.RecAllowed E₂ u := by
  simp [Env.get_map pre, Inductive.recAllowed_map _ pre]

theorem Env.Prefix.target (pre : Env.Prefix E₁ E₂) {ι} (a : IndArgs ζ₁ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fs : Subst ζ₁ ℓ (ι.ctors s c).nfields n) :
    Subst.map pre.sigs (((E₁.get a.head).block.ctors s c).targetIndex a.levels a.params fs) =
      ((E₂.get (a.head.map pre.sigs)).block.ctors s c).targetIndex a.levels
        (a.params.map pre.sigs) (fs.map pre.sigs) := by
  funext i
  simp [pre.ctor]

theorem Defeq.map (pre : Env.Prefix E₁ E₂) :
    E₁[Γ] ⊢ e₁ ≡ e₂ : t →
    E₂[Γ.map pre.sigs] ⊢ e₁.map pre.sigs ≡ e₂.map pre.sigs : t.map pre.sigs := by
  intro h
  have wk : ∀ {n}, (Subst.wk : Subst ζ₁ ℓ n (n + 1)).map pre.sigs = Subst.wk :=
    fun {_} => rfl
  induction h using Defeq.rec
    (motive_2 := fun {_} Γ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ _ =>
      E₂[Γ.map pre.sigs] ⊢
        [F₁.map pre.sigs; fd₁.map pre.sigs] q₁.map pre.sigs ≡
        [F₂.map pre.sigs; fd₂.map pre.sigs] q₂.map pre.sigs) with
    simp -failIfUnchanged only [wk, implies_true, Ctx.map_append, Inductive.inputTele_map,
      ← Entry.block_map, ← Env.get_map pre, Eliminator.map_subst, Subst.wkN_map,
      Eliminator.motiveType_map pre, Eliminator.ofLiftings_map, PosField.interpret_map pre,
      BlockElim.map, Eliminator.caseFnType_map (pre := pre), Ctor.ordinaryFieldTeleAux_map,
      pre.ctor, posField_map pre, PosField.map, FieldElim.map, Expr.map, Expr.map_inst,
      Expr.map_wk, Expr.appList_cons, Expr.appList_nil, Expr.map.eq_12, ← Entry.eqHead_map,
      Fin.isValue, Fin.fun_vecCons, Matrix.cons_val_fin_one, Fin.const_fin_one,
      eqInputs_map, Tele.map_snoc, Expr.map_wkFrom, Expr.map_wkClosed, Expr.map_instL,
      ← Entry.constType_map, ← Entry.defValue_map, pre.inputLevel,
      Ctor.ordinaryFieldExpr, Inductive.paramType_map, Ctor.fieldType_map,
      Ctor.positiveFieldExpr_map, Projectible.projectionType_map (pre := pre),
      IndArgs.ctor_map, Eliminator.iotaType_map (pre := pre),
      Eliminator.iotaLhs_map (pre := pre), Eliminator.iotaRhs_map (pre :=
      pre), pre.level, IndArgs.ind_map, pre.target, Inductive.motiveResult,
      Inductive.indexType_map, Expr.map_apps, Eliminator.apply_map,
      Projectible.indices_map, Projectible.rebuildTerm_map,
      ← Ctx.get_map] at *
  | var _ ih => exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | constDF _ ih => exact .constDF ih
  | indDF hη hl _ _ _ ihp iha ihi => exact .indDF (congrArg (Head.map pre.sigs) hη) hl ihp iha ihi
  | ctorDF hη hl _ _ _ _ _ _ _ ihp iha ihf ihr iht ihtr ihres =>
    exact .ctorDF (congrArg (Head.map pre.sigs) hη) hl ihp iha ihf ihr iht ihtr ihres
  | @projDF _ _ _ _ a₂ _ _ _ _ _ _ h hη hl _ _ _ _ ihp iha ihm iht =>
    exact .projDF (a₂ := a₂.map pre.sigs) h (congrArg (Head.map pre.sigs) hη) hl ihp iha ihm iht
  | @projCtor _ _ _ a _ _ f _ _ _ h _ _ _ _ _ _ _ ihp iha ihf ihx iht ihl ihr =>
    cases f <;> exact .projCtor (a := a.map pre.sigs) h ihp iha ihf ihx iht ihl ihr
  | recrDF hη hl _ _ hv _ _ hu hr _ _ _ _ _ _ ihp iha ihP ihh ihm ihc ihq ihi ihmaj ihres =>
    exact .recrDF (congrArg (Head.map pre.sigs) hη) hl ihp iha hv ihP ihh hu (pre.allowed hr)
      ihm ihc ihq ihi ihmaj ihres
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht₁' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht₁' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht iht₁' iht₂' => exact .forallEDF iht iht₁' iht₂'
  | defeqDF _ _ iht ihe => exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihres ihinst =>
    exact .beta iht iht' ihe' ihe ihres ihinst
  | zeta _ _ _ _ iht ihv ihr ihinst => exact .zeta iht ihv ihr ihinst
  | eta _ _ _ _ _ iht iht' ihtwk ihewk ihe => exact .eta iht iht' ihtwk ihewk ihe
  | etaStruct hs _ _ _ _ ihp iha ihmaj ihr =>
    exact .etaStruct hs ihp iha ihmaj ihr
  | proofIrrel _ _ _ ihp ih₁ ih₂ => exact .proofIrrel ihp ih₁ ih₂
  | iota hl _ _ _ _ _ _ _ _ _ _ _ _ ihp iha ihP ihh ihm ihc ihq ihf ihr iht ih₁ ih₂ =>
    exact .iota (pre.large hl) ihp iha ihP ihh ihm ihc ihq ihf ihr iht ih₁ ih₂
  | quotDF _ _ ihα ihr => exact .quotDF ihα ihr
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMkDF ihα ihr iha
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha => exact .quotLiftDF ihα ihr ihβ ihf ihh iha
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha ihres => exact .quotIndDF ihα ihr ihβ ihf iha ihres
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ih₁ ih₂ =>
      exact .quotIota ihα ihr ihβ ihf ihh iha ih₁ ih₂
  | delta _ _ iht ihv => exact .delta iht ihv
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ihe ihm ihc ihq => exact .nested ihe (pre.allowed hr) ihm ihc ihq

theorem ChoiceEq.map {ι : IndSig} {F₁ F₂ : Eliminator ζ₁ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ₁ ℓ n d} {q₁ q₂ : FieldElim ζ₁ ℓ n d}
    (pre : Env.Prefix E₁ E₂) (h : E₁[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂) :
    E₂[Γ.map pre.sigs] ⊢
      [F₁.map pre.sigs; fd₁.map pre.sigs] q₁.map pre.sigs ≡
      [F₂.map pre.sigs; fd₂.map pre.sigs] q₂.map pre.sigs := by
  induction h using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True) with
  | skip => exact .skip
  | leaf => exact .leaf
  | input => exact .input
  | pi _ ih => exact .pi (by simpa using! ih)
  | nested _ hr hm hc _ ie _ _ iq =>
    have im s := (hm s).map pre
    have ic s c := (hc s c).map pre
    simp only [Ctx.map_append, Inductive.inputTele_map, ← Entry.block_map, ← Env.get_map pre,
      Eliminator.map_subst, Subst.wkN_map, Eliminator.motiveType_map pre, Eliminator.ofLiftings_map,
      PosField.interpret_map pre, BlockElim.map, Eliminator.caseFnType_map (pre := pre),
      Ctor.ordinaryFieldTeleAux_map, pre.ctor, posField_map pre, PosField.map,
      FieldElim.map] at ie im ic iq ⊢
    exact .nested ie (pre.allowed hr) im ic iq
  | _ => trivial

theorem CtxWF.map (pre : Env.Prefix E₁ E₂) :
    E₁[Γ] ⊢ ok →
    E₂[Γ.map pre.sigs] ⊢ ok := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, ht.map pre⟩

theorem TeleWF.map (pre : Env.Prefix E₁ E₂) {m : Nat} {P : Level ℓ → Prop} {T : Ctx ζ₁ ℓ n m}
    (h : E₁[Γ] ⊢ T ctx[P]) :
    E₂[Γ.map pre.sigs] ⊢ (T.map pre.sigs) ctx[P] := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, hu, ht⟩ := ht
    exact .snoc ih ⟨u, hu, by simpa using ht.map pre⟩

variable {ι : IndSig} {I : Inductive ζ₁ ι} {s : Fin ι.nsorts}

theorem Inductive.IdxWF.map (pre : Env.Prefix E₁ E₂) {ls : Fin ι.nlevels → Level ℓ}
    {ps : Subst ζ₁ ℓ ι.nparams n} {is : Subst ζ₁ ℓ (ι.nindices s) n} (h : I.IdxWF E₁ Γ s ls ps is) :
    (I.map pre.sigs).IdxWF E₂ (Γ.map pre.sigs) s ls (ps.map pre.sigs) (is.map pre.sigs) := by
  intro i
  simpa using! (h i).map pre

theorem FieldWF.map (pre : Env.Prefix E₁ E₂) {nfields : Nat}
    {Γ : Ctx ζ₁ ι.nlevels 0 (ι.nparams + nfields)} {fd : Field ζ₁ ι nfields}
    (h : FieldWF E₁ I Γ fd) :
    FieldWF E₂ (I.map pre.sigs) (Γ.map pre.sigs) (fd.map pre.sigs) := by
  have ⟨htype, hlevel⟩ := h
  exact ⟨by simpa [Field.map] using htype.map pre, hlevel⟩

private theorem subst_map_comp (pre : ζ₁ ≤ ζ₂) {m k : Nat}
    (σ : Subst ζ₁ ℓ n m) (τ : Subst ζ₁ ℓ m k) :
    (σ.comp τ).map pre = (σ.map pre).comp (τ.map pre) :=
  funext fun i => Expr.map_subst pre τ (σ i)

theorem PosFieldWF.map (pre : Env.Prefix E₁ E₂) {Γ : Ctx ζ₁ ι.nlevels 0 n}
    {ps : Subst ζ₁ ι.nlevels ι.nparams n} {d : FieldSig ι.toIndArity}
    {fd : PosField ζ₁ ι.nlevels n d} (h : E₁[Γ] ⊢[I; ps] fd pos) :
    E₂[Γ.map pre.sigs] ⊢[I.map pre.sigs; ps.map pre.sigs] (fd.map pre.sigs) pos := by
  induction h with
  | const ht => exact .const (ht.map pre)
  | pi ht _ ih =>
    have wk {k : Nat} : (Subst.wk : Subst ζ₁ ι.nlevels k (k + 1)).map pre.sigs = Subst.wk := rfl
    refine .pi (ht.map pre) ?_
    simpa [subst_map_comp, wk] using ih
  | leaf hi => exact .leaf (hi.map pre)
  | input hx =>
    refine .input fun j => ?_
    simpa using (hx j).map pre
  | nested hp _ hl hi ih =>
    refine .nested ?_ ?_ ?_ ?_
    · intro p
      simpa [Env.get_map pre] using! (hp p).map pre
    · intro i
      simpa [Env.get_map pre, subst_map_comp] using ih i
    · intro i
      rw [PosField.level_map pre, Env.get_map pre, Entry.block_map]
      exact hl i
    · simpa [Env.get_map pre] using hi.map pre

theorem CtorWF.map (pre : Env.Prefix E₁ E₂) {c : Fin (ι.nctors s)} {ctor : Ctor ζ₁ ι s c}
    (h : CtorWF E₁ I ctor) : CtorWF E₂ (I.map pre.sigs) (ctor.map pre.sigs) where
  ordinary f := by
    simpa [Inductive.map, Ctor.map, Field.map, Ctor.ordinaryTeleAux] using (h.ordinary f).map pre
  positive f := by
    simpa [Inductive.map, Ctor.map, Field.map, Ctor.ordinaryTele, Ctor.ordinaryTeleAux] using
      (h.positive f).map pre
  levelOK f := by
    change (I.map pre.sigs).LevelOK (((ctor.positive f).map pre.sigs).level E₂
      (I.map pre.sigs) Level.param)
    rw [PosField.level_map pre]
    exact h.levelOK f
  targetIndices := by
    simpa [Inductive.map, Ctor.map, Field.map, Ctor.ordinaryTele, Ctor.ordinaryTeleAux] using!
      h.targetIndices.map pre

theorem InductiveWF.map (pre : Env.Prefix E₁ E₂) (h : InductiveWF E₁ I) :
    InductiveWF E₂ (I.map pre.sigs) where
  flags := h.flags
  params := by simpa [Inductive.map] using h.params.map pre
  inputs i := by simpa [Inductive.map] using (h.inputs i).map pre
  indices s := by simpa [Inductive.map] using (h.indices s).map pre
  ctors s c := by simpa [Inductive.map] using (h.ctors s c).map pre

end Metalean
