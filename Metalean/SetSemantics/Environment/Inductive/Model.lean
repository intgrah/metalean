/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Constructor
public import Metalean.SetSemantics.Inductive.Universe
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel

/-! # Semantic models for inductive blocks -/

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0}

structure StrongInductiveModel (E₁ : Env ζ₁) (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level 0) where
  atoms : Atom ζ₁ 0 → ZFSet.{u}
  env : EnvWF E₁
  wf : InductiveWF E₁ I
  decls : SemDecls E₁ atoms ![]
  rules : SemDeclRules E₁ atoms ![]

namespace StrongInductiveModel

variable (model : StrongInductiveModel.{u} E₁ I ls)

open scoped Classical in
noncomputable def targetValues (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  if Reachable (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (Ctx.interpret model.atoms ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}) γ then
    model.atoms[γ]⟦((I.ctors s c).targetIndices i){ls}⟧ else ∅

noncomputable abbrev codeOf (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    CtorCode ι.nparams where
  nfields := (ι.ctors s c).nfields
  nrecFields := (ι.ctors s c).nrecFields
  ordinary := Ctx.interpret model.atoms ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}
  recursive f := RecField.code model.atoms ls (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls})
    ((I.ctors s c).recursive f)
  target γ := sortKey s.val (encode (model.targetValues s c γ))

theorem ordinary (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Realizes model.atoms ![] (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (I.ctors s c).ordinaryTele{ls} (model.codeOf s c).ordinary :=
  Realizes.interpret _ _

theorem targetValues_denotes (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (hγ : Reachable (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (model.codeOf s c).ordinary γ) (i : Fin (ι.nindices s)) :
    model.atoms[γ]⟦((I.ctors s c).targetIndices i){ls}⟧ = model.targetValues s c γ i :=
  (ite_eq_left hγ).symm

theorem targetReachable (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (hγ : Reachable (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (model.codeOf s c).ordinary γ) :
    Reachable (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (Ctx.interpret model.atoms ![] I.params{ls} (I.indices s){ls})
      (Fin.append (fun p => γ (p.castAdd (ι.ctors s c).nfields)) (model.targetValues s c γ)) := by
  rw [← funext (model.targetValues_denotes s c γ hγ)]
  refine Inductive.indexValuesReachable (I := I)
    (Realizes.interpret I.params{ls} (I.indices s){ls})
    (fun p => .var (p.castAdd (ι.ctors s c).nfields)) (I.ctors s c).targetIndices{ls} γ
    (Reachable.base hγ) ?_
  intro i
  have ht := ((model.wf.ctors s c).targetIndices i).instLevel ls
  rw [Ctx.instL_append] at ht
  simpa! [Fin.castAdd, Fin.castLE] using
    soundness model.decls model.rules model.env ht γ ((model.ordinary s c).semCtx γ hγ)

theorem codeBound (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ∃ k, (∀ l, I.level{ls}.eval ![] = l + 1 → k ≤ l) ∧ (model.codeOf s c).DomsIn k := by
  let P (l : Level 0) := ∀ k, I.level{ls}.eval ![] = k + 1 → l.eval ![] ≤ k + 1
  have hlevel {l} (hl : I.LevelOK l) : P l{ls} := by
    intro k hk
    rw [← hk, Level.eval_inst, Level.eval_inst]
    exact Level.eval_le_of_imax_le hl (by rw [← Level.eval_inst, hk]; omega)
  have hctor := model.wf.ctors s c
  have ⟨b, hb, hd⟩ := ((hctor.ordinaryTeleAux _ le_rfl).instLevel ls hlevel).domsIn
    model.decls model.rules model.env
  have extensions (f : Fin (ι.ctors s c).nrecFields) :
      ∃ k, (∀ j, (∀ l, P l → l.eval ![] ≤ j + 1) → k ≤ j) ∧
        ((model.codeOf s c).recursive f).tele.DomsIn k := by
    have htele := (hctor.recursive f).tele.instLevel ls hlevel
    rw [Ctx.instL_append] at htele
    exact htele.domsIn model.decls model.rules model.env
  choose bounds hbounds exts using extensions
  exact ⟨max b (Finset.univ.sup bounds), fun k hk => max_le (hb k fun _ h => h k hk)
    (Finset.sup_le fun f _ => hbounds f k fun _ h => h k hk),
    hd.mono (Nat.le_max_left _ _), fun f => (exts f).mono
      ((Finset.le_sup (f := bounds) (Finset.mem_univ f)).trans (Nat.le_max_right _ _))⟩

noncomputable def bodyLevel : Nat :=
  Finset.univ.sup fun i : (s : Fin ι.nsorts) × Fin (ι.nctors s) =>
    (model.codeBound i.1 i.2).choose

theorem domsIn : CodesDomsIn model.bodyLevel model.codeOf :=
  fun s c => (model.codeBound s c).choose_spec.2.mono
    (Finset.le_sup (f := fun i : (s : Fin ι.nsorts) × Fin (ι.nctors s) =>
      (model.codeBound i.1 i.2).choose) (Finset.mem_univ ⟨s, c⟩))

noncomputable def block (vps : Slots ι.nparams) : ZFSet :=
  (exists_block model.domsIn vps).choose

theorem mem_block {vps : Slots ι.nparams} {x : ZFSet} :
    x ∈ model.block vps ↔ Generated model.codeOf vps x :=
  (exists_block model.domsIn vps).choose_spec.1 x

theorem entry_mem_block {vps : Slots ι.nparams} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {args : ZFSet} (ha : args ∈ (model.codeOf s c).argSet (model.block vps) vps) :
    entry ((model.codeOf s c).targetIndex vps args) (tagOf s c) args ∈ model.block vps :=
  model.mem_block.mpr (.ctor ha fun _ h => model.mem_block.mp h)

noncomputable def sortValue (s : Fin ι.nsorts) (vps : Slots ι.nparams)
    (vis : Slots (ι.nindices s)) : ZFSet :=
  propSet (I.level{ls}.eval ![]) (fibreOp (model.block vps) (sortKey s.val (encode vis)))

theorem fibre_mem_type (vps : Slots ι.nparams) (key : ZFSet) {l : Nat}
    (hl : I.level{ls}.eval ![] = l + 1) : fibreOp (model.block vps) key ∈ U_ l :=
  type_mono (show model.bodyLevel ≤ l from
    Finset.sup_le fun i _ => (model.codeBound i.1 i.2).choose_spec.1 l hl)
    ((exists_block model.domsIn vps).choose_spec.2 key)

noncomputable def ctorArgs
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots ι.nparams) (vfds : Slots (ι.ctors s c).nfields)
    (vrecFds : Slots (ι.ctors s c).nrecFields) : ZFSet :=
  (model.codeOf s c).pack (model.block vps) (I.level{ls}.eval ![])
    vps vfds vrecFds

noncomputable def ctorResult
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots ι.nparams) (vfds : Slots (ι.ctors s c).nfields)
    (vrecFds : Slots (ι.ctors s c).nrecFields) : ZFSet :=
  propVal (I.level{ls}.eval ![])
    (entryValue (tagOf s c) (model.ctorArgs s c vps vfds vrecFds))

theorem codeOf_targetIndex (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vps : Slots ι.nparams) (vargs : ZFSet) :
    (codeOf model s c).targetIndex vps vargs =
      sortKey s.val (encode (model.targetValues s c ((model.codeOf s c).values vps vargs))) := rfl

theorem fibre_cases {s : Fin ι.nsorts} {vps : Slots ι.nparams} {vis : Slots (ι.nindices s)}
    {value : ZFSet} (h : value ∈ fibreOp (model.block vps) (sortKey s.val (encode vis))) :
    ∃ c, ∃ args ∈ (model.codeOf s c).argSet (model.block vps) vps,
      model.targetValues s c ((model.codeOf s c).values vps args) = vis ∧
      entryValue (tagOf s c) args = value := by
  have hx := model.mem_block.mp (mem_fibre.mp h)
  generalize he : pair (sortKey s.val (encode vis)) value = x at hx
  cases hx with
  | @ctor t c args children ha hc =>
    rw [model.codeOf_targetIndex, entry_eq] at he
    have hk := sortKey_injective (pair_inj.mp he.symm).1
    obtain rfl : s = t := Fin.ext (congrArg Prod.fst hk).symm
    exact ⟨c, args, CtorCode.argSet_mono (fun x hx => model.mem_block.mpr (hc x hx)) _ _ ha,
      Encode.injective (congrArg Prod.snd hk), (pair_inj.mp he.symm).2⟩

theorem ordinarySemCtx {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ps : Slots ι.nparams}
    (hp : model.atoms[![]] ⊨ ps : I.params{ls}) {δ : Slots (ι.nparams + (ι.ctors s c).nfields)}
    (hδ : Reachable (· = ps) (model.codeOf s c).ordinary δ) :
    model.atoms[![]] ⊨ δ : (I.params ++ (I.ctors s c).ordinaryTele){ls} :=
  Ctx.instL_append .. ▸ (model.ordinary s c).semCtx δ (Reachable.mono hδ fun _ h => h ▸ hp)

theorem ordinary_eq_proof
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Slots ι.nparams)
    (hps : model.atoms[![]] ⊨ vps : I.params{ls})
    (slots : Slots (ι.nparams + (ι.ctors s c).nfields))
    (hslots : Reachable (· = vps) (model.codeOf s c).ordinary slots)
    (f : Fin (ι.ctors s c).nfields)
    (hzero : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0) :
    slots (Fin.natAdd ι.nparams f) = proof := by
  have hrealises := model.ordinarySemCtx (s := s) (c := c) hps hslots
  have hsorted := (soundness model.decls model.rules model.env
    (((model.wf.ctors s c).ordinaryTele_get f).instLevel ls) slots hrealises).mem
  have hslot := hrealises (Fin.natAdd ι.nparams f)
  simp only [Ctx.get_instL, Expr.inst_sort, Expr.denote] at hsorted hslot
  rw [hzero] at hsorted
  exact mem_verum.mp (eq_verum_of_mem hsorted hslot ▸ hslot)

theorem large_ordinary_eq
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (heligible : (I.ctors s c).Eligible I.level)
    (vps : Slots ι.nparams)
    (hps : model.atoms[![]] ⊨ vps : I.params{ls})
    {δ₁ δ₂ : Slots (ι.nparams + (ι.ctors s c).nfields)}
    (h₁ : Reachable (· = vps) (model.codeOf s c).ordinary δ₁)
    (h₂ : Reachable (· = vps) (model.codeOf s c).ordinary δ₂)
    (htarget : model.targetValues s c δ₁ = model.targetValues s c δ₂) :
    δ₁ = δ₂ := by
  funext slot
  cases slot using Fin.addCases with
  | left param =>
    have heq (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
        (hδ : Reachable (· = vps) (model.codeOf s c).ordinary δ) :=
      congrFun (Reachable.base (reach := (· = vps)) hδ) param
    exact (heq δ₁ h₁).trans (heq δ₂ h₂).symm
  | right f =>
    cases heligible.ordinary f with
    | inl hzero =>
      have hz : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0 := by simp [hzero]
      exact (model.ordinary_eq_proof s c vps hps δ₁ h₁ f hz).trans
        (model.ordinary_eq_proof s c vps hps δ₂ h₂ f hz).symm
    | inr hindex =>
      have ⟨index, hindex⟩ := hindex
      have hvar : (I.ctors s c).targetIndices index =
          .var (Fin.natAdd ι.nparams f) := by
        apply Expr.eq_var_of_isVar
        simpa using hindex
      have heq (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
          (hδ : Reachable (· = vps) (model.codeOf s c).ordinary δ) :
          δ (Fin.natAdd ι.nparams f) = model.targetValues s c δ index := by
        rw [← model.targetValues_denotes s c δ
          (Reachable.mono hδ fun _ h => h ▸ hps) index, hvar]
        rfl
      exact (heq δ₁ h₁).trans ((congrFun htarget index).trans (heq δ₂ h₂).symm)

end StrongInductiveModel

end Metalean
