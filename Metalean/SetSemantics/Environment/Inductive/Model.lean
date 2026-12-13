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

noncomputable def targetValues (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  model.atoms[γ]⟦((I.ctors s c).targetIndices i){ls}⟧

noncomputable abbrev codeOf (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    CtorCode ι where
  nfields := (ι.ctors s c).nfields
  nrecFields := (ι.ctors s c).nrecFields
  ordinary := Ctx.interpret model.atoms ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}
  recursive f := RecField.code model.atoms ls (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls})
    ((I.ctors s c).recursive f)
  target γ := ⟨s, model.targetValues s c γ⟩

theorem targetReachable (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (hγ : Reachable (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (model.codeOf s c).ordinary γ) :
    Reachable (fun ps => model.atoms[![]] ⊨ ps : I.params{ls})
      (Ctx.interpret model.atoms ![] I.params{ls} (I.indices s){ls})
      (Fin.append (fun p => γ (p.castAdd (ι.ctors s c).nfields)) (model.targetValues s c γ)) := by
  apply Ctx.reachable_append _ _ (Reachable.base hγ)
  intro i
  have ht := ((model.wf.ctors s c).targetIndices i).instLevel ls
  rw [Ctx.instL_append] at ht
  have h := (soundness model.decls model.rules model.env ht γ
    (Reachable.semCtx (Δ := (I.ctors s c).ordinaryTele{ls}) hγ)).mem
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry]
  simpa! [Inductive.indexType, Expr.denote_subst, Fin.append_comp, Expr.denote,
    targetValues, Fin.castAdd, Fin.castLE, -Expr.denote_instL] using h

theorem domsIn (k : Nat) (hk : I.level{ls}.eval ![] = k + 1)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : (model.codeOf s c).DomsIn k := by
  let P (l : Level 0) := l.eval ![] ≤ k + 1
  have hlevel {l} (hl : I.LevelOK l) : P l{ls} := by
    unfold P
    rw [← hk, Level.eval_inst, Level.eval_inst]
    exact Level.eval_le_of_imax_le hl (by rw [← Level.eval_inst, hk]; omega)
  have hctor := model.wf.ctors s c
  constructor
  · exact ((hctor.ordinaryTeleAux _ le_rfl).instLevel ls hlevel).domsIn
      model.decls model.rules model.env
  · intro f
    have htele := (hctor.recursive f).tele.instLevel ls hlevel
    rw [Ctx.instL_append] at htele
    exact htele.domsIn model.decls model.rules model.env

noncomputable def block (vps : Slots ι.nparams) : ι.Key → ZFSet :=
  (exists_block model.domsIn vps).choose

theorem mem_block {vps : Slots ι.nparams} {key : ι.Key} {x : ZFSet} :
    x ∈ model.block vps key ↔ Generated model.codeOf (I.level{ls}.eval ![]) vps key x :=
  (exists_block model.domsIn vps).choose_spec.1 key x

theorem entry_mem_block {vps : Slots ι.nparams} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {args : (model.codeOf s c).Args} (ha : (model.codeOf s c).Valid (model.block vps) vps args) :
    propVal (I.level{ls}.eval ![]) (entryValue s c args) ∈
      model.block vps ((model.codeOf s c).targetIndex vps args) :=
  model.mem_block.mpr (.ctor ha.shape fun p => model.mem_block.mp (ha.child_mem p))

theorem fibre_mem_sort (vps : Slots ι.nparams) (key : ι.Key) :
    model.block vps key ∈ S_ (I.level{ls}.eval ![]) :=
  (exists_block model.domsIn vps).choose_spec.2 key

theorem fibre_cases {s : Fin ι.nsorts} {vps : Slots ι.nparams} {vis : Slots (ι.nindices s)}
    {value : ZFSet} (h : value ∈ model.block vps ⟨s, vis⟩) :
    ∃ c args, (model.codeOf s c).Valid (model.block vps) vps args ∧
      model.targetValues s c (Fin.append vps args.1) = vis ∧
      propVal (I.level{ls}.eval ![]) (entryValue s c args) = value := by
  have hx := model.mem_block.mp h
  cases hx with
  | ctor ha hc =>
    exact ⟨_, _, ha.valid (fun p => model.mem_block.mpr (hc p)), rfl, rfl⟩

theorem ordinarySemCtx {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ps : Slots ι.nparams}
    (hp : model.atoms[![]] ⊨ ps : I.params{ls}) {δ : Slots (ι.nparams + (ι.ctors s c).nfields)}
    (hδ : Reachable (· = ps) (model.codeOf s c).ordinary δ) :
    model.atoms[![]] ⊨ δ : (I.params ++ (I.ctors s c).ordinaryTele){ls} :=
  Ctx.instL_append .. ▸ Reachable.semCtx (Δ := (I.ctors s c).ordinaryTele{ls})
    (Reachable.mono hδ fun _ h => h ▸ hp)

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
    {values₁ values₂ : Slots (ι.ctors s c).nfields}
    (h₁ : Reachable (· = vps) (model.codeOf s c).ordinary (Fin.append vps values₁))
    (h₂ : Reachable (· = vps) (model.codeOf s c).ordinary (Fin.append vps values₂))
    (htarget : model.targetValues s c (Fin.append vps values₁) =
      model.targetValues s c (Fin.append vps values₂)) :
    values₁ = values₂ := by
  funext f
  cases heligible.ordinary f with
  | inl hzero =>
    have hz : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0 := by simp [hzero]
    simpa using (model.ordinary_eq_proof s c vps hps _ h₁ f hz).trans
      (model.ordinary_eq_proof s c vps hps _ h₂ f hz).symm
  | inr hindex =>
    have ⟨index, hindex⟩ := hindex
    have hvar : (I.ctors s c).targetIndices index = .var (Fin.natAdd ι.nparams f) := by
      apply Expr.eq_var_of_isVar
      simpa using hindex
    have h := congrFun htarget index
    simpa [targetValues, hvar, Expr.denote] using h

theorem node_injective {ps : Slots ι.nparams} (hp : model.atoms[![]] ⊨ ps : I.params{ls})
    (hlarge : I.level{ls}.eval ![] = 0 → I.Subsingleton) :
    Function.Injective (Generated.Frame.node (codes := model.codeOf) (block := model.block ps)
      (γ := ps) (I.level{ls}.eval ![])) := by
  rintro ⟨s₁, c₁, args₁, ha₁⟩ ⟨s₂, c₂, args₂, ha₂⟩ h
  have ⟨hk, hv⟩ := Prod.mk.inj h
  change (⟨s₁, model.targetValues s₁ c₁ (Fin.append ps args₁.1)⟩ : ι.Key) =
    ⟨s₂, model.targetValues s₂ c₂ (Fin.append ps args₂.1)⟩ at hk
  have ⟨hs, his⟩ := Sigma.mk.inj hk
  subst s₂
  by_cases hz : I.level{ls}.eval ![] = 0
  · have hsub := hlarge hz
    obtain rfl := hsub.unique s₁ c₁ c₂
    have ho := model.large_ordinary_eq (hsub.eligible s₁ c₁) ps hp
      ha₁.ordinary ha₂.ordinary (eq_of_heq his)
    have hr : args₁.2 = args₂.2 := by
      funext f
      have hf := ha₂.recursive f
      rw [← ho] at hf
      refine eq_of_mem_truth ?_ (ha₁.recursive f) hf
      apply SemTele.pi_mem_truth
      intro δ
      have ht := model.fibre_mem_sort ps (((model.codeOf s₁ c₁).recursive f).index δ)
      rw [hz] at ht
      exact ht
    cases Prod.ext ho hr
    rfl
  · simp only [propVal_of_ne_zero hz] at hv
    have ⟨htag, ha⟩ := pair_inj.mp hv
    obtain rfl := Fin.ext (numeral_injective (pair_inj.mp htag).2)
    have ⟨ho, hr⟩ := pair_inj.mp ha
    cases Prod.ext (encode_injective ho) (encode_injective hr)
    rfl

end StrongInductiveModel

end Metalean
