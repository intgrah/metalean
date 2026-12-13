/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Rules.Constructor
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

structure RecSlots (ι : IndSig) (s : Fin ι.nsorts) : Type (u + 1) where
  params : Slots.{u} ι.nparams
  motives : Slots.{u} ι.nsorts
  cases : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)
  indices : Slots.{u} (ι.nindices s)
  major : ZFSet.{u}

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  (model : StrongInductiveModel.{u} E₁ I ls)
  (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
  (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.sortValue s vps vis)
  (hctors : ∀ s c vps vfds vrecFds,
    ε₂ (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds)

include hatoms hsorts hctors in
theorem StrongInductiveModel.stepSound {n : Nat} (γ : Slots n)
    (ps : Fin ι.nparams → Expr ζ₂ 0 n) (ms : Fin ι.nsorts → Expr ζ₂ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₂ 0 n)
    (hps : model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
    (hmins : ∀ s c, ε₂[γ]⟦mins s c⟧ ∈ ε₂[γ]⟦(I.map pre.sigs).caseFnType η ls ps ms s c⟧) :
    StepSound model.codeOf (model.block (ε₂[γ]⟦ps ·⟧))
      (bundleMotive (I.level{ls}.eval ![]) ι.nindices (ε₂[γ]⟦ms ·⟧))
      (I.level{ls}.eval ![]) (ε₂[γ]⟦mins · ·⟧) (ε₂[γ]⟦ps ·⟧) := by
  intro children hsub run hrun s c args ha
  let sig := ι.ctors s c
  let C := I.ctors s c
  let code := model.codeOf s c
  let vps := (ε₂[γ]⟦ps ·⟧)
  let vms := (ε₂[γ]⟦ms ·⟧)
  let values : Slots (ι.ctors s c).nfields := tupleValues sig.nfields (fst args)
  let raw := tupleValues sig.nrecFields (snd args)
  let fields : Slots (ι.ctors s c).nrecFields := fun f => propVal (I.level{ls}.eval ![]) (raw f)
  have ⟨hvalues, ht, _⟩ := CtorCode.mem_argSet.mp ha
  have hraw := (mem_tupleSet.mp ht).1
  have hord := (model.ordinary s c).mapInst pre hatoms
  rw [Ctor.ordinaryTele, Ctor.ordinaryTeleAux_map] at hord
  have hminor := hmins s c
  simp only [Inductive.caseFnType, Inductive.caseTele, Ctor.fieldTele,
    Ctx.pi, Tele.foldr_append] at hminor
  have hfirst := hord.apps_mem_pi_subst ps γ vps hps rfl (values := values)
    (Reachable.mono hvalues fun _ h => h ▸ hps) hminor
  let δ := Fin.append vps values
  let ξ := Fin.append γ values
  have hδ := (model.ordinary s c).semCtx δ (Reachable.mono hvalues fun _ h => h ▸ hps)
  have hrec (f : Fin sig.nrecFields) :
      ε₂[ξ]⟦((C.map pre.sigs).recursive f).instantiatedType η ls
        (fun p => (ps p).wkN sig.nfields) (Fin.append (fun p => (ps p).wkN sig.nfields)
          (Expr.boundVars n sig.nfields 0))⟧ =
      typedRecFieldSet (code.recursive f).tele (code.recursive f).index
        (model.block vps) (I.level{ls}.eval ![]) δ := by
    have h := RecField.type_denotes (C.recursive f)
      pre hatoms (σ := Subst.liftN ps sig.nfields)
      (block := model.block) (level := (I.level{ls}.eval ![]))
      ξ δ hδ (by
        rw [Expr.denote_substLiftN]
        simp [ξ, δ, vps])
      (hsorts _)
    simp only [Subst.liftN_eq_append, δ, sig, Fin.append_left] at h
    exact h
  change _ ∈ ε₂[ξ]⟦(Ctx.ofTypes _).pi ((Ctx.ofTypes _).pi _)⟧ at hfirst
  rw [Expr.denote_pi_ofTypes] at hfirst
  simp only [Fin.castLE_refl] at hfirst
  have hfields (f : Fin sig.nrecFields) :
      fields f ∈ typedRecFieldSet (code.recursive f).tele (code.recursive f).index
        (model.block vps) (I.level{ls}.eval ![]) δ :=
    eraseRecField_mem _ _ (recFieldSet_mono _ _ hsub _ (hraw f))
  have hsecond := Aczel.apps_mem_pis hfirst (values := fields) fun f =>
    (hrec f).symm ▸ hfields f
  rw [Expr.denote_pi_ofTypes] at hsecond
  let ihs : Slots (ι.ctors s c).nrecFields :=
    fun f => recMap (code.recursive f).tele (code.recursive f).index run δ (raw f)
  have hresult := Aczel.apps_mem_pis hsecond (values := ihs) fun f => by
    change _ ∈ ε₂[Fin.append ξ fields]⟦(C.map pre.sigs).ihType ls ps ms f⟧
    let σ := Fin.append (sig.fieldParams ps)
      (sig.fieldOrdinary (n := n))
    apply RecField.recMap_mem_ihType (C.recursive f)
      pre hatoms (Fin.append ξ fields) δ hδ (σ := σ)
      (ms := fun s => ((ms s).wkN sig.nfields).wkN sig.nrecFields)
      (e := sig.fieldRecursive f) (raw := raw f) (level := (I.level{ls}.eval ![]))
      (by
        funext v
        cases v using Fin.addCases <;>
          simp [Expr.denote, σ, δ, ξ, vps, sig, CtorSig.fieldParams, CtorSig.fieldOrdinary])
      (by simp [CtorSig.fieldRecursive, Expr.denote, sig, fields]) (hraw f)
    simpa [ξ, sig] using hrun
  have htarget (i : Fin (ι.nindices s)) :
      ε₂[Fin.append (Fin.append ξ fields) ihs]⟦(C.map pre.sigs).targetIndex ls
        (sig.caseParams ps) sig.caseOrdinary i⟧ = model.targetValues s c δ i := by
    have h := (Expr.denote_map pre.sigs hatoms _ _).trans
      (model.targetValues_denotes s c δ (Reachable.mono hvalues fun _ h => h ▸ hps) i)
    rw [Expr.map_instL] at h
    simp only [Ctor.targetIndex, Expr.denote_subst, Fin.append_comp, CtorSig.caseParams,
      CtorSig.fieldParams, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.var_wkN]
    simp [ξ, sig, Expr.denote, -Expr.denote_instL]
    exact h
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps,
    CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
    CtorSig.fieldParams, CtorSig.fieldOrdinary, CtorSig.fieldRecursive] at hresult
  simp only [ξ, Expr.denote_wkN, Expr.denote, Fin.append_left, Fin.append_right] at hresult
  have hmaj : model.ctorResult s c vps values fields =
      propVal (I.level{ls}.eval ![]) (entryValue (tagOf s c) args) := by
    have h := code.pack_erase (CtorCode.argSet_mono hsub _ _ ha) (I.level{ls}.eval ![]) (tagOf s c)
    simp only [CtorCode.values, Fin.append_right] at h
    exact h
  rw [model.codeOf_targetIndex, entry_eq, bundleMotive_apply, ← hmaj]
  simp only [CtorCode.applyMinor, SemTele.app_eq_apps, CtorCode.values, Fin.append_right]
  change _ ∈ Aczel.app (Aczel.apps (vms s) fun i =>
    ε₂[Fin.append (Fin.append ξ fields) ihs]⟦(C.map pre.sigs).targetIndex ls
      (sig.caseParams ps) sig.caseOrdinary i⟧) (ε₂ (.ctor η s c ls vps values fields)) at hresult
  rw [funext htarget, hctors] at hresult
  exact hresult

namespace StrongInductiveModel

section

variable (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots.{u} ι s)

structure RecArgs : Prop where
  params : model.atoms[![]] ⊨ γ.params : I.params{ls}
  major : γ.major ∈ model.sortValue s γ.params γ.indices
  result : [zf|$(γ.motives s) $(γ.indices)... $(γ.major)] ∈ S_ (l.eval ![])
  step : StepSound model.codeOf (model.block γ.params)
    (bundleMotive (I.level{ls}.eval ![]) ι.nindices γ.motives) (I.level{ls}.eval ![]) γ.cases γ.params

include hatoms hsorts hctors in
theorem recrArgs_reachable {n : Nat} {γ : Slots n} {s : Fin ι.nsorts}
    {ps : Fin ι.nparams → Expr ζ₂ 0 n} {ms : Fin ι.nsorts → Expr ζ₂ 0 n}
    {mins : (target : Fin ι.nsorts) → Fin (ι.nctors target) → Expr ζ₂ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ₂ 0 n} {maj : Expr ζ₂ 0 n}
    (hp : model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
    (hms : ∀ target, ε₂[γ]⟦ms target⟧ ∈ ε₂[γ]⟦(I.map pre.sigs).motiveType η ls ps l target⟧)
    (hmins : ∀ target ctor, ε₂[γ]⟦mins target ctor⟧ ∈
      ε₂[γ]⟦(I.map pre.sigs).caseFnType η ls ps ms target ctor⟧)
    (hi : Reachable (fun vps => model.atoms[![]] ⊨ vps : I.params{ls})
      (Ctx.interpret model.atoms ![] I.params{ls} (I.indices s){ls})
      (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦is ·⟧)))
    (hmaj : ε₂[γ]⟦maj⟧ ∈ ε₂[γ]⟦.ind η s ls ps is⟧) :
    model.RecArgs s l
      (RecSlots.mk (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦ms ·⟧) (ε₂[γ]⟦mins · ·⟧) (ε₂[γ]⟦is ·⟧) ε₂[γ]⟦maj⟧) := by
  let vps := (ε₂[γ]⟦ps ·⟧)
  let vis := (ε₂[γ]⟦is ·⟧)
  have hm : ε₂[γ]⟦maj⟧ ∈ model.sortValue s vps vis := by
    rwa [← hsorts]
  refine ⟨hp, hm, ?_, model.stepSound pre hatoms hsorts hctors γ ps ms mins hp hmins⟩
  have htele := (Realizes.interpret (ν := ![]) I.params{ls} (I.indices s){ls}).mapInst pre hatoms
  have hmot := htele.apps_mem_pi_subst ps γ vps hp rfl hi
    (e := .forallE (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
      fun i => .var (i.natAdd n)) (.sort l)) (hms s)
  simp only [Expr.denote, Expr.denote_wkN, Fin.append_left, Fin.append_right, hsorts] at hmot
  have hresult := Aczel.app_mem hmot hm
  rwa [app_map hm] at hresult

noncomputable def recrMajorOf : ZFSet :=
  propGet (I.level{ls}.eval ![]) (fibreOp (model.block (RecSlots.params γ))
    (sortKey s.val (encode (RecSlots.indices γ)))) (RecSlots.major γ)

noncomputable def recrState : ZFSet :=
  [zf|($(sortKey s.val (encode (RecSlots.indices γ))), $(model.recrMajorOf s γ))]

noncomputable def run : ZFSet → ZFSet :=
  runRec model.codeOf (I.level{ls}.eval ![]) γ.cases γ.params

variable (hγ : model.RecArgs s l γ)

include hγ

theorem recrState_mem : model.recrState s γ ∈ model.block (RecSlots.params γ) :=
  mem_fibre.mp (propGet_mem (level := (I.level{ls}.eval ![])) hγ.major)

theorem propVal_recrMajorOf :
    propVal (I.level{ls}.eval ![]) (model.recrMajorOf s γ) = RecSlots.major γ :=
  propVal_propGet hγ.major

end

theorem run_congr_key
    (hsubsingleton : I.Subsingleton) (hlevel : (I.level{ls}.eval ![]) = 0)
    (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots ι s)
    (hγ : model.RecArgs s l γ)
    {left right : ZFSet}
    (hleft : left ∈ model.block (RecSlots.params γ))
    (hright : right ∈ model.block (RecSlots.params γ))
    (hkeys : fst left = fst right) :
    model.run s γ left = model.run s γ right := by
  have hmaps := model.mapsTo γ.params
  replace hleft := (mem_sep.mp hleft).2
  induction hleft generalizing right with
  | @ctor s₁ c₁ args₁ children hargs₁ hchildren ih =>
    rw [block, ← indSet_unfold hmaps] at hright
    obtain ⟨s₂, c₂, args₂, hargs₂, rfl⟩ := mem_indOp.mp hright
    simp only [entry_eq, fst_pair] at hkeys
    rw [model.codeOf_targetIndex, model.codeOf_targetIndex] at hkeys
    have hk := sortKey_injective hkeys
    obtain rfl : s₁ = s₂ := Fin.ext (congrArg Prod.fst hk)
    obtain rfl : c₁ = c₂ := hsubsingleton.unique s₁ c₁ c₂
    have hfields := model.large_ordinary_eq (hsubsingleton.eligible s₁ c₁) γ.params hγ.params
      (CtorCode.mem_argSet.mp hargs₁).1 (CtorCode.mem_argSet.mp hargs₂).1
      (Encode.injective (congrArg Prod.snd hk))
    rw [run, runRec_iota hargs₁ hchildren, runRec_iota hargs₂ (fun _ h => (mem_sep.mp h).2)]
    unfold run at ih
    rw [hlevel] at ih ⊢
    exact (model.codeOf s₁ c₁).applyMinor_zero_congr
      (fun _ _ _ h₁ h₂ => ih _ h₁ h₂ (by simp)) hargs₁ hargs₂ hfields _

noncomputable def recLeaf (s : Fin ι.nsorts) (γ : RecSlots ι s) : ZFSet :=
  model.run s γ (model.recrState s γ)

theorem recLeaf_mem (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots ι s)
    (hγ : model.RecArgs s l γ) :
    model.recLeaf s γ ∈ [zf|$(γ.motives s) $(γ.indices)... $(γ.major)] := by
  have h := runRec_mem (model.mapsTo γ.params) hγ.step (model.recrState_mem s l γ hγ)
  rw [recrState, bundleMotive_apply, model.propVal_recrMajorOf s l γ hγ] at h
  exact h

theorem recLeaf_iota
    (s : Fin ι.nsorts) (l : Level 0)
    (hallowed : I.RecAllowed ls l) (γ : RecSlots ι s)
    (hγ : model.RecArgs s l γ)
    (c : Fin (ι.nctors s)) {vargs : ZFSet}
    (hargs : vargs ∈ (model.codeOf s c).argSet
      (model.block (RecSlots.params γ)) (RecSlots.params γ))
    (htarget : (model.codeOf s c).targetIndex (RecSlots.params γ) vargs =
      sortKey s.val (encode (RecSlots.indices γ)))
    (hmaj : RecSlots.major γ =
      propVal (I.level{ls}.eval ![]) (entryValue (tagOf s c) vargs)) :
    model.recLeaf s γ =
      (model.codeOf s c).applyMinor (I.level{ls}.eval ![]) (model.run s γ) γ.params
        (γ.cases s c)
        vargs := by
  have hmaps := model.mapsTo (RecSlots.params γ)
  have hstateMem := model.recrState_mem s l γ hγ
  have hentry :
      pair (sortKey s.val (encode (RecSlots.indices γ))) (entryValue (tagOf s c) vargs) ∈
        model.block (RecSlots.params γ) := by
    have h := entry_mem_indSet hmaps hargs
    rwa [htarget] at h
  have hiota := runRec_iota (level := (I.level{ls}.eval ![])) (minors := γ.cases)
    hargs (fun _ h => (mem_sep.mp h).2)
  rw [htarget, entry_eq] at hiota
  rw [recLeaf]
  refine Eq.trans ?_ hiota
  by_cases hresult : l.eval ![] = 0
  · have hsorted := hγ.result
    rw [hresult] at hsorted
    have h := runRec_mem hmaps hγ.step hentry
    rw [bundleMotive_apply, ← hmaj] at h
    exact eq_of_mem_truth hsorted (model.recLeaf_mem s l γ hγ) h
  by_cases hlevel : (I.level{ls}.eval ![]) = 0
  · exact model.run_congr_key
      (hallowed.subsingleton hresult hlevel) hlevel s l γ hγ
      hstateMem hentry (by rw [recrState, fst_pair, fst_pair])
  rw [recrState, show model.recrMajorOf s γ = entryValue (tagOf s c) vargs from by
    have h := model.propVal_recrMajorOf s l γ hγ
    rw [hmaj] at h
    simpa [propVal_of_ne_zero hlevel] using h]
  rfl

end StrongInductiveModel

end Metalean
