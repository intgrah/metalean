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

namespace StrongInductiveModel

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  (model : StrongInductiveModel.{u} E₁ I ls)
  (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
  (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.block vps ⟨s, vis⟩)
  (hctors : ∀ s c vps vfds vrecFds,
    ε₂ (.ctor η s c ls vps vfds vrecFds) =
        propVal (I.level{ls}.eval ![]) (entryValue s c (vfds, vrecFds)))

open scoped Classical in
noncomputable def run (l : Level 0) (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) : ι.Key → ZFSet → ZFSet :=
  if h : l.eval ![] ≠ 0 ∧ Function.Injective (Generated.Frame.node (codes := model.codeOf)
      (block := model.block ps) (γ := ps) (I.level{ls}.eval ![])) then
    Generated.Frame.run mins h.2 (fun _ _ => model.mem_block)
  else fun _ _ => proof

theorem run_eq {l : Level 0} {ps : Slots ι.nparams}
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s))
    (hp : model.atoms[![]] ⊨ ps : I.params{ls})
    (hlarge : l.eval ![] ≠ 0 → I.level{ls}.eval ![] = 0 → I.Subsingleton)
    {s c} {args : (model.codeOf s c).Args}
    (ha : (model.codeOf s c).Valid (model.block ps) ps args) :
    model.run l ps mins ((model.codeOf s c).targetIndex ps args)
      (propVal (I.level{ls}.eval ![]) (entryValue s c args)) =
    propVal (l.eval ![]) ((model.codeOf s c).applyMinor (model.run l ps mins) ps (mins s c) args) := by
  by_cases hl : l.eval ![] = 0
  · simp [run, hl]
  have hi := model.node_injective hp (hlarge hl)
  rw [propVal_of_ne_zero hl, run, dite_eq_left ⟨hl, hi⟩]
  exact Generated.Frame.run_eq hi (fun _ _ => model.mem_block) mins ⟨s, c, args, ha⟩

def StepSound (l : Level 0) (ps : Slots ι.nparams) (ms : Slots ι.nsorts)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) : Prop :=
  ∀ s c (args : (model.codeOf s c).Args),
    (model.codeOf s c).Valid (model.block ps) ps args →
    (∀ p : (model.codeOf s c).Branch (Fin.append ps args.1),
      model.run l ps mins ((model.codeOf s c).childKey p) ((model.codeOf s c).child args.2 p) ∈
        ι.applyMotive ms ((model.codeOf s c).childKey p) ((model.codeOf s c).child args.2 p)) →
    let key := (model.codeOf s c).targetIndex ps args
    let x := propVal (I.level{ls}.eval ![]) (entryValue s c args)
    model.run l ps mins key x =
      (model.codeOf s c).applyMinor (model.run l ps mins) ps (mins s c) args ∧
    model.run l ps mins key x ∈ ι.applyMotive ms key x

include hatoms hsorts hctors in
theorem stepSound {n : Nat} (γ : Slots n) (l : Level 0) (hallowed : I.RecAllowed ls l)
    (ps : Fin ι.nparams → Expr ζ₂ 0 n) (ms : Fin ι.nsorts → Expr ζ₂ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₂ 0 n)
    (hps : model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
    (hms : ∀ s, ε₂[γ]⟦ms s⟧ ∈ ε₂[γ]⟦(I.map pre.sigs).motiveType η ls ps l s⟧)
    (hmins : ∀ s c, ε₂[γ]⟦mins s c⟧ ∈ ε₂[γ]⟦(I.map pre.sigs).caseFnType η ls ps ms s c⟧) :
    model.StepSound l (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦ms ·⟧) (ε₂[γ]⟦mins · ·⟧) := by
  intro s c args ha hrun
  let sig := ι.ctors s c
  let C := I.ctors s c
  let code := model.codeOf s c
  let vps := (ε₂[γ]⟦ps ·⟧)
  let vms := (ε₂[γ]⟦ms ·⟧)
  let values := args.1
  let fields := args.2
  let vmins := (ε₂[γ]⟦mins · ·⟧)
  let run := model.run l vps vmins
  have ⟨hvalues, hfields⟩ := ha
  have hminor := hmins s c
  simp only [Inductive.caseFnType, Inductive.caseTele, Ctor.fieldTele,
    Ctx.pi, Tele.foldr_append, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Inductive.map, ← Ctor.ordinaryTeleAux_map] at hminor
  have hfirst := Ctx.apps_mem_pi_subst (I.ctors s c).ordinaryTele ls hatoms
    ps γ vps hps rfl (values := values) hvalues hminor
  let δ := Fin.append vps values
  let ξ := Fin.append γ values
  have hδ := Reachable.semCtx (Δ := (I.ctors s c).ordinaryTele{ls})
    (Reachable.mono hvalues fun _ h => h ▸ hps)
  have hrec (f : Fin sig.nrecFields) :
      ε₂[ξ]⟦((C.map pre.sigs).recursive f).instantiatedType η ls
        (fun p => (ps p).wkN sig.nfields) (Fin.append (fun p => (ps p).wkN sig.nfields)
          (Expr.boundVars n sig.nfields 0))⟧ =
      recFieldSet (code.recursive f).tele (code.recursive f).index (model.block vps) δ := by
    have h := RecField.type_denotes (C.recursive f)
      pre hatoms (σ := Subst.liftN ps sig.nfields)
      (block := model.block)
      ξ δ hδ (by
        rw [Expr.denote_substLiftN]
        simp [ξ, δ, vps])
      (hsorts _)
    simp only [Subst.liftN_eq_append, δ, sig, Fin.append_left] at h
    exact h
  change _ ∈ ε₂[ξ]⟦(Ctx.ofTypes _).pi ((Ctx.ofTypes _).pi _)⟧ at hfirst
  rw [Expr.denote_pi_ofTypes] at hfirst
  simp only [Fin.castLE_refl] at hfirst
  have hsecond := Aczel.apps_mem_pis hfirst (values := fields) fun f =>
    (hrec f).symm ▸ hfields f
  rw [Expr.denote_pi_ofTypes] at hsecond
  let ihs : Slots (ι.ctors s c).nrecFields :=
    fun f => (code.recursive f).recMap run δ (fields f)
  have hresult := Aczel.apps_mem_pis hsecond (values := ihs) fun f => by
    change _ ∈ ε₂[Fin.append ξ fields]⟦(C.map pre.sigs).ihType ls ps ms f⟧
    let σ := Fin.append (sig.fieldParams ps)
      (sig.fieldOrdinary (n := n))
    apply RecField.recMap_mem_ihType (C.recursive f)
      pre hatoms (Fin.append ξ fields) δ hδ (σ := σ)
      (ms := fun s => ((ms s).wkN sig.nfields).wkN sig.nrecFields)
      (e := sig.fieldRecursive f) (value := fields f)
      (by
        funext v
        cases v using Fin.addCases <;>
          simp [Expr.denote, σ, δ, ξ, vps, sig, CtorSig.fieldParams, CtorSig.fieldOrdinary])
      (by simp [CtorSig.fieldRecursive, Expr.denote, sig, fields])
    intro ξ₁ hξ
    simpa [ξ, sig, CtorCode.child, CtorCode.childKey] using hrun ⟨f, ξ₁, hξ⟩
  have htarget (i : Fin (ι.nindices s)) :
      ε₂[Fin.append (Fin.append ξ fields) ihs]⟦(C.map pre.sigs).targetIndex ls
        (sig.caseParams ps) sig.caseOrdinary i⟧ = model.targetValues s c δ i := by
    have h := Expr.denote_map pre.sigs hatoms (ν := ![]) δ ((C.targetIndices i){ls})
    rw [Expr.map_instL] at h
    simp only [Ctor.targetIndex, Expr.denote_subst, Fin.append_comp, CtorSig.caseParams,
      CtorSig.fieldParams, CtorSig.caseOrdinary, CtorSig.fieldOrdinary, Expr.var_wkN]
    simp [ξ, sig, Expr.denote, -Expr.denote_instL]
    exact h
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps,
    CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive,
    CtorSig.fieldParams, CtorSig.fieldOrdinary, CtorSig.fieldRecursive] at hresult
  simp only [ξ, Expr.denote_wkN, Expr.denote, Fin.append_left, Fin.append_right] at hresult
  change _ ∈ Aczel.app (Aczel.apps (vms s) fun i =>
    ε₂[Fin.append (Fin.append ξ fields) ihs]⟦(C.map pre.sigs).targetIndex ls
      (sig.caseParams ps) sig.caseOrdinary i⟧) (ε₂ (.ctor η s c ls vps values fields)) at hresult
  rw [funext htarget, hctors] at hresult
  have hi := model.targetReachable s c δ (Reachable.mono hvalues fun _ h => h ▸ hps)
  simp only [δ, Fin.append_left] at hi
  have hmot := Ctx.apps_mem_pi_subst (I.indices s) ls hatoms ps γ vps hps rfl
    (Reachable.fixed_append hi)
    (e := .forallE (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
      fun i => .var (i.natAdd n)) (.sort l)) (hms s)
  simp only [Expr.denote, Expr.denote_wkN, Fin.append_left, Fin.append_right, hsorts] at hmot
  have ht := Aczel.app_mem hmot (model.entry_mem_block ha)
  have he := model.run_eq (l := l) vmins hps hallowed.subsingleton ha
  have heq := he.trans (propVal_eq_self_of_mem ht hresult)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact hresult

variable {model} {l : Level 0} {ps : Slots ι.nparams} {ms : Slots ι.nsorts}
  {mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)}

theorem StepSound.mem (h : model.StepSound l ps ms mins) {key : ι.Key} {x : ZFSet}
    (hx : x ∈ model.block ps key) :
    model.run l ps mins key x ∈ ι.applyMotive ms key x := by
  induction model.mem_block.mp hx with
  | ctor ha hc ih =>
    exact (h _ _ _ (ha.valid fun p => model.mem_block.mpr (hc p))
      (fun p => ih p (model.mem_block.mpr (hc p)))).2

theorem StepSound.iota (h : model.StepSound l ps ms mins) {s c}
    {args : (model.codeOf s c).Args}
    (ha : (model.codeOf s c).Valid (model.block ps) ps args) :
    model.run l ps mins ((model.codeOf s c).targetIndex ps args)
      (propVal (I.level{ls}.eval ![]) (entryValue s c args)) =
    (model.codeOf s c).applyMinor (model.run l ps mins) ps (mins s c) args :=
  (h s c args ha fun p => h.mem (ha.child_mem p)).1

end StrongInductiveModel

variable {ζ : Sigs}

inductive Inductive.Sound (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u}) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop where
  | intro {ζ₀ : Sigs} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (pre : E₀.as ⟶ E.as) (model : StrongInductiveModel.{u} E₀ I ls) :
    AtomsMap pre.sigs model.atoms ε →
    (E.get η).block = I.map pre.sigs →
    (∀ s ps is, ε (.ind η s ls ps is) = model.block ps ⟨s, is⟩) →
    (∀ s c ps fs gs, ε (.ctor η s c ls ps fs gs) =
      propVal (I.level{ls}.eval ![]) (entryValue s c (fs, gs))) →
    (∀ s l ps ms cs is a, ε (.recr η s ls l ps ms cs is a) = model.run l ps cs ⟨s, is⟩ a) →
    Inductive.Sound E ε η ls

end Metalean
