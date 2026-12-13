/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Model
public import Metalean.SetSemantics.Environment.Inductive.Recursor.Evaluation
public import Metalean.SetSemantics.Environment.Inductive.Rules.Constructor
import Metalean.Grind
import Metalean.SetSemantics.Inductive.Constructor
import Metalean.SetSemantics.Environment.Inductive.Recursor.Telescope
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Substitution

public section

universe u

namespace Metalean

open ZFSet

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  (model : StrongInductiveModel.{u} E₁ I ls)

namespace StrongInductiveModel

theorem recursorRules
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
    (hsorts : ∀ s vps vis,
      ε₂ (.ind η s ls vps vis) = model.sortValue s vps vis)
    (hctors : ∀ s c vps vfds vrecFds,
      ε₂ (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds)
    (hrecr : ∀ s l vps vms vmins vis vmaj,
      ε₂ (.recr η s ls l vps vms vmins vis vmaj) = model.recLeaf s
        (RecSlots.mk vps vms vmins vis vmaj)) :
    Inductive.SemRecursor ε₂ ![] (I.map pre.sigs) η ls := by
  have hf := model.formation pre hatoms hsorts hctors
  refine ⟨hf, ?_, ?_⟩
  · intro n γ s u ps₁ ps₂ ms₁ ms₂ cases₁ cases₂ is₁ is₂ maj₁ maj₂ _ hps hms hmins his hmaj
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote]
      rw [funext fun p => (hps p).eq, funext fun s => (hms s).eq,
        funext₂ fun s c => (hmins s c).eq, funext fun i => (his i).eq, hmaj.eq]
    · simp only [Inductive.motiveResult, Expr.denote, Expr.denote_apps, hrecr]
      have hp := model.paramsReachable pre hatoms hps
      have hi := (Realizes.interpret (ν := ![]) I.params{ls} (I.indices s){ls}).mapInst pre hatoms
      exact model.recLeaf_mem s u _
        (model.recrArgs_reachable pre hatoms hsorts hctors u hp (fun i => (hms i).mem)
          (fun i j => (hmins i j).mem)
          (Inductive.indexValuesReachable (I := I.map pre.sigs) hi ps₁ is₁ γ hp
            fun i => ⟨rfl, (his i).mem⟩) hmaj.mem)
  intro n γ l ps ms mins s c fds recFds hallowed hps hms hmins hfields hrecFields
  have hmajInterp := hf.ctor hps hfields hrecFields
  have hparamReach := model.paramsReachable pre hatoms hps
  let vfds : Fin (ι.ctors s c).nfields → ZFSet := (ε₂[γ]⟦fds ·⟧)
  let vrecFds := (ε₂[γ]⟦recFds ·⟧)
  have hfieldsReach := model.fieldSlotsReachable pre hatoms hparamReach hfields
  let outer := RecSlots.mk (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦ms ·⟧) (ε₂[γ]⟦mins · ·⟧)
    (ε₂[γ]⟦((I.map pre.sigs).ctors s c).targetIndex ls ps fds ·⟧)
    ε₂[γ]⟦.ctor η s c ls ps fds recFds⟧
  have ht := model.targetReachable s c _
    (Reachable.mono hfieldsReach fun _ h => h ▸ hparamReach)
  have hindices := funext (model.targetIndexDenotes pre hatoms hparamReach hfieldsReach)
  simp only [Fin.append_left, ← hindices] at ht
  have houter : model.RecArgs s l outer :=
    model.recrArgs_reachable pre hatoms hsorts hctors l hparamReach
      (fun s => (hms s).mem) (fun s c => (hmins s c).mem) ht hmajInterp.mem
  have hrecFieldsMem := model.recFieldsMem pre hatoms hsorts
    hparamReach hfieldsReach hrecFields
  have hargs := (model.codeOf s c).pack_mem hfieldsReach hrecFieldsMem
  have htarget : (model.codeOf s c).targetIndex (ε₂[γ]⟦ps ·⟧)
      (model.ctorArgs s c (ε₂[γ]⟦ps ·⟧) vfds vrecFds) =
      sortKey s.val (encode (RecSlots.indices outer)) := by
    rw [model.codeOf_targetIndex, ctorArgs, CtorCode.values_pack]
    exact congrArg (fun is => sortKey s.val (encode is)) hindices.symm
  have hmajEntry : RecSlots.major outer =
      propVal (I.level{ls}.eval ![]) (entryValue (tagOf s c)
        (model.ctorArgs s c (ε₂[γ]⟦ps ·⟧) vfds vrecFds)) :=
    hctors s c _ vfds vrecFds
  have hleaf := model.recLeaf_iota s l
    ((I.recAllowed_map pre.sigs ls l).mp hallowed) outer houter c hargs htarget hmajEntry
  have hlhsDen : ε₂[γ]⟦(I.map pre.sigs).iotaLhs η ls l ps ms mins s c fds recFds⟧ = _ :=
    (show ε₂[γ]⟦(I.map pre.sigs).iotaLhs η ls l ps ms mins s c fds recFds⟧ =
      model.recLeaf s outer by rw [Inductive.iotaLhs, Expr.denote, hrecr]).trans hleaf
  have hrhsDen : ε₂[γ]⟦(I.map pre.sigs).iotaRhs η ls l ps ms mins s c fds recFds⟧ =
      (model.codeOf s c).applyMinor (I.level{ls}.eval ![]) (model.run s outer) outer.params
        (RecSlots.cases outer s c)
        (model.ctorArgs s c (RecSlots.params outer) vfds vrecFds) := by
    let fieldSlots := Fin.append (RecSlots.params outer) vfds
    have hih (f) : ε₂[γ]⟦(I.map pre.sigs).iotaIHs η ls l ps ms mins
          s c fds recFds f⟧ =
        recMap ((model.codeOf s c).recursive f).tele ((model.codeOf s c).recursive f).index
          (model.run s outer) fieldSlots
          (recoverRecField ((model.codeOf s c).recursive f).tele ((model.codeOf s c).recursive f).index
            (model.block (RecSlots.params outer)) (I.level{ls}.eval ![])
            fieldSlots (vrecFds f)) := by
      let recFd := (I.ctors s c).recursive f
      let code := (model.codeOf s c).recursive f
      let recovered := recoverRecField code.tele code.index (model.block outer.params)
        (I.level{ls}.eval ![]) fieldSlots (vrecFds f)
      have hfields := (model.ordinary s c).semCtx fieldSlots
        (Reachable.mono hfieldsReach fun _ h => h ▸ hparamReach)
      have hσ : (ε₂[γ]⟦Fin.append ps fds ·⟧) = fieldSlots :=
        Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧
      have htele := Realizes.interpret (ε := model.atoms) (ν := ![])
        (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls}) recFd.tele{ls}
      have hden := (htele.mapInst pre hatoms).denotes_fold_subst
        Expr.lam Aczel.lam (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.lam_congr h)
        (Fin.append ps fds) γ fieldSlots hfields hσ
        (e := .recr η ((ι.ctors s c).recursiveTarget f) ls l
          (fun p => (ps p).wkN code.arity) (fun s => (ms s).wkN code.arity)
          (fun s c => (mins s c).wkN code.arity)
          ((recFd.map pre.sigs).instantiatedIndices ls (Fin.append ps fds))
          ((recFds f).applyBound code.arity))
        (leaf := fun final => model.run s outer (pair (code.index final)
          [zf|recovered $(fun i => final (Fin.natAdd (ι.nparams + (ι.ctors s c).nfields) i))...]))
        (fun values hvalues => by
          let final := Fin.append fieldSlots values
          let indices := (model.atoms[final]⟦recFd.indices{ls} ·⟧)
          have heq : model.recLeaf _ (RecSlots.mk outer.params outer.motives outer.cases
              indices (Aczel.apps (vrecFds f) values)) =
              model.run s outer (pair (code.index final) (Aczel.apps recovered values)) := by
            apply congrArg (model.run s outer)
            change pair (code.index final)
              (propGet (I.level{ls}.eval ![]) (fibreOp (model.block outer.params) (code.index final))
                (Aczel.apps (vrecFds f) values)) = _
            simpa only [Fin.append_right] using congrArg (pair (code.index final))
              (recoverRecField_apps (index := code.index) (block := model.block outer.params)
                (level := (I.level{ls}.eval ![])) (value := vrecFds f) hvalues).symm
          have hindices := recFd.instantiatedIndices_denote (ls := ls) pre hatoms hσ values
          simp only [Expr.denote, hindices, hrecr, code, Expr.denote_wkN,
            Expr.denote_applyBound, Fin.append_left, Fin.append_right]
          exact heq)
      simp only [recMap, SemTele.lam, SemTele.app_eq_apps]
      exact hden
    simp only [ctorArgs]
    rw [(model.codeOf s c).applyMinor_pack (model.block outer.params)
      (model.run s outer) (I.level{ls}.eval ![]) outer.params vfds vrecFds
      hrecFieldsMem (outer.cases s c)]
    simp [Inductive.iotaRhs, hih]
    rfl
  refine ⟨hlhsDen.trans hrhsDen.symm, ?_⟩
  simp only [Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.denote,
    Expr.denote_apps, hrecr]
  exact model.recLeaf_mem s l outer houter

end StrongInductiveModel

end Metalean
