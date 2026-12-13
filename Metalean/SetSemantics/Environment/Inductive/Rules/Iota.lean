/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Recursor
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
      ε₂ (.ind η s ls vps vis) = model.block vps ⟨s, vis⟩)
    (hctors : ∀ s c vps vfds vrecFds,
      ε₂ (.ctor η s c ls vps vfds vrecFds) =
        propVal (I.level{ls}.eval ![]) (entryValue s c (vfds, vrecFds)))
    (hrecr : ∀ s l vps vms vmins vis vmaj,
      ε₂ (.recr η s ls l vps vms vmins vis vmaj) = model.run l vps vmins ⟨s, vis⟩ vmaj) :
    Inductive.SemRecursor ε₂ ![] (I.map pre.sigs) η ls := by
  have hf := model.formation pre hatoms hsorts hctors
  refine ⟨hf, ?_, ?_⟩
  · intro n γ s u ps₁ ps₂ ms₁ ms₂ cases₁ cases₂ is₁ is₂ maj₁ maj₂ hallowed hps hms hmins his hmaj
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote]
      rw [funext fun p => (hps p).eq, funext fun s => (hms s).eq,
        funext₂ fun s c => (hmins s c).eq, funext fun i => (his i).eq, hmaj.eq]
    · simp only [Expr.denote, Expr.denote_apps, hrecr]
      have hp := model.paramsReachable pre hatoms hps
      have hstep := model.stepSound pre hatoms hsorts hctors γ u
        ((I.recAllowed_map pre.sigs ls u).mp hallowed) ps₁ ms₁ cases₁ hp
        (fun i => (hms i).mem) (fun i j => (hmins i j).mem)
      have hm := hmaj.mem
      simp only [Expr.denote, hsorts] at hm
      exact hstep.mem hm
  intro n γ l ps ms mins s c fds recFds hallowed hps hms hmins hfields hrecFields
  let vps := (ε₂[γ]⟦ps ·⟧)
  have hparamReach := model.paramsReachable pre hatoms hps
  let vfds : Fin (ι.ctors s c).nfields → ZFSet := (ε₂[γ]⟦fds ·⟧)
  let vrecFds := (ε₂[γ]⟦recFds ·⟧)
  have hfieldsReach := model.fieldSlotsReachable pre hatoms hparamReach hfields
  let run := model.run l vps (ε₂[γ]⟦mins · ·⟧)
  have hstep := model.stepSound pre hatoms hsorts hctors γ l
    ((I.recAllowed_map pre.sigs ls l).mp hallowed) ps ms mins hparamReach
    (fun i => (hms i).mem) (fun i j => (hmins i j).mem)
  have ha := model.ctorValid pre hatoms hsorts hparamReach hfieldsReach hrecFields
  have ht := funext (model.targetIndexDenotes pre hatoms
    (s := s) (c := c) (γ := γ) (ps := ps) (fds := fds))
  constructor
  · rw [Inductive.iotaLhs, Expr.denote, hrecr, Expr.denote, hctors, ht]
    refine (hstep.iota ha).trans ?_
    let fieldSlots := Fin.append vps vfds
    have hih (f) : ε₂[γ]⟦(I.map pre.sigs).iotaIHs η ls l ps ms mins
          s c fds recFds f⟧ =
        ((model.codeOf s c).recursive f).recMap run fieldSlots (vrecFds f) := by
      let recFd := (I.ctors s c).recursive f
      let code := (model.codeOf s c).recursive f
      have hfields := Reachable.semCtx (Δ := (I.ctors s c).ordinaryTele{ls})
        (Reachable.mono hfieldsReach fun _ h => h ▸ hparamReach)
      have hσ : (ε₂[γ]⟦Fin.append ps fds ·⟧) = fieldSlots :=
        Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧
      have hden := Ctx.denotes_fold_subst recFd.tele ls hatoms
        Expr.lam Aczel.lam (fun _ _ _ => rfl) (fun _ _ _ h => Aczel.lam_congr h)
        (Fin.append ps fds) γ fieldSlots hfields hσ
        (e := .recr η ((ι.ctors s c).recursiveTarget f) ls l
          (fun p => (ps p).wkN code.arity) (fun s => (ms s).wkN code.arity)
          (fun s c => (mins s c).wkN code.arity)
          ((recFd.map pre.sigs).instantiatedIndices ls (Fin.append ps fds))
          ((recFds f).applyBound code.arity))
        (leaf := fun final => run (code.index final) (SemTele.app code.tele final (vrecFds f)))
        (fun values _ => by
          have hindices := recFd.instantiatedIndices_denote (ls := ls) pre hatoms hσ values
          simp [Expr.denote, hindices, hrecr, code, run, vps, vrecFds, RecField.code,
            SemTele.app_eq_apps, -Expr.denote_instL]
          rfl)
      exact hden
    simp [Inductive.iotaRhs, CtorCode.applyMinor, hih]
    rfl
  · simp only [Inductive.iotaLhs, Inductive.iotaType, Inductive.motiveResult, Expr.denote,
      Expr.denote_apps, hrecr, hctors, ht]
    exact hstep.mem (model.entry_mem_block ha)

end StrongInductiveModel

end Metalean
