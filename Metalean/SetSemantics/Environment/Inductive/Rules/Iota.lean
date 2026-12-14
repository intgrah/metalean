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

open StrongInductiveModel

variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {η : Head ζ₂ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {n : Nat} {γ : Slots n}

theorem Inductive.Sound.iota (h : Inductive.Sound E₂ ε₂ η ls)
    {l ps ms mins s c fds recFds} :
    (E₂.get η).block.RecAllowed ls l →
    (∀ p, ε₂[γ] ⊨ ps p ≡ ps p : (E₂.get η).block.paramType ls ps p) →
    (∀ s, ε₂[γ] ⊨ ms s ≡ ms s : (E₂.get η).block.motiveType η ls ps l s) →
    (∀ s c, ε₂[γ] ⊨ mins s c ≡ mins s c : (E₂.get η).block.caseFnType η ls ps ms s c) →
    (∀ f, ε₂[γ] ⊨ fds f ≡ fds f : ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f) →
    (∀ f, ε₂[γ] ⊨ recFds f ≡ recFds f :
      ((E₂.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f) →
    ε₂[γ]⟦(E₂.get η).block.iotaLhs η ls l ps ms mins s c fds recFds⟧ =
      ε₂[γ]⟦(E₂.get η).block.iotaRhs η ls l ps ms mins s c fds recFds⟧ := by
  have .intro (I := I) pre model hatoms hb hsorts hctors hrecr := h
  rw [hb]
  intro hallowed hps hms hmins hfields hrecFields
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
  rw [Inductive.iotaLhs, Expr.denote, hrecr, Expr.denote, hctors, ht]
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

end Metalean
