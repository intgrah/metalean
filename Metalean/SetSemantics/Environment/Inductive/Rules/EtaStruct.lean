/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Rules.Iota
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Syntax.Structure.Projection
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

theorem semRules
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
    (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.block vps ⟨s, vis⟩)
    (hctors : ∀ s c vps vfds vrecFds,
      ε₂ (.ctor η s c ls vps vfds vrecFds) =
        propVal (I.level{ls}.eval ![]) (entryValue s c (vfds, vrecFds)))
    (hrecr : ∀ s l vps vms vmins vis vmaj,
      ε₂ (.recr η s ls l vps vms vmins vis vmaj) =
        model.run l vps vmins ⟨s, vis⟩ vmaj) :
    Inductive.SemRules ε₂ ![] (I.map pre.sigs) η ls := by
  refine ⟨model.recursorRules pre hatoms hsorts hctors hrecr, ?_⟩
  intro n γ s c ps is maj hstruct hps hmaj
  let vps : Slots ι.nparams := (ε₂[γ]⟦ps ·⟧)
  let vis := (ε₂[γ]⟦is ·⟧)
  have hmajMem := hmaj.mem
  change ε₂[γ]⟦maj⟧ ∈ ε₂ (.ind η s ls vps vis) at hmajMem
  rw [hsorts] at hmajMem
  have hrebuild : ε₂[γ]⟦hstruct.rebuildTerm η ls ps maj⟧ = ε₂[γ]⟦maj⟧ := by
    simp only [Inductive.IsStructure.rebuildTerm, Expr.denote]
    rw [hctors]
    have ⟨d, args, ha, ht, he⟩ := model.fibre_cases (s := s) hmajMem
    by_cases hlevel : (I.level{ls}.eval ![]) = 0
    · rw [← he, hlevel, propVal_zero, propVal_zero]
    obtain rfl := (hstruct.ctor_unique d).symm
    let vfds := args.1
    have hfields (f) : ε₂[γ]⟦hstruct.projTerm η ls ps f maj⟧ = vfds f := by
      let mot := hstruct.projectionMotives η ls ps f
      let mins := (ε₂[γ]⟦hstruct.projectionCases η ls ps f mot · ·⟧)
      have hp := model.paramsReachable pre hatoms hps
      let l := ((I.ctors s c).ordinary f).level{ls}
      have hiota := model.run_eq (l := l) mins hp (fun _ hz => (hlevel hz).elim) ha
      have hk : (model.codeOf s c).targetIndex vps args = ⟨s, vis⟩ := congrArg (Sigma.mk s) ht
      rw [hk, he, CtorCode.applyMinor,
        Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive),
        Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive)] at hiota
      rw [hstruct.projTerm_eq_recr, Expr.denote, hrecr,
        show (ε₂[γ]⟦hstruct.indices ·⟧) = vis from funext hstruct.no_indices.elim]
      refine hiota.trans ?_
      by_cases hl : l.eval ![] = 0
      · rw [hl, propVal_zero]
        simpa [vfds] using (model.ordinary_eq_proof s c vps hp _ ha.ordinary f hl).symm
      rw [propVal_of_ne_zero hl]
      change Aczel.apps ε₂[γ]⟦hstruct.projectionCases η ls ps f mot s c⟧ vfds = _
      rw [hstruct.projectionCases_self]
      have hden := Ctx.denotes_fold_subst (I.ctors s c).ordinaryTele ls hatoms
        Expr.lam Aczel.lam (fun _ _ _ => rfl)
        (fun _ _ _ h => Aczel.lam_congr h) ps γ vps (model.paramsReachable pre hatoms hps) rfl
        (e := Expr.boundVars n (ι.ctors s c).nfields 0 f)
        (leaf := fun δ => δ (Fin.natAdd ι.nparams f))
        (fun values _ => by simp [Expr.boundVars, Expr.denote])
      rw [Ctor.ordinaryTele, Ctor.ordinaryTeleAux_map] at hden
      refine (congrArg (fun fn => Aczel.apps fn vfds) hden).trans ?_
      simpa [SemTele.app_eq_apps, SemTele.lam, vfds] using
        (Reachable.app_lam (leaf := fun δ => δ (Fin.natAdd ι.nparams f)) ha.ordinary)
    rw [funext hfields, ← he, propVal_of_ne_zero hlevel, propVal_of_ne_zero hlevel]
    exact congrArg (entryValue s c)
      (Prod.ext rfl (funext hstruct.no_recursive.elim))
  exact ⟨hrebuild, hrebuild.symm ▸ hmaj.mem⟩

end StrongInductiveModel

end Metalean
