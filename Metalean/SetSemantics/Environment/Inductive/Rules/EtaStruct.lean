/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Rules.Iota
import Metalean.SetSemantics.Environment.Inductive.Recursor.Telescope
import Metalean.SetSemantics.Environment.Inductive.Rules.Constructor
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  (model : StrongInductiveModel.{u} E₁ I ls)

namespace StrongInductiveModel

theorem semRules
    (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
    (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.sortValue s vps vis)
    (hctors : ∀ s c vps vfds vrecFds,
      ε₂ (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds)
    (hrecr : ∀ s l vps vms vmins vis vmaj,
      ε₂ (.recr η s ls l vps vms vmins vis vmaj) =
        model.recLeaf s (RecSlots.mk vps vms vmins vis vmaj)) :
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
    by_cases hlevel : (I.level{ls}.eval ![]) = 0
    · rw [sortValue, hlevel] at hmajMem
      have ⟨_, _, hproof⟩ := mem_squash.mp hmajMem
      rw [ctorResult, hlevel, propVal_zero, hproof]
    rw [sortValue, propSet, ite_eq_right hlevel] at hmajMem
    have hx := mem_fibre.mp hmajMem
    rw [block, ← indSet_unfold (model.mapsTo vps)] at hx
    have ⟨t, d, args, ha, he⟩ := mem_indOp.mp hx
    obtain rfl := (hstruct.sort_unique t).symm
    obtain rfl := (hstruct.ctor_unique d).symm
    let vfds := tupleValues (ι.ctors s c).nfields (fst args)
    have ⟨hf, ht, hp⟩ := CtorCode.mem_argSet.mp ha
    have hord := (model.ordinary s c).mapInst pre hatoms
    simp at hord
    have hfields (f) : ε₂[γ]⟦hstruct.projTerm η ls ps f maj⟧ = vfds f := by
      let mot := hstruct.projectionMotives η ls ps f
      let mins := (ε₂[γ]⟦hstruct.projectionCases η ls ps f mot · ·⟧)
      have hiota := runRec_iota (level := I.level{ls}.eval ![]) (minors := mins)
        ha (fun _ h => (mem_sep.mp h).2)
      rw [he, CtorCode.applyMinor, Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive),
        Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive)] at hiota
      rw [hstruct.projTerm_eq_recr, Expr.denote, hrecr,
        show (ε₂[γ]⟦hstruct.indices ·⟧) = vis from funext hstruct.no_indices.elim,
        recLeaf, recrState, recrMajorOf, propGet_of_ne_zero hlevel]
      refine hiota.trans ?_
      change SemTele.app (model.codeOf s c).ordinary (Fin.append vps vfds)
        ε₂[γ]⟦hstruct.projectionCases η ls ps f mot s c⟧ = _
      rw [hstruct.projectionCases_self]
      have hden := hord.denotes_fold_subst Expr.lam Aczel.lam (fun _ _ _ => rfl)
        (fun _ _ _ h => Aczel.lam_congr h) ps γ vps (model.paramsReachable pre hatoms hps) rfl
        (e := Expr.boundVars n (ι.ctors s c).nfields 0 f)
        (leaf := fun δ => δ (Fin.natAdd ι.nparams f))
        (fun values _ => by simp [Expr.boundVars, Expr.denote])
      refine (congrArg (SemTele.app (model.codeOf s c).ordinary (Fin.append vps vfds)) hden).trans ?_
      exact (Reachable.app_lam (leaf := fun δ => δ (Fin.natAdd ι.nparams f)) hf).trans
        (Fin.append_right vps vfds f)
    have htail := (mem_tupleSet.mp ht).2
    rw [tuple_of_isEmpty hstruct.no_recursive] at htail
    rw [funext hfields, ctorResult, propVal_of_ne_zero hlevel, ctorArgs, CtorCode.pack,
      tuple_of_isEmpty hstruct.no_recursive, htail]
    unfold vfds
    rw [hp]
    exact (pair_inj.mp he).2
  exact ⟨hrebuild, hrebuild.symm ▸ hmaj.mem⟩

end StrongInductiveModel

end Metalean
