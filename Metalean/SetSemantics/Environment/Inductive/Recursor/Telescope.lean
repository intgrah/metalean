/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Recursor.Cases
public import Metalean.SetSemantics.Environment.Inductive.Recursor.Arguments
public import Metalean.SetSemantics.Environment.Inductive.Rules.Constructor
import Metalean.Grind
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Inductive.Recursor
import Metalean.Syntax.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  (model : StrongInductiveModel.{u} E₁ I ls)
  (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
  (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.sortValue s vps vis)
  (hctors : ∀ s c vps vfds vrecFds,
    ε₂ (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds)
  (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots.{u} ι s)

namespace StrongInductiveModel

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

theorem fibre_motive_recrState :
    bundleMotive (I.level{ls}.eval ![]) ι.nindices γ.motives (model.recrState s γ) =
      [zf|$(γ.motives s) $(γ.indices)... $(γ.major)] := by
  rw [recrState, bundleMotive_apply, model.propVal_recrMajorOf s l γ hγ]

end StrongInductiveModel

end Metalean
