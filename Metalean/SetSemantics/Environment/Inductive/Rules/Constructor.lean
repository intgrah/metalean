/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Model
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {n : Nat}
  {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {γ : Slots n}
  {ps : Fin ι.nparams → Expr ζ₂ 0 n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}

namespace StrongInductiveModel

variable (model : StrongInductiveModel.{u} E₁ I ls)

noncomputable def recFieldSet
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (vps : Slots ι.nparams)
    (fieldSlots : Slots (ι.nparams + (ι.ctors s c).nfields)) :=
  typedRecFieldSet ((model.codeOf s c).recursive f).tele ((model.codeOf s c).recursive f).index
    (model.block vps) (I.level{ls}.eval ![]) fieldSlots

section

variable (pre : E₁.as ⟶ E₂.as) (hatoms : AtomsMap pre.sigs model.atoms ε₂)
  (hsorts : ∀ s vps vis, ε₂ (.ind η s ls vps vis) = model.sortValue s vps vis)
  (hparamReach : model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
  (hfieldsReach : Reachable (· = (ε₂[γ]⟦ps ·⟧)) (model.codeOf s c).ordinary
    (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)))

include hatoms in
theorem paramsReachable {ps₂ : Fin ι.nparams → Expr ζ₂ 0 n}
    (hps : ∀ param, ε₂[γ] ⊨ ps param ≡ ps₂ param :
      (I.map pre.sigs).paramType ls ps param) :
    model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls} := by
  intro param
  rw [← Expr.denote_map pre.sigs hatoms, ← Ctx.get_map, Ctx.map_instL,
    ← Expr.denote_subst, Ctx.get_subst _ _ param param.val param.isLt rfl]
  simpa [Inductive.paramType, Inductive.map] using (hps param).mem

include hatoms hparamReach in
theorem fieldSlotsReachable
    {fds₁ : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
    (hfields : ∀ f, ε₂[γ] ⊨ fds f ≡ fds₁ f :
      ((((I.map pre.sigs).ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) :
    Reachable (· = (ε₂[γ]⟦ps ·⟧)) (model.codeOf s c).ordinary
      (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) := by
  have hsourceMap := (model.ordinary s c).mapInst pre hatoms
  simp [Ctor.ordinaryTele] at hsourceMap
  apply Reachable.fixed_append
  apply hsourceMap.reachable_subst ps fds hparamReach
  intro f
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctor.ordinaryTeleAux_entry]
  exact (hfields f).mem

include hatoms hsorts hparamReach hfieldsReach in
theorem recFieldsMem
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n}
    (hrecFields : ∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      (((I.map pre.sigs).ctors s c).recursive f).instantiatedType η
        ls ps (Fin.append ps fds)) :
    ∀ f, ε₂[γ]⟦recFds₁ f⟧ ∈ model.recFieldSet s c f (ε₂[γ]⟦ps ·⟧)
      (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) := by
  intro f
  have hdomain := RecField.type_denotes ((I.ctors s c).recursive f)
    pre hatoms
    (block := model.block) (level := (I.level{ls}.eval ![]))
    (σ := Fin.append ps fds) γ (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧))
    ((model.ordinary s c).semCtx _ (Reachable.mono hfieldsReach fun _ h => h ▸ hparamReach))
    (Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧) (hsorts _)
  simp only [Fin.append_left] at hdomain
  have hmem := (hrecFields f).mem
  simp only [Inductive.map, Ctor.map] at hmem
  rw [hdomain] at hmem
  exact hmem

include hatoms hparamReach hfieldsReach in
theorem targetIndexDenotes (index : Fin (ι.nindices s)) :
    ε₂[γ]⟦((I.map pre.sigs).ctors s c).targetIndex ls ps fds index⟧ =
      model.targetValues s c (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) index := by
  simpa [Inductive.map, Ctor.map, Ctor.targetIndex, StrongInductiveModel.targetValues] using
    (Expr.denote_subst γ (Fin.append ps fds) _).trans
      ((congrArg (fun δ => ε₂[δ]⟦_⟧) (Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧)).trans
        ((Expr.denote_map pre.sigs hatoms _ _).trans (model.targetValues_denotes s c
          (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧))
          (Reachable.mono hfieldsReach fun _ h => h ▸ hparamReach) index)))

include hatoms hsorts in
theorem formation
    (hctors : ∀ s c vps vfds vrecFds,
      ε₂ (.ctor η s c ls vps vfds vrecFds) = model.ctorResult s c vps vfds vrecFds) :
    Inductive.SemFormation ε₂ ![] (I.map pre.sigs) η ls := by
  constructor
  · intro n γ s ps₁ ps₂ is₁ is₂ hps his
    refine ⟨?_, ?_⟩
    · simp only [Expr.denote]
      rw [funext fun p => (hps p).eq, funext fun i => (his i).eq]
    · simp only [Expr.denote, hsorts]
      exact propSet_mem_sort fun _ hk => model.fibre_mem_type _ _ hk
  intro n γ s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ hps hfields hrecFields
  let vps : Slots ι.nparams := (ε₂[γ]⟦ps₁ ·⟧)
  let vfds : Fin (ι.ctors s c).nfields → ZFSet := (ε₂[γ]⟦fds₁ ·⟧)
  let vrecFds : Fin (ι.ctors s c).nrecFields → ZFSet := (ε₂[γ]⟦recFds₁ ·⟧)
  have hparamReach := model.paramsReachable pre hatoms hps
  have hfieldsReach := model.fieldSlotsReachable pre hatoms hparamReach hfields
  refine ⟨?_, ?_⟩
  · simp only [Expr.denote]
    rw [funext fun p => (hps p).eq, funext fun f => (hfields f).eq,
      funext fun f => (hrecFields f).eq]
  · change ε₂ (.ctor η s c ls vps vfds vrecFds) ∈ ε₂ (.ind η s ls vps _)
    rw [hctors, funext fun index =>
      model.targetIndexDenotes pre hatoms hparamReach hfieldsReach index, hsorts]
    have hrec := model.recFieldsMem pre hatoms hsorts hparamReach hfieldsReach hrecFields
    have hentry := entry_mem_indSet (model.mapsTo vps)
      ((model.codeOf s c).pack_mem hfieldsReach hrec)
    rw [model.codeOf_targetIndex, CtorCode.values_pack] at hentry
    exact propVal_mem_propSet (entryValue_mem_fibre hentry)

end

end StrongInductiveModel

end Metalean
