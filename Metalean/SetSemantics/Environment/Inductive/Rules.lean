/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Recursor
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Substitution
import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Syntax.Structure.Projection

public section

universe u

namespace Metalean

open CategoryTheory ZFSet StrongInductiveModel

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

theorem Inductive.Sound.map {ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
    {ε : Atom ζ 0 → ZFSet.{u}} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E ε η ls) (pre : E.as ⟶ E₂.as) (ha : AtomsMap pre.sigs ε ε₂) :
    Inductive.Sound E₂ ε₂ (η.map pre.sigs) ls := by
  have .intro p model hε hb hs hc hu := h
  refine .intro (p ≫ pre) model ?_ ?_
    (fun s ps is => (congrFun ha (.ind η s ls ps is)).trans (hs s ps is))
    (fun s c ps fs gs => (congrFun ha (.ctor η s c ls ps fs gs)).trans (hc s c ps fs gs))
    (fun s l ps ms cs is a =>
      (congrFun ha (.recr η s ls l ps ms cs is a)).trans (hu s l ps ms cs is a))
  · simpa [dsimp% Env.forget.map_comp p pre] using hε.trans ha
  · rw [dsimp% (Env.lookup _).naturality_apply pre η, Entry.block_map, hb]
    exact ((Env.forget ⋙ Inductive.functor ι).map_comp_apply p pre _).symm

theorem Inductive.Sound.invert {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {I : Inductive ζ ι} {s : Fin ι.nsorts} {ps : Slots ι.nparams}
    {is : Slots (ι.nindices s)} {a : ZFSet}
    (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = I)
    (hps : ε[![]] ⊨ ps : I.params{ls}) (ha : a ∈ ε (.ind η s ls ps is)) :
    ∃ c, ∃ δ : Slots (ι.nparams + (ι.ctors s c).nfields),
      (∀ i, δ (i.castAdd (ι.ctors s c).nfields) = ps i) ∧
      (ε[![]] ⊨ δ : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      ∀ i, ε[δ]⟦((I.ctors s c).targetIndices i){ls}⟧ = is i := by
  have .intro pre model hε hblock hs _ _ := h
  obtain rfl := hb.symm.trans hblock
  have hp := hps
  simp only [Inductive.map, ← Ctx.map_instL, SemCtx, Ctx.get_map, Expr.denote_map pre.sigs hε] at hp
  rw [hs] at ha
  have ⟨c, args, hargs, hv, _⟩ := model.fibre_cases (s := s) ha
  have hf := hargs.ordinary
  refine ⟨c, Fin.append ps args.1, Fin.append_left ps args.1, ?_, ?_⟩
  · intro v
    have hfield := model.ordinarySemCtx (s := s) (c := c) hp hf v
    rw [← Expr.denote_map pre.sigs hε, ← Ctx.get_map] at hfield
    simpa [Inductive.map, Ctor.map, Field.map] using hfield
  · intro i
    simpa [Inductive.map, Ctor.map, StrongInductiveModel.targetValues] using
      (Expr.denote_map pre.sigs hε _ _).trans (congrFun hv i)

variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {η : Head ζ₂ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {n : Nat} {γ : Slots n}

theorem Inductive.Sound.ctor (h : Inductive.Sound E₂ ε₂ η ls)
    {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} :
    (∀ p, ε₂[γ] ⊨ ps₁ p ≡ ps₂ p : (E₂.get η).block.paramType ls ps₁ p) →
    (∀ f, ε₂[γ] ⊨ fds₁ f ≡ fds₂ f : ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) →
    (∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      ((E₂.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) →
    ε₂[γ] ⊨ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (((E₂.get η).block.ctors s c).targetIndex ls ps₁ fds₁) := by
  have .intro pre model hatoms hb hsorts hctors _ := h
  rw [hb]
  intro hps hfields hrecFields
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
      model.targetIndexDenotes pre hatoms index, hsorts]
    exact model.entry_mem_block (model.ctorValid pre hatoms hsorts
      hparamReach hfieldsReach hrecFields)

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

theorem Inductive.Sound.etaStruct (h : Inductive.Sound E₂ ε₂ η ls) {s c ps is maj} :
    ∀ hstruct : (E₂.get η).block.IsStructure s c,
    (∀ p, ε₂[γ] ⊨ ps p ≡ ps p : (E₂.get η).block.paramType ls ps p) →
    ε₂[γ] ⊨ maj ≡ maj : .ind η s ls ps is →
    ε₂[γ]⟦hstruct.rebuildTerm η ls ps maj⟧ = ε₂[γ]⟦maj⟧ := by
  have .intro (I := I) pre model hatoms hb hsorts hctors hrecr := h
  rw [hb]
  intro hstruct hps hmaj
  let vps : Slots ι.nparams := (ε₂[γ]⟦ps ·⟧)
  let vis := (ε₂[γ]⟦is ·⟧)
  have hmajMem := hmaj.mem
  change ε₂[γ]⟦maj⟧ ∈ ε₂ (.ind η s ls vps vis) at hmajMem
  rw [hsorts] at hmajMem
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

end Metalean
