/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Model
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

noncomputable def run (l : Level 0) (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) (key : ι.Key) (x : ZFSet) : ZFSet :=
  propVal (l.eval ![]) (Classical.epsilon (model.Eval ps mins (key, x)))

theorem run_eq {l : Level 0} {ps : Slots ι.nparams}
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s))
    (hp : model.atoms[![]] ⊨ ps : I.params{ls})
    (hlarge : l.eval ![] ≠ 0 → I.level{ls}.eval ![] = 0 → I.Subsingleton)
    {s c} {args : (ι.ctors s c).Args} (ha : model.Valid ps s c args) :
    model.run l ps mins ⟨s, model.targetValues s c (Fin.append ps args.1)⟩
      (propVal (I.level{ls}.eval ![]) (entryValue s c args)) =
    propVal (l.eval ![]) (model.applyMinor ps s c args (mins s c) (model.run l ps mins)) := by
  by_cases hl : l.eval ![] = 0
  · simp [run, hl]
  have eval {key x} (hx : x ∈ model.block ps key) :
      model.Eval ps mins (key, x) (model.run l ps mins key x) := by
    apply model.block_induction hx
    intro s c args ha ih
    rw [run, propVal_of_ne_zero hl]
    exact Classical.epsilon_spec ⟨_, .ctor ⟨s, c, args, ha⟩ (model.run l ps mins) ih⟩
  rw [propVal_of_ne_zero hl]
  exact Eval.unique (model.node_injective hp (hlarge hl)) (eval (model.entry_mem_block ha))
    (.ctor ⟨s, c, args, ha⟩ _ fun f xs hxs => eval (Domains.apps_mem (ha.recursive f) hxs))

noncomputable def minorType (ps : Slots ι.nparams) (ms : Slots ι.nsorts)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : ZFSet :=
  (model.ordinary s c ps).fold Aczel.pi fun values =>
    let δ := Fin.append ps values
    Domains.fold Aczel.pi (fun f _ => model.foldRec s c f δ Aczel.pi
      fun key _ => model.block ps key) fun fields =>
    Domains.fold Aczel.pi (fun f _ => model.foldRec s c f δ Aczel.pi
      fun key xs => ι.applyMotive ms key (Aczel.apps (fields f) xs)) fun _ =>
    ι.applyMotive ms ⟨s, model.targetValues s c δ⟩
      (propVal (I.level{ls}.eval ![]) (entryValue s c (values, fields)))

noncomputable def motiveType (ps : Slots ι.nparams) (l : Level 0) (s : Fin ι.nsorts) : ZFSet :=
  (Ctx.domains model.atoms ![] I.params{ls} (I.indices s){ls} ps).fold Aczel.pi fun is =>
    Aczel.pi (model.block ps ⟨s, is⟩) fun _ => S_ (l.eval ![])

theorem run_mem (l : Level 0) (hallowed : I.RecAllowed ls l)
    {ps : Slots ι.nparams} (ms : Slots ι.nsorts) (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s))
    (hps : model.atoms[![]] ⊨ ps : I.params{ls})
    (hms : ∀ s, ms s ∈ model.motiveType ps l s)
    (hmins : ∀ s c, mins s c ∈ model.minorType ps ms s c)
    {key : ι.Key} {x : ZFSet} (hx : x ∈ model.block ps key) :
    model.run l ps mins key x ∈ ι.applyMotive ms key x := by
  apply model.block_induction hx
  intro s c args ha ih
  have hfields := Domains.apps_mem (Domains.apps_mem (hmins s c) ha.ordinary)
    (xs := args.2) ha.recursive
  have hresult : model.applyMinor ps s c args (mins s c) (model.run l ps mins) ∈
      ι.applyMotive ms ⟨s, model.targetValues s c (Fin.append ps args.1)⟩
        (propVal (I.level{ls}.eval ![]) (entryValue s c args)) := by
    unfold applyMinor
    apply Domains.apps_mem hfields
    exact fun f => Domains.lam_mem_pi (ih f)
  have hδ := hps.append (Δ := (I.ctors s c).ordinaryTele{ls}) ha.ordinary
  have ht := Domains.apps_mem (hms s) (model.targetReachable s c hps hδ)
  have hsort := Aczel.app_mem ht (model.entry_mem_block ha)
  rw [model.run_eq mins hps hallowed.subsingleton ha, propVal_eq_self_of_mem hsort hresult]
  exact hresult

variable {n : Nat} {γ : Slots n} {ps : Fin ι.nparams → Expr ζ₂ 0 n}

include hatoms hsorts in
theorem denote_motiveType (l : Level 0)
    (hps : model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls}) (s : Fin ι.nsorts) :
    ε₂[γ]⟦(I.map pre.sigs).motiveType η ls ps l s⟧ = model.motiveType (ε₂[γ]⟦ps ·⟧) l s := by
  refine (Ctx.denote_pi_subst (I.indices s) ls hatoms ps γ _ hps rfl
    (.forallE (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
      fun i => .var (i.natAdd n)) (.sort l))).trans ?_
  simp [Expr.denote, hsorts, motiveType]

include hatoms hsorts hctors in
theorem denote_caseFnType (ms : Fin ι.nsorts → Expr ζ₂ 0 n)
    (hps : model.atoms[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    ε₂[γ]⟦(I.map pre.sigs).caseFnType η ls ps ms s c⟧ =
      model.minorType (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦ms ·⟧) s c := by
  let sig := ι.ctors s c
  let C := I.ctors s c
  let vps := (ε₂[γ]⟦ps ·⟧)
  simp only [Inductive.caseFnType, Inductive.caseTele, Ctor.fieldTele,
    Ctx.pi, Tele.foldr_append, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    Inductive.map, ← Ctor.ordinaryTeleAux_map]
  change ε₂[γ]⟦(Ctx.substN ps sig.nfields (C.ordinaryTele.map pre.sigs){ls}).pi
    ((Ctx.ofTypes _).pi ((Ctx.ofTypes _).pi _))⟧ = _
  rw [Ctx.denote_pi_subst C.ordinaryTele ls hatoms ps γ vps hps rfl]
  apply Domains.fold_congr Aczel.pi (fun _ _ _ h => Aczel.pi_congr h)
  intro values hv
  let δ := Fin.append vps values
  let ξ := Fin.append γ values
  have hδ := hps.append (Δ := C.ordinaryTele{ls}) hv
  rw [Expr.denote_pi_ofTypes]
  congr 1
  · funext f _
    have h := model.type_denotes pre hatoms (s := s) (c := c)
      (σ := Subst.liftN ps sig.nfields) (γ := ξ) hδ (by
        rw [Expr.denote_substLiftN]
        simp [ξ]) f hsorts
    simp only [Subst.liftN_eq_append, sig, Fin.append_left] at h
    exact h
  funext fields
  rw [Expr.denote_pi_ofTypes]
  congr 1
  · funext f _
    let σ := Fin.append (sig.fieldParams ps) (sig.fieldOrdinary (n := n))
    have hσ : (ε₂[Fin.append ξ fields]⟦σ ·⟧) = δ := by
      simp [σ, Fin.append_comp, δ, ξ, vps, sig, Expr.denote, CtorSig.fieldParams,
        CtorSig.fieldOrdinary]
    change ε₂[Fin.append ξ fields]⟦(C.map pre.sigs).ihType ls ps ms f⟧ = _
    unfold Ctor.ihType Ctor.ihTypeWith RecField.ihType Ctx.pi
    apply model.denote_foldRec pre hatoms hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    intro xs his
    simp [Expr.denote, -Expr.denote_instL, IndSig.applyMotive, index, ξ, CtorSig.fieldRecursive]
    congr 2
    exact funext his
  funext ihs
  have ht := model.targetIndexDenotes pre hatoms (s := s) (c := c)
    (γ := Fin.append (Fin.append ξ fields) ihs)
    (ps := sig.caseParams ps) (fds := sig.caseOrdinary)
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
  simp [CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, CtorSig.fieldParams,
    CtorSig.fieldOrdinary, CtorSig.fieldRecursive, ξ, sig, Expr.denote, hctors, IndSig.applyMotive]
    at ht ⊢
  congr 2
  exact funext ht

end StrongInductiveModel

end Metalean
