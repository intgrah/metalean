/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Constructor
public import Metalean.Syntax.Inductive.LargeElimination

@[expose] public section

universe u

namespace Metalean

open ZFSet

namespace StrongInductiveModel

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel.{u} E₁ I ls)

theorem ordinary_eq_proof
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Slots ι.nparams)
    (hps : model.interp[![]] ⊨ vps : I.params{ls})
    (values : Slots (ι.ctors s c).nfields)
    (hslots : (model.ordinary s c vps).Fits values)
    (f : Fin (ι.ctors s c).nfields)
    (hzero : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0) :
    values f = proof := by
  have hrealises := hps.append (Δ := (I.ctors s c).ordinaryTele{ls}) hslots
  rw [← Ctx.instL_append] at hrealises
  have hsorted := (model.sound
    (((model.wf.ctors s c).ordinaryTele_get f).instLevel ls) _ hrealises).mem
  have hslot := hrealises (Fin.natAdd ι.nparams f)
  simp only [Ctx.get_instL, Expr.inst_sort, Expr.denote] at hsorted hslot
  rw [hzero] at hsorted
  rw [Fin.append_right] at hslot
  exact mem_verum.mp (eq_verum_of_mem hsorted hslot ▸ hslot)

theorem large_ordinary_eq
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (heligible : (I.ctors s c).Eligible I.level)
    (vps : Slots ι.nparams)
    (hps : model.interp[![]] ⊨ vps : I.params{ls})
    {values₁ values₂ : Slots (ι.ctors s c).nfields}
    (h₁ : (model.ordinary s c vps).Fits values₁)
    (h₂ : (model.ordinary s c vps).Fits values₂)
    (htarget : model.targetValues s c (Fin.append vps values₁) =
      model.targetValues s c (Fin.append vps values₂)) :
    values₁ = values₂ := by
  funext f
  cases heligible.ordinary f with
  | inl hzero =>
    have hz : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0 := by simp [hzero]
    exact (model.ordinary_eq_proof s c vps hps _ h₁ f hz).trans
      (model.ordinary_eq_proof s c vps hps _ h₂ f hz).symm
  | inr hindex =>
    have ⟨index, hindex⟩ := hindex
    have hvar : (I.ctors s c).targetIndices index = .var (Fin.natAdd ι.nparams f) := by
      apply Expr.eq_var_of_isVar
      simpa using hindex
    have h := congrFun htarget index
    simpa [targetValues, hvar, Expr.denote] using h

theorem value_injective {ps : Slots ι.nparams} (hp : model.interp[![]] ⊨ ps : I.params{ls})
    (hlarge : I.level{ls}.eval ![] = 0 → I.Subsingleton) (key : ι.Key) :
    Function.Injective (model.value ps (key := key)) := by
  apply IndexedContainer.Tree.injective (C := model.container ps) (model.value ps)
  · rintro ⟨s₁, c₁, values₁, hv₁⟩ ⟨s₂, c₂, values₂, hv₂⟩ ts₁ ts₂ hk hv
    change (⟨s₁, model.targetValues s₁ c₁ (Fin.append ps values₁)⟩ : ι.Key) =
      ⟨s₂, model.targetValues s₂ c₂ (Fin.append ps values₂)⟩ at hk
    have ⟨hs, his⟩ := Sigma.mk.inj hk
    subst s₂
    by_cases hz : I.level{ls}.eval ![] = 0
    · have hsub := hlarge hz
      obtain rfl := hsub.unique s₁ c₁ c₂
      obtain rfl := model.large_ordinary_eq (hsub.eligible s₁ c₁) ps hp hv₁ hv₂ (eq_of_heq his)
      rfl
    · change propVal (I.level{ls}.eval ![]) (entryValue s₁ c₁ (values₁, _)) =
        propVal (I.level{ls}.eval ![]) (entryValue s₁ c₂ (values₂, _)) at hv
      simp only [propVal_of_ne_zero hz] at hv
      have ⟨htag, ha⟩ := pair_inj.mp hv
      obtain rfl := Fin.ext (numeral_injective (pair_inj.mp htag).2)
      obtain rfl := encode_injective (pair_inj.mp ha).1
      rfl
  · intro a ts₁ ts₂ hv p
    by_cases hz : I.level{ls}.eval ![] = 0
    · have he {i} (t : (model.container ps).Tree i) : model.value ps t = proof := by
        cases t
        simp [value, IndexedContainer.value, hz, IndexedContainer.Tree.fold]
      exact (he _).trans (he _).symm
    let xs₁ := fun p => model.value ps (ts₁ p)
    let xs₂ := fun p => model.value ps (ts₂ p)
    change propVal (I.level{ls}.eval ![]) (model.node ps a xs₁) =
      propVal (I.level{ls}.eval ![]) (model.node ps a xs₂) at hv
    simp only [propVal_of_ne_zero hz] at hv
    have he : model.pack ps a xs₁ = model.pack ps a xs₂ :=
      encode_injective (pair_inj.mp (pair_inj.mp hv).2).2
    change xs₁ p = xs₂ p
    rw [← model.apps_pack a xs₁ p, ← model.apps_pack a xs₂ p, he]

noncomputable def applyMinor (ps : Slots ι.nparams) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (args : (ι.ctors s c).Args) (minor : ZFSet) (run : ι.Key → ZFSet → ZFSet) : ZFSet :=
  [zf|minor $(args.1)... $(args.2)...
    $(fun f => model.foldRec s c f (Fin.append ps args.1) Aczel.lam
      fun key xs => run key (Aczel.apps (args.2 f) xs))...]

noncomputable def treeRun (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) {key : ι.Key}
    (t : (model.container ps).Tree key) : ZFSet :=
  IndexedContainer.Tree.rec (C := model.container ps) (motive := fun _ _ => ZFSet) (fun a ts ih =>
    [zf|$(mins a.1 a.2.1) $(a.2.2.val)...
      $(model.pack ps a fun p => model.value ps (ts p))... $(model.pack ps a ih)...]) t

noncomputable def run (level : Nat) (ps : Slots ι.nparams)
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) (key : ι.Key) (x : ZFSet) : ZFSet :=
  propVal level (Function.extend (model.value ps (key := key)) (model.treeRun ps mins) (fun _ => ∅) x)

noncomputable def meaning : ι.Interp :=
  ⟨I.level{ls}.eval ![], model.block, model.run⟩

theorem run_eq {l : Nat} {ps : Slots ι.nparams}
    (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s))
    (hp : model.interp[![]] ⊨ ps : I.params{ls})
    (hlarge : l ≠ 0 → I.level{ls}.eval ![] = 0 → I.Subsingleton)
    {s c} {args : (ι.ctors s c).Args} (ha : model.Valid ps s c args) :
    model.run l ps mins ⟨s, model.targetValues s c (Fin.append ps args.1)⟩
      (propVal (I.level{ls}.eval ![]) (entryValue s c args)) =
    propVal l (model.applyMinor ps s c args (mins s c) (model.run l ps mins)) := by
  by_cases hl : l = 0
  · simp [run, hl]
  have hrun {key} (t : (model.container ps).Tree key) :
      model.run l ps mins key (model.value ps t) = model.treeRun ps mins t := by
    rw [run, propVal_of_ne_zero hl, (model.value_injective hp (hlarge hl) key).extend_apply]
  have ⟨ts, he⟩ := model.exists_children ha
  let a : (model.container ps).Label := ⟨s, c, args.1, ha.ordinary⟩
  let xs := fun p => model.value ps (ts p)
  rw [← he, propVal_of_ne_zero hl]
  refine (hrun (.mk a ts)).trans ?_
  change Aczel.apps _ (model.pack ps a fun p => model.treeRun ps mins (ts p)) = _
  unfold applyMinor
  congr 1
  funext f
  unfold pack foldRec
  apply Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
  intro zs hzs
  rw [dite_eq_left hzs]
  exact (hrun (ts ⟨f, zs, hzs⟩)).symm.trans
    (congrArg (model.run l ps mins _) (model.apps_pack a xs ⟨f, zs, hzs⟩).symm)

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
  (Ctx.domains model.interp ![] I.params{ls} (I.indices s){ls} ps).fold Aczel.pi fun is =>
    Aczel.pi (model.block ps ⟨s, is⟩) fun _ => S_ (l.eval ![])

theorem run_mem (l : Level 0) (hallowed : I.RecAllowed ls l)
    {ps : Slots ι.nparams} (ms : Slots ι.nsorts) (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s))
    (hps : model.interp[![]] ⊨ ps : I.params{ls})
    (hms : ∀ s, ms s ∈ model.motiveType ps l s)
    (hmins : ∀ s c, mins s c ∈ model.minorType ps ms s c)
    {key : ι.Key} {x : ZFSet} (hx : x ∈ model.block ps key) :
    model.run (l.eval ![]) ps mins key x ∈ ι.applyMotive ms key x := by
  apply model.block_induction hx
  intro s c args ha ih
  have hfields := Domains.apps_mem (Domains.apps_mem (hmins s c) ha.ordinary)
    (xs := args.2) ha.recursive
  have hresult : model.applyMinor ps s c args (mins s c) (model.run (l.eval ![]) ps mins) ∈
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

end StrongInductiveModel

end Metalean
