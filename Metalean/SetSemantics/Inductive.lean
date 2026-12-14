/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.Typing.Inductive
public import Metalean.Typing.InstLevel
public import Metalean.Syntax.Sig
public import Metalean.SetTheory.ZFC.IndexedW
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Inductive.Recursor.Substitution
import Metalean.Syntax.Structure.Projection
import Metalean.Syntax.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev CtorSig.Args {nsorts : Nat} (sig : CtorSig nsorts) :=
  Slots.{u} sig.nfields × Slots.{u} sig.nrecFields

noncomputable def IndSig.applyMotive (ι : IndSig) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... value]

section

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0}

structure StrongInductiveModel (E₁ : Env ζ₁) (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level 0) where
  interp : SemEnv.{u} ζ₁ 0
  env : EnvWF E₁
  wf : InductiveWF E₁ I
  sound : SemSound E₁ interp ![]

namespace StrongInductiveModel

variable (model : StrongInductiveModel.{u} E₁ I ls)

noncomputable def targetValues (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  model.interp[γ]⟦((I.ctors s c).targetIndices i){ls}⟧

noncomputable abbrev ordinary (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
  Ctx.domains model.interp ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}

noncomputable abbrev recursive (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :=
  Ctx.domains model.interp ![] (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls})
    ((I.ctors s c).recursive f).tele{ls}

noncomputable def index (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (xs : Slots ((ι.ctors s c).recursiveArity f)) : ι.Key :=
  ⟨(ι.ctors s c).recursiveTarget f,
    (model.interp[Fin.append δ xs]⟦((I.ctors s c).recursive f).indices{ls} ·⟧)⟩

noncomputable abbrev container (ps : Slots ι.nparams) : IndexedContainer ι.Key where
  Label := (s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) × Subtype (model.ordinary s c ps).Fits
  Branch a := (f : Fin (ι.ctors a.1 a.2.1).nrecFields) ×
    Subtype (model.recursive a.1 a.2.1 f (Fin.append ps a.2.2.val)).Fits
  target a := ⟨a.1, model.targetValues a.1 a.2.1 (Fin.append ps a.2.2.val)⟩
  index a p := model.index a.1 a.2.1 p.1 (Fin.append ps a.2.2.val) p.2.val

open scoped Classical in
noncomputable def pack (ps : Slots ι.nparams) (a : (model.container ps).Label)
    (children : (model.container ps).Branch a → ZFSet) : Slots (ι.ctors a.1 a.2.1).nrecFields :=
  fun f =>
    let D := model.recursive a.1 a.2.1 f (Fin.append ps a.2.2.val)
    D.fold Aczel.lam fun xs => if h : D.Fits xs then children ⟨f, xs, h⟩ else ∅

noncomputable def node (ps : Slots ι.nparams) (a : (model.container ps).Label)
    (children : (model.container ps).Branch a → ZFSet) : ZFSet :=
  entryValue a.1 a.2.1 (a.2.2.val, model.pack ps a children)

noncomputable abbrev value (ps : Slots ι.nparams) {key : ι.Key}
    (t : (model.container ps).Tree key) : ZFSet :=
  (model.container ps).value (I.level{ls}.eval ![]) (model.node ps) t

theorem domsIn (k : Nat) (hk : I.level{ls}.eval ![] = k + 1)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (∀ γ, (model.ordinary s c γ).Bounded (U_ k)) ∧
    (∀ f δ, (model.recursive s c f δ).Bounded (U_ k)) := by
  let P (l : Level 0) := l.eval ![] ≤ k + 1
  have hlevel {l} (hl : I.LevelOK l) : P l{ls} := by
    unfold P
    rw [← hk, Level.eval_inst, Level.eval_inst]
    exact Level.eval_le_of_imax_le hl (by rw [← Level.eval_inst, hk]; omega)
  have hctor := model.wf.ctors s c
  constructor
  · exact ((hctor.ordinaryTeleAux _ le_rfl).instLevel ls hlevel).domsIn
      model.sound
  · intro f
    have htele := (hctor.recursive f).tele.instLevel ls hlevel
    rw [Ctx.instL_append] at htele
    exact htele.domsIn model.sound

theorem exists_fibre (ps : Slots ι.nparams) (key : ι.Key) :
    ∃ X ∈ S_ (I.level{ls}.eval ![]), ∀ x, x ∈ X ↔
      ∃ t : (model.container ps).Tree key, model.value ps t = x := by
  apply (model.container ps).exists_fibre _ (model.node ps)
  · intro n hn
    have hdoms := model.domsIn n hn
    have hκ := Cardinal.inaccessible_isInaccessible.{u} n
    constructor
    · simp only [Cardinal.mk_sigma]
      refine Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le) fun s => ?_
      exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
        fun c => Domains.card_lt hκ ((hdoms s c).1 ps)
    · intro a
      rw [Cardinal.mk_sigma]
      exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
        (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
        fun f => Domains.card_lt hκ ((hdoms a.1 a.2.1).2 f (Fin.append ps a.2.2.val))
  · intro n hn a xs hxs
    have hd := model.domsIn n hn a.1 a.2.1
    refine pair_mem_type (pair_mem_type (numeral_mem_type n _) (numeral_mem_type n _))
      (pair_mem_type (encode_mem_type fun f => ?_) (encode_mem_type fun f => ?_))
    · exact a.2.2.property.mem_type (hd.1 ps) f
    · refine Domains.lam_mem_type (hd.2 f _) fun δ hδ => ?_
      rw [dite_eq_left hδ]
      exact hxs ⟨f, δ, hδ⟩

noncomputable def block (ps : Slots ι.nparams) (key : ι.Key) : ZFSet :=
  (model.exists_fibre ps key).choose

theorem mem_block {ps : Slots ι.nparams} {key : ι.Key} {x : ZFSet} :
    x ∈ model.block ps key ↔ ∃ t : (model.container ps).Tree key, model.value ps t = x :=
  (model.exists_fibre ps key).choose_spec.2 x

theorem fibre_mem_sort (ps : Slots ι.nparams) (key : ι.Key) :
    model.block ps key ∈ S_ (I.level{ls}.eval ![]) :=
  (model.exists_fibre ps key).choose_spec.1

section

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ps : Slots ι.nparams}

noncomputable def foldRec (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet) : ZFSet :=
  (model.recursive s c f δ).fold F fun xs => leaf (model.index s c f δ xs) xs

structure Valid (model : StrongInductiveModel.{u} E₁ I ls) (ps : Slots ι.nparams)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (args : (ι.ctors s c).Args) : Prop where
  ordinary : (model.ordinary s c ps).Fits args.1
  recursive : ∀ f, args.2 f ∈ model.foldRec s c f (Fin.append ps args.1) Aczel.pi
    (fun key _ => model.block ps key)

theorem apps_pack (a : (model.container ps).Label)
    (xs : (model.container ps).Branch a → ZFSet) (p : (model.container ps).Branch a) :
    Aczel.apps (model.pack ps a xs p.1) p.2.val = xs p := by
  simp [pack, p.2.property.apps_lam, p.2.property]

theorem exists_children {args : (ι.ctors s c).Args} (ha : model.Valid ps s c args) :
    let a : (model.container ps).Label := ⟨s, c, args.1, ha.ordinary⟩
    ∃ ts : (p : (model.container ps).Branch a) →
      (model.container ps).Tree ((model.container ps).index a p),
      (args.1, model.pack ps a (fun p => model.value ps (ts p))) = args := by
  intro a
  have h (p : (model.container ps).Branch a) :=
    model.mem_block.mp (Domains.apps_mem (ha.recursive p.1) p.2.property)
  refine ⟨fun p => (h p).choose, Prod.ext rfl (funext fun f => ?_)⟩
  refine Eq.trans ?_ (Domains.lam_apps (ha.recursive f))
  unfold pack
  apply Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
  intro xs hxs
  rw [dite_eq_left hxs]
  exact (h ⟨f, xs, hxs⟩).choose_spec

theorem entry_mem_block {args : (ι.ctors s c).Args} (ha : model.Valid ps s c args) :
    propVal (I.level{ls}.eval ![]) (entryValue s c args) ∈
      model.block ps ⟨s, model.targetValues s c (Fin.append ps args.1)⟩ := by
  have ⟨ts, he⟩ := model.exists_children ha
  refine model.mem_block.mpr ⟨.mk (C := model.container ps) ⟨s, c, args.1, ha.ordinary⟩ ts, ?_⟩
  exact congrArg (fun args => propVal (I.level{ls}.eval ![]) (entryValue s c args)) he

theorem block_induction {P : ι.Key → ZFSet → Prop} {key : ι.Key} {x : ZFSet}
    (hx : x ∈ model.block ps key)
    (ctor : ∀ s c args, model.Valid ps s c args →
      (∀ f xs, (model.recursive s c f (Fin.append ps args.1)).Fits xs →
        P (model.index s c f (Fin.append ps args.1) xs) (Aczel.apps (args.2 f) xs)) →
      P ⟨s, model.targetValues s c (Fin.append ps args.1)⟩
        (propVal (I.level{ls}.eval ![]) (entryValue s c args))) :
    P key x := by
  replace hx := model.mem_block.mp hx
  obtain ⟨t, rfl⟩ := hx
  induction t with
  | mk a ts ih =>
    let xs := fun p => model.value ps (ts p)
    refine ctor a.1 a.2.1 (a.2.2.val, model.pack ps a xs) ⟨a.2.2.property, fun f => ?_⟩ ?_
    · unfold foldRec pack
      apply Domains.lam_mem_pi
      intro ys hys
      rw [dite_eq_left hys]
      exact model.mem_block.mpr ⟨ts ⟨f, ys, hys⟩, rfl⟩
    · intro f ys hys
      exact (model.apps_pack a xs ⟨f, ys, hys⟩).symm ▸ ih ⟨f, ys, hys⟩

theorem targetReachable (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {ps : Slots ι.nparams} {values : Slots (ι.ctors s c).nfields}
    (hp : model.interp[![]] ⊨ ps : I.params{ls})
    (hδ : model.interp[![]] ⊨ Fin.append ps values :
      (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls})) :
    (Ctx.domains model.interp ![] I.params{ls} (I.indices s){ls} ps).Fits
      (model.targetValues s c (Fin.append ps values)) := by
  intro i
  have ht := ((model.wf.ctors s c).targetIndices i).instLevel ls
  rw [Ctx.instL_append] at ht
  have h := (model.sound ht _ hδ).mem
  simp only [Ctx.domains, ite_eq_left hp]
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry]
  simpa! [Inductive.indexType, Expr.denote_subst, Fin.append_comp, Expr.denote, targetValues,
    show (fun i : Fin ι.nparams => Fin.append ps values ⟨i.val, by omega⟩) = ps from
      funext (Fin.append_left ps values), -Expr.denote_instL] using h

theorem fibre_cases {vps : Slots ι.nparams} {key : ι.Key}
    {value : ZFSet} (h : value ∈ model.block vps key) :
    ∃ c args, model.Valid vps key.1 c args ∧
      model.targetValues key.1 c (Fin.append vps args.1) = key.2 ∧
      propVal (I.level{ls}.eval ![]) (entryValue key.1 c args) = value := by
  apply model.block_induction h
  exact fun _ c args ha _ => ⟨c, args, ha, rfl, rfl⟩

end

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

variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : SemEnv.{u} ζ₂ 0}
  {η : Head ζ₂ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (pre : E₁.as ⟶ E₂.as) (hmap : SemEnv.Agrees pre.sigs model.interp ε₂)
  {n : Nat} {γ : Slots n}

section

variable {ps : Slots ι.nparams} {values : Slots (ι.ctors s c).nfields}
  {σ : Subst ζ₂ 0 (ι.nparams + (ι.ctors s c).nfields) n}
  (hδ : model.interp[![]] ⊨ Fin.append ps values :
    (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls}))
  (hσ : (ε₂[γ]⟦σ ·⟧) = Fin.append ps values)

include hmap hδ hσ in
theorem denote_foldRec (f : Fin (ι.ctors s c).nrecFields)
    (K : {n : Nat} → Expr ζ₂ 0 n → Expr ζ₂ 0 (n + 1) → Expr ζ₂ 0 n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e,
      ε₂[γ]⟦K t e⟧ = F ε₂[γ]⟦t⟧ (fun x => ε₂[γ.snoc x]⟦e⟧))
    {e : Expr ζ₂ 0 (n + (ι.ctors s c).recursiveArity f)}
    {leaf : ι.Key → Slots ((ι.ctors s c).recursiveArity f) → ZFSet}
    (he : ∀ xs, (∀ i,
        ε₂[Fin.append γ xs]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedIndices ls σ i⟧ =
        model.interp[Fin.append (Fin.append ps values) xs]⟦(((I.ctors s c).recursive f).indices i){ls}⟧) →
      ε₂[Fin.append γ xs]⟦e⟧ = leaf (model.index s c f (Fin.append ps values) xs) xs) :
    ε₂[γ]⟦Tele.foldr K e ((((I.ctors s c).recursive f).map pre.sigs).instantiatedTelescope ls σ)⟧ =
      model.foldRec s c f (Fin.append ps values) F leaf := by
  refine Ctx.denotes_fold_subst ((I.ctors s c).recursive f).tele ls hmap K F hK
    σ γ _ hδ hσ (e := e) fun xs => he xs fun i => ?_
  rw [RecField.instantiatedIndices, Expr.denote_substLiftN_append, hσ]
  simp only [RecField.map]
  rw [← Expr.map_instL]
  exact Expr.denote_map pre.sigs hmap _ _

include hmap hδ hσ in
theorem type_denotes (f : Fin (ι.ctors s c).nrecFields)
    (hdecl : ε₂.get η ls = model.meaning) :
    ε₂[γ]⟦(((I.ctors s c).recursive f).map pre.sigs).instantiatedType η ls
      (fun p => σ (p.castAdd (ι.ctors s c).nfields)) σ⟧ =
    model.foldRec s c f (Fin.append ps values) Aczel.pi (fun key _ => model.block ps key) := by
  unfold RecField.instantiatedType Ctx.pi
  apply model.denote_foldRec pre hmap hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
  intro xs his
  have hp (p : Fin ι.nparams) : ε₂[γ]⟦σ (p.castAdd (ι.ctors s c).nfields)⟧ = ps p :=
    (congrFun hσ _).trans (Fin.append_left ps values p)
  simp [Expr.denote, hp, hdecl, meaning, his, index, -Expr.denote_instL]

end

variable {ps : Fin ι.nparams → Expr ζ₂ 0 n}
  {fds : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
  (hdecl : ε₂.get η ls = model.meaning)
  (hparamReach : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
  (hfieldsReach : (model.ordinary s c (ε₂[γ]⟦ps ·⟧)).Fits (ε₂[γ]⟦fds ·⟧))

include hmap in
theorem paramsReachable {ps₂ : Fin ι.nparams → Expr ζ₂ 0 n}
    (hps : ∀ param, ε₂[γ] ⊨ ps param ≡ ps₂ param :
      (I.map pre.sigs).paramType ls ps param) :
    model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls} := by
  intro param
  rw [← Expr.denote_map pre.sigs hmap, ← Ctx.get_map, Ctx.map_instL,
    ← Expr.denote_subst, Ctx.get_subst _ _ param param.val param.isLt rfl]
  simpa [Inductive.paramType, Inductive.map] using (hps param).mem

include hmap hparamReach in
theorem fieldSlotsReachable
    {fds₁ : Fin (ι.ctors s c).nfields → Expr ζ₂ 0 n}
    (hfields : ∀ f, ε₂[γ] ⊨ fds f ≡ fds₁ f :
      ((((I.map pre.sigs).ctors s c).ordinary f).type{ls}).subst
        (Fin.append ps fun previous : Fin f.val =>
          fds (previous.castLE f.isLt.le))) :
    (model.ordinary s c (ε₂[γ]⟦ps ·⟧)).Fits (ε₂[γ]⟦fds ·⟧) := by
  intro f
  simp only [Ctx.domains, ite_eq_left hparamReach]
  rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries, ← Expr.denote_map pre.sigs hmap,
    Expr.map_instL]
  have hf := (hfields f).mem
  rw [Expr.denote_subst, Fin.append_comp] at hf
  exact hf

include hmap hdecl hparamReach hfieldsReach in
theorem ctorValid
    {recFds₁ recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ₂ 0 n}
    (hrecFields : ∀ f, ε₂[γ] ⊨ recFds₁ f ≡ recFds₂ f :
      (((I.map pre.sigs).ctors s c).recursive f).instantiatedType η
        ls ps (Fin.append ps fds)) :
    model.Valid (ε₂[γ]⟦ps ·⟧) s c
      ((ε₂[γ]⟦fds ·⟧), (ε₂[γ]⟦recFds₁ ·⟧)) := by
  refine ⟨hfieldsReach, fun f => ?_⟩
  have hdomain := model.type_denotes pre hmap (s := s) (c := c)
    (σ := Fin.append ps fds) (γ := γ)
    (hparamReach.append (Δ := (I.ctors s c).ordinaryTele{ls}) hfieldsReach)
    (Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧) f hdecl
  simp only [Fin.append_left] at hdomain
  have hmem := (hrecFields f).mem
  simp only [Inductive.map, Ctor.map] at hmem
  rw [hdomain] at hmem
  exact hmem

include hmap in
theorem targetIndexDenotes (index : Fin (ι.nindices s)) :
    ε₂[γ]⟦((I.map pre.sigs).ctors s c).targetIndex ls ps fds index⟧ =
      model.targetValues s c (Fin.append (ε₂[γ]⟦ps ·⟧) (ε₂[γ]⟦fds ·⟧)) index := by
  simp only [Inductive.map, Ctor.map, Ctor.targetIndex, Expr.denote_subst, Fin.append_comp,
    ← Expr.map_instL]
  exact Expr.denote_map pre.sigs hmap _ _

include hmap hdecl in
theorem denote_motiveType (l : Level 0)
    (hps : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls}) (s : Fin ι.nsorts) :
    ε₂[γ]⟦(I.map pre.sigs).motiveType η ls ps l s⟧ = model.motiveType (ε₂[γ]⟦ps ·⟧) l s := by
  refine (Ctx.denote_pi_subst (I.indices s) ls hmap ps γ _ hps rfl
    (.forallE (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
      fun i => .var (i.natAdd n)) (.sort l))).trans ?_
  simp [Expr.denote, hdecl, meaning, motiveType]

include hmap hdecl in
theorem denote_caseFnType (ms : Fin ι.nsorts → Expr ζ₂ 0 n)
    (hps : model.interp[![]] ⊨ (ε₂[γ]⟦ps ·⟧) : I.params{ls})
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
  rw [Ctx.denote_pi_subst C.ordinaryTele ls hmap ps γ vps hps rfl]
  apply Domains.fold_congr Aczel.pi (fun _ _ _ h => Aczel.pi_congr h)
  intro values hv
  let δ := Fin.append vps values
  let ξ := Fin.append γ values
  have hδ := hps.append (Δ := C.ordinaryTele{ls}) hv
  rw [Expr.denote_pi_ofTypes]
  congr 1
  · funext f _
    have h := model.type_denotes pre hmap (s := s) (c := c)
      (σ := Subst.liftN ps sig.nfields) (γ := ξ) hδ (by
        rw [Expr.denote_substLiftN]
        simp [ξ]) f hdecl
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
    apply model.denote_foldRec pre hmap hδ hσ f Expr.forallE Aczel.pi (fun _ _ _ => rfl)
    intro xs his
    simp [Expr.denote, -Expr.denote_instL, IndSig.applyMotive, index, ξ, CtorSig.fieldRecursive]
    congr 2
    exact funext his
  funext ihs
  have ht := model.targetIndexDenotes pre hmap (s := s) (c := c)
    (γ := Fin.append (Fin.append ξ fields) ihs)
    (ps := sig.caseParams ps) (fds := sig.caseOrdinary)
  simp only [Inductive.caseType, Inductive.motiveResult, Expr.denote, Expr.denote_apps]
  simp [CtorSig.caseParams, CtorSig.caseOrdinary, CtorSig.caseRecursive, CtorSig.fieldParams,
    CtorSig.fieldOrdinary, CtorSig.fieldRecursive, ξ, sig, Expr.denote, hdecl, meaning,
    IndSig.applyMotive]
    at ht ⊢
  congr 2
  exact funext ht

end StrongInductiveModel

end

open CategoryTheory StrongInductiveModel

variable {ζ : Sigs}

inductive Inductive.Sound (E : Env ζ) (ε : SemEnv.{u} ζ 0) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop where
  | intro {ζ₀ : Sigs} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (pre : E₀.as ⟶ E.as) (model : StrongInductiveModel.{u} E₀ I ls) :
    SemEnv.Agrees pre.sigs model.interp ε →
    (E.get η).block = I.map pre.sigs →
    ε.get η ls = model.meaning →
    Inductive.Sound E ε η ls

theorem Inductive.Sound.map {ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
    {ε : SemEnv.{u} ζ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E ε η ls) (pre : E.as ⟶ E₂.as) (ha : SemEnv.Agrees pre.sigs ε ε₂) :
    Inductive.Sound E₂ ε₂ (η.map pre.sigs) ls := by
  have .intro p model hε hb hdecl := h
  refine .intro (p ≫ pre) model ?_ ?_ ((ha η ls).trans hdecl)
  · rw [dsimp% Env.forget.map_comp p pre]
    exact hε.trans ha
  · rw [dsimp% (Env.lookup _).naturality_apply pre η, Entry.block_map, hb]
    exact ((Env.forget ⋙ Inductive.functor ι).map_comp_apply p pre _).symm

theorem Inductive.Sound.invert {E : Env ζ} {ε : SemEnv.{u} ζ 0}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {I : Inductive ζ ι} {s : Fin ι.nsorts} {ps : Slots ι.nparams}
    {is : Slots (ι.nindices s)} {a : ZFSet}
    (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = I)
    (hps : ε[![]] ⊨ ps : I.params{ls}) (ha : a ∈ (ε.get η ls).block ps ⟨s, is⟩) :
    ∃ c, ∃ δ : Slots (ι.nparams + (ι.ctors s c).nfields),
      (∀ i, δ (i.castAdd (ι.ctors s c).nfields) = ps i) ∧
      (ε[![]] ⊨ δ : (I.params ++ (I.ctors s c).ordinaryTele){ls}) ∧
      ∀ i, ε[δ]⟦((I.ctors s c).targetIndices i){ls}⟧ = is i := by
  have .intro (I := I₀) pre model hε hblock hdecl := h
  obtain rfl := hb.symm.trans hblock
  have hp := hps
  simp only [Inductive.map, ← Ctx.map_instL, SemCtx, Ctx.get_map, Expr.denote_map pre.sigs hε] at hp
  rw [hdecl] at ha
  have ⟨c, args, hargs, hv, _⟩ := model.fibre_cases ha
  have hf := SemCtx.append (Δ := (I₀.ctors s c).ordinaryTele{ls}) hp hargs.ordinary
  rw [← Ctx.instL_append] at hf
  refine ⟨c, Fin.append ps args.1, Fin.append_left ps args.1, ?_, ?_⟩
  · intro v
    have hfield := hf v
    rw [← Expr.denote_map pre.sigs hε, ← Ctx.get_map] at hfield
    simpa [Inductive.map, Ctor.map, Field.map] using hfield
  · intro i
    simpa [Inductive.map, Ctor.map, StrongInductiveModel.targetValues] using
      (Expr.denote_map pre.sigs hε _ _).trans (congrFun hv i)

variable {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : SemEnv.{u} ζ₂ 0}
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
  have .intro pre model hmap hb hdecl := h
  rw [hb]
  intro hps hfields hrecFields
  have hparamReach := model.paramsReachable pre hmap hps
  have hfieldsReach := model.fieldSlotsReachable pre hmap hparamReach hfields
  refine ⟨?_, ?_⟩
  · simp only [Expr.denote]
    rw [funext fun f => (hfields f).eq, funext fun f => (hrecFields f).eq]
  · simp only [Expr.denote, hdecl]
    rw [funext fun index => model.targetIndexDenotes pre hmap index]
    exact model.entry_mem_block (model.ctorValid pre hmap hdecl
      hparamReach hfieldsReach hrecFields)

theorem Inductive.Sound.iota (h : Inductive.Sound E₂ ε₂ η ls)
    {l ps ms mins s c fds recFds} :
    (E₂.get η).block.RecAllowed ls l →
    (∀ p, ε₂[γ] ⊨ ps p ≡ ps p : (E₂.get η).block.paramType ls ps p) →
    (∀ f, ε₂[γ] ⊨ fds f ≡ fds f : ((E₂.get η).block.ctors s c).ordinaryFieldExpr ls ps fds f) →
    (∀ f, ε₂[γ] ⊨ recFds f ≡ recFds f :
      ((E₂.get η).block.ctors s c).recursiveFieldExpr η ls ps fds f) →
    ε₂[γ]⟦(E₂.get η).block.iotaType η ls ps ms s c fds recFds⟧ ∈ S_ (l.eval ![]) →
    ε₂[γ]⟦(E₂.get η).block.iotaRhs η ls l ps ms mins s c fds recFds⟧ ∈
      ε₂[γ]⟦(E₂.get η).block.iotaType η ls ps ms s c fds recFds⟧ →
    ε₂[γ]⟦(E₂.get η).block.iotaLhs η ls l ps ms mins s c fds recFds⟧ =
      ε₂[γ]⟦(E₂.get η).block.iotaRhs η ls l ps ms mins s c fds recFds⟧ := by
  have .intro (I := I) pre model hmap hb hdecl := h
  rw [hb]
  intro hallowed hps hfields hrecFields htype hrhs
  let vps := (ε₂[γ]⟦ps ·⟧)
  have hparamReach := model.paramsReachable pre hmap hps
  let vfds : Fin (ι.ctors s c).nfields → ZFSet := (ε₂[γ]⟦fds ·⟧)
  let vrecFds := (ε₂[γ]⟦recFds ·⟧)
  have hfieldsReach := model.fieldSlotsReachable pre hmap hparamReach hfields
  let run := model.run (l.eval ![]) vps (ε₂[γ]⟦mins · ·⟧)
  have ha := model.ctorValid pre hmap hdecl hparamReach hfieldsReach hrecFields
  have ht := funext (model.targetIndexDenotes pre hmap
    (s := s) (c := c) (γ := γ) (ps := ps) (fds := fds))
  rw [Inductive.iotaLhs, Expr.denote, Expr.denote, hdecl, ht]
  have he := model.run_eq (l := l.eval ![]) (ε₂[γ]⟦mins · ·⟧) hparamReach
    ((I.recAllowed_map pre.sigs ls l).mp hallowed).subsingleton ha
  refine he.trans (Eq.trans (congrArg (propVal _) ?_) (propVal_eq_self_of_mem htype hrhs))
  let fieldSlots := Fin.append vps vfds
  have hih (f) : ε₂[γ]⟦(I.map pre.sigs).iotaIHs η ls l ps ms mins
        s c fds recFds f⟧ =
      model.foldRec s c f fieldSlots Aczel.lam
        (fun key xs => run key (Aczel.apps (vrecFds f) xs)) := by
    have hfields := hparamReach.append (Δ := (I.ctors s c).ordinaryTele{ls}) hfieldsReach
    have hσ : (ε₂[γ]⟦Fin.append ps fds ·⟧) = fieldSlots :=
      Fin.append_comp ps fds fun e => ε₂[γ]⟦e⟧
    unfold Inductive.iotaIHs RecField.iotaIH Ctx.lam
    apply model.denote_foldRec pre hmap hfields hσ f Expr.lam Aczel.lam (fun _ _ _ => rfl)
    intro xs his
    simp [Expr.denote, hdecl, StrongInductiveModel.meaning, run, vps, vrecFds, StrongInductiveModel.index,
      Inductive.map, Ctor.map, -Expr.denote_instL] at his ⊢
    rw [funext his]
  simp [Inductive.iotaRhs, StrongInductiveModel.applyMinor, hih]
  rfl

theorem Inductive.Sound.etaStruct (h : Inductive.Sound E₂ ε₂ η ls) {s c ps is maj} :
    ∀ hstruct : (E₂.get η).block.IsStructure s c,
    (∀ p, ε₂[γ] ⊨ ps p ≡ ps p : (E₂.get η).block.paramType ls ps p) →
    ε₂[γ] ⊨ maj ≡ maj : .ind η s ls ps is →
    ε₂[γ]⟦hstruct.rebuildTerm η ls ps maj⟧ = ε₂[γ]⟦maj⟧ := by
  have .intro (I := I) pre model hmap hb hdecl := h
  rw [hb]
  intro hstruct hps hmaj
  let vps : Slots ι.nparams := (ε₂[γ]⟦ps ·⟧)
  let vis := (ε₂[γ]⟦is ·⟧)
  have hmajMem := hmaj.mem
  simp only [Expr.denote, hdecl, StrongInductiveModel.meaning] at hmajMem
  simp only [Inductive.IsStructure.rebuildTerm, Expr.denote, hdecl, StrongInductiveModel.meaning]
  have ⟨d, args, ha, ht, he⟩ := model.fibre_cases hmajMem
  by_cases hlevel : (I.level{ls}.eval ![]) = 0
  · rw [← he, hlevel, propVal_zero, propVal_zero]
  obtain rfl := (hstruct.ctor_unique d).symm
  let vfds := args.1
  have hfields (f) : ε₂[γ]⟦hstruct.projTerm η ls ps f maj⟧ = vfds f := by
    let mot := hstruct.projectionMotives η ls ps f
    let mins := (ε₂[γ]⟦hstruct.projectionCases η ls ps f mot · ·⟧)
    have hp := model.paramsReachable pre hmap hps
    let l := ((I.ctors s c).ordinary f).level{ls}
    have hiota := model.run_eq (l := l.eval ![]) mins hp (fun _ hz => (hlevel hz).elim) ha
    rw [ht, he, StrongInductiveModel.applyMinor,
      Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive),
      Aczel.apps_of_zero (Fin.eq_zero_of_isEmpty hstruct.no_recursive)] at hiota
    rw [hstruct.projTerm_eq_recr, Expr.denote, hdecl,
      show (ε₂[γ]⟦hstruct.indices ·⟧) = vis from funext hstruct.no_indices.elim]
    refine hiota.trans ?_
    by_cases hl : l.eval ![] = 0
    · rw [hl, propVal_zero]
      exact (model.ordinary_eq_proof s c vps hp _ ha.ordinary f hl).symm
    rw [propVal_of_ne_zero hl]
    change Aczel.apps ε₂[γ]⟦hstruct.projectionCases η ls ps f mot s c⟧ vfds = _
    rw [hstruct.projectionCases_self]
    have hden := Ctx.denotes_fold_subst (I.ctors s c).ordinaryTele ls hmap
      Expr.lam Aczel.lam (fun _ _ _ => rfl) ps γ vps hp rfl
      (e := Expr.boundVars n (ι.ctors s c).nfields 0 f)
      (leaf := fun values => values f)
      (fun values => by simp [Expr.boundVars, Expr.denote])
    rw [Ctor.ordinaryTele, Ctor.ordinaryTeleAux_map] at hden
    refine (congrArg (fun fn => Aczel.apps fn vfds) hden).trans ?_
    exact ha.ordinary.apps_lam (leaf := fun values => values f)
  rw [funext hfields, ← he, propVal_of_ne_zero hlevel, propVal_of_ne_zero hlevel]
  exact congrArg (entryValue s c)
    (Prod.ext rfl (funext hstruct.no_recursive.elim))

end Metalean
