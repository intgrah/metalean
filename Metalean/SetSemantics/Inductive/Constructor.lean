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

end StrongInductiveModel

end Metalean
