/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Run
public import Metalean.SetSemantics.Small
public import Metalean.SetSemantics.FieldMap
public import Metalean.Typing.Inductive

@[expose] public section

universe u

namespace Metalean

open ZFSet

open StrongInductiveModel

variable {ζ : Sigs}

inductive Inductive.Sound (E : Env ζ) (ε : SemEnv.{u} ζ 0) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) : Prop where
  | intro {ζ₀ : Sigs} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (pre : Env.Prefix E₀ E) (model : StrongInductiveModel.{u} E₀ I ls) :
    SemEnv.Agrees pre.sigs model.interp ε →
    (E.get η).block = I.map pre.sigs →
    ε.get η ls = model.meaning →
    Inductive.Sound E ε η ls

theorem Inductive.Sound.map {ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
    {ε : SemEnv.{u} ζ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (h : Inductive.Sound E ε η ls) (pre : Env.Prefix E E₂) (ha : SemEnv.Agrees pre.sigs ε ε₂) :
    Inductive.Sound E₂ ε₂ (η.map pre.sigs) ls := by
  have .intro p model hε hb hdecl := h
  refine .intro (p.trans pre) model ?_ ?_ ((ha η ls).trans hdecl)
  · rw [Env.Prefix.sigs_trans]
    exact hε.trans ha
  · rw [Env.get_map, Entry.block_map, hb, Inductive.map_map, Env.Prefix.sigs_trans]

variable {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {I : Inductive ζ ι}
  {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs : Slots.{u} (ι.ctors s c).nrecFields}

theorem Inductive.Sound.regular (h : Inductive.Sound E ε η ls) :
    RegularBlock ε (E.get η).block ls (ε.get η ls) := by
  have .intro pre M hm hb hd := h
  rw [hb, hd]
  apply RegularBlock.map pre.sigs hm
  constructor
  · rfl
  · intro ps as₁ as₂ hp ha key x hx
    have ⟨hv, hx⟩ := mem_sep.mp hx
    exact mem_sep.mpr ⟨hv, M.carrier_mono hp ha key hx⟩
  · intro ps k as hp hl ha
    exact (M.carrier_bounded hp hl ha).mono fun W hw key x hx => hw key x (mem_sep.mp hx).2
  · intro ps as hs₁ hs₂ hp ha hh mins qs key x hx
    exact M.run_congr mins qs hp ha hh key (mem_sep.mp hx).2

theorem Inductive.Sound.small (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as) (key : ι.Key) :
    (ε.get η ls).block ps as key ∈ S_ ((E.get η).block.level{ls}.eval ![]) := by
  have .intro pre M hm hb hd := h
  rw [hb] at hp ha ⊢
  rw [hd]
  apply M.block_small _ (ha.of_map pre.sigs hm)
  simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp

theorem Inductive.Sound.invert (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = I)
    {is : Slots (ι.nindices s)} {a : ZFSet}
    (ha : a ∈ (ε.get η ls).block ps as ⟨s, is⟩) :
    ∃ c, ∃ xs : Slots (ι.ctors s c).nfields,
      (∀ f, xs f ∈ ε[Fin.append ps (fun i : Fin f.val => xs (i.castLE f.isLt.le))]⟦
        ((I.ctors s c).ordinary f).type{ls}⟧) ∧
      ∀ i, ε[Fin.append ps xs]⟦((I.ctors s c).targetIndices i){ls}⟧ = is i := by
  have .intro pre M hm hblock hd := h
  obtain rfl := hb.symm.trans hblock
  rw [hd] at ha
  have ⟨c, fs, rs, hf, hr, hv, he⟩ := M.fibre_cases ha
  refine ⟨c, fs, ?_, ?_⟩
  · intro f
    have h := hf f
    simp only [Ctx.domains] at h
    split at h
    · rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries,
        ← Expr.denote_map pre.sigs hm, Expr.map_instL] at h
      exact h
    · simp at h
  · intro i
    simpa [Inductive.map, Ctor.map, StrongInductiveModel.targetValues] using
      (Expr.denote_map pre.sigs hm _ _).trans (congrFun hv i)

theorem Inductive.Sound.induction (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as) (P : ι.Key → ZFSet → Prop)
    (hc : ∀ s c (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nrecFields),
      (Ctx.domains ε ![] (E.get η).block.params{ls}
        ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs →
      (∀ j, rs j ∈ (((E.get η).block.ctors s c).recursive j){ls}.values ε ![]
        (fun key => {x ∈ (ε.get η ls).block ps as key | P key x}) as (Fin.append ps fs)) →
      P ⟨s, fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧⟩
        (propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs)))
    (key : ι.Key) (x : ZFSet) (hx : x ∈ (ε.get η ls).block ps as key) :
    P key x := by
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp ha hc
  rw [hd] at hc hx
  have hp₀ : M.interp[![]] ⊨ ps : I₀.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have ha₀ := ha.of_map pre.sigs hm
  have hblock := M.block_eq hp₀ ha₀
  let X (key : ι.Key) : Set ZFSet := {x ∈ M.meaning.carrier ps as key | P key x}
  have hpred : (fun key => {x ∈ M.meaning.block ps as key | P key x}) = X :=
    congrArg (fun Y : ι.Key → Set ZFSet => fun key => {x ∈ Y key | P key x}) hblock
  have hsub : X ≤ M.meaning.carrier ps as := fun _ _ hx => hx.1
  have hstep : M.operator ps as X ≤ X := by
    intro key x hx
    have hx' : x ∈ M.meaning.carrier ps as key := (M.operator ps as).map_le_lfp hsub key hx
    change M.Layer ps as X key x at hx
    cases hx with
    | ctor s c fs rs hf hr =>
      have hctor := hc s c fs rs
      simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL,
        Ctx.domains_map pre.sigs hm] at hctor
      simp only [Ctor.map, ← RecField.map_instL, RecField.values_map pre.sigs hm,
        ← Expr.map_instL, Expr.denote_map pre.sigs hm, hpred] at hctor
      exact ⟨hx', hctor hf hr⟩
  have hx₀ : x ∈ (fun key => {x | x ∈ M.meaning.block ps as key}) key := hx
  rw [hblock] at hx₀
  exact ((M.operator ps as).lfp_le hstep key hx₀).2

theorem Inductive.Sound.mem (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as)
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get η).block.ctors s c).recursive j){ls}.values ε ![]
      (fun key => {x | x ∈ (ε.get η ls).block ps as key}) as (Fin.append ps fs)) :
    propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs) ∈
      (ε.get η ls).block ps as
        ⟨s, fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧⟩ := by
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp ha hf hr ⊢
  rw [hd] at hr ⊢
  have hp₀ : M.interp[![]] ⊨ ps : I₀.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have hblock := M.block_eq hp₀ (ha.of_map pre.sigs hm)
  simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL,
    Ctx.domains_map pre.sigs hm] at hf
  simp only [Inductive.map, Ctor.map, ← RecField.map_instL, RecField.values_map pre.sigs hm,
    hblock] at hr
  change _ ∈ (fun key => {x | x ∈ M.meaning.block ps as key}) _
  rw [hblock]
  simp only [Inductive.map, Ctor.map, ← Expr.map_instL, Expr.denote_map pre.sigs hm]
  exact M.carrier_iff.mpr (.ctor s c fs rs hf hr)

theorem Inductive.Sound.run_eq (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as)
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get η).block.ctors s c).recursive j){ls}.values ε ![]
      (fun key => {x | x ∈ (ε.get η ls).block ps as key}) as (Fin.append ps fs))
    (hs : ι.Sections) (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) (qs : ι.Choices) :
    let r := (ε.get η ls).run ps hs mins qs
    r ⟨s, fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧⟩
      (propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs)) =
      result (E := E) (I := (E.get η).block) (ls := ls)
        (Aczel.apps (Aczel.apps (mins s c) fs) (Fin.interleave rs fun j =>
          (((E.get η).block.ctors s c).recursive j){ls}.hyp ε ![] r hs
            (Fin.append ps fs) (qs s c j fs) (rs j))) := by
  have hx := h.mem hp ha hf hr
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp ha hf hr hx ⊢
  rw [hd] at hr hx ⊢
  have hp₀ : M.interp[![]] ⊨ ps : I₀.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have ha₀ := ha.of_map pre.sigs hm
  have hblock := M.block_eq hp₀ ha₀
  simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL,
    Ctx.domains_map pre.sigs hm] at hf
  simp only [Inductive.map, Ctor.map, ← RecField.map_instL, RecField.values_map pre.sigs hm,
    hblock] at hr
  have hx₀ : _ ∈ (fun key => {x | x ∈ M.meaning.block ps as key}) _ := hx
  rw [hblock] at hx₀
  simp only [Inductive.map, Ctor.map, ← Expr.map_instL, Expr.denote_map pre.sigs hm] at hx₀
  have hs' := M.run_eq (hs := hs) mins qs hp₀ ha₀.erased hx₀
  rw [M.step_eq ps hs mins qs _ s c _ fs rs
    (M.fields_erased hp₀ ha₀.erased hf le_rfl hr)] at hs'
  simp only [StrongInductiveModel.result, Inductive.subsingleton_map]
  simp only [Inductive.map, Ctor.map, ← Expr.map_instL, Expr.denote_map pre.sigs hm,
    ← RecField.map_instL, RecField.hyp_map pre.sigs hm]
  exact hs'

end Metalean
