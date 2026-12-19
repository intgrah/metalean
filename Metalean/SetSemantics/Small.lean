/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Properties

import Metalean.Typing.Inductive.Ordinary

public section

universe u

namespace Metalean.StrongInductiveModel

open ZFSet Filter

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
  {ls : Fin ι.nlevels → Level 0} (M : StrongInductiveModel.{u} E I ls)
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs : Slots.{u} (ι.ctors s c).nrecFields}

theorem carrier_mono {as₁ as₂ : ι.Inputs}
    (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ∀ i xs, (Ctx.domains M.interp ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
      as₁ i xs ⊆ as₂ i xs) :
    M.meaning.carrier ps as₁ ≤ M.meaning.carrier ps as₂ := by
  apply OrderHom.lfp.mono
  intro X key x h
  cases h with
  | ctor s c fs rs hf hr =>
    exact .ctor s c fs rs hf fun j =>
      (M.semField hp hf j).values_mono M.earlier ha le_rfl (hr j)

theorem carrier_bounded {k : Nat} {as : ZFSet.{u} → ι.Inputs}
    (hp : M.interp[![]] ⊨ ps : I.params{ls}) (hl : I.level{ls}.eval ![] ≤ k + 1)
    (ha : BoundedInputs M.interp I ls ps k as) :
    ∀ᶠ W in closedFilter k, ∀ key, ∀ x ∈ M.meaning.carrier ps (as W) key, x ∈ W := by
  have hclosed := eventually_closed (empty_mem_type.{u} (n := k))
  by_cases hz : I.level{ls}.eval ![] = 0
  · exact hclosed.mono fun W hw key x hx => M.carrier_erased hz key x hx ▸ hw.empty
  have hlevel {l} (h : I.LevelOK l) : l{ls}.eval ![] ≤ k + 1 := by
    rcases h with ⟨he, _⟩ | h
    · simp [he] at hz
    · apply le_trans _ hl
      rw [Level.eval_inst, Level.eval_inst]
      exact h _
  let X (W : ZFSet.{u}) (_ : ι.Key.{u}) : Set ZFSet := {x | x ∈ W}
  have hctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
      ∀ᶠ W in closedFilter k, ∀ fs : Subtype (M.ordinary s c ps).Fits,
      (∀ f, fs.val f ∈ W) ∧ ∀ j, ∀ x ∈ ((I.ctors s c).recursive j){ls}.values M.interp ![]
        (X W) (as W) (Fin.append ps fs.val), x ∈ W := by
    have hc := M.wf.ctors s c
    have hd : (M.ordinary s c ps).Bounded (U_ k) :=
      ((hc.ordinaryTeleAux _ le_rfl).instLevel ls hlevel).domsIn M.sound ps
    apply eventually_all_of_card_lt (Domains.card_lt (Cardinal.inaccessible_isInaccessible k) hd)
    intro fs
    apply Eventually.and
    · apply eventually_all.mpr
      intro f
      exact (eventually_closed (singleton_mem_type (fs.property.mem_type hd f))).mono
        fun W hw => hw.subset (mem_singleton.mpr rfl)
    · apply eventually_all.mpr
      intro j
      exact (M.semField hp fs.property j).bounded M.earlier ha (fun he => (hz he).elim)
        (Eventually.of_forall fun _ _ _ hx => hx) (by simpa using hlevel (hc.levelOK j))
  have h := eventually_all.mpr fun s => eventually_all.mpr (hctor s)
  apply (hclosed.and h).mono
  intro W ⟨hw, hc⟩
  change (M.operator ps (as W)).lfp ≤ X W
  apply OrderHom.lfp_le
  intro key x hx
  cases hx with
  | ctor s c fs rs hf hr =>
    have ⟨hf', hr'⟩ := hc s c ⟨fs, hf⟩
    rw [propVal_of_ne_zero hz]
    exact hw.pair (hw.pair (hw.numeral _) (hw.numeral _))
      (hw.pair (hw.encode hf') (hw.encode fun j => hr' j _ (hr j)))

theorem carrier_small (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : SmallInputs M.interp I ls ps as) :
    ∃ W ∈ S_ (I.level{ls}.eval ![]), ∀ key, ∀ x ∈ M.meaning.carrier ps as key, x ∈ W := by
  cases hl : I.level{ls}.eval ![] with
  | zero =>
    exact ⟨verum, mem_powerset.mpr (fun _ h => h), fun key x hx =>
      mem_verum.mpr (M.carrier_erased hl key x hx)⟩
  | succ k =>
    apply exists_mem_type_of_eventually
    apply M.carrier_bounded (as := fun _ => as) hp hl.le
    constructor
    · exact fun _ => ha.erased
    · intro i hu xs hxs
      have ⟨A, hA, he⟩ := ha.small i xs hxs
      rw [he]
      exact (eventually_closed (mem_type_of_mem_sort hu hA)).mono fun W hw _ hx => hw.subset hx

theorem block_eq (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : SmallInputs M.interp I ls ps as) :
    (fun key => {x | x ∈ M.meaning.block ps as key}) = M.meaning.carrier ps as := by
  have ⟨W, hw, h⟩ := M.carrier_small hp ha
  funext key
  exact Set.ext fun x => ⟨fun hx => (mem_sep.mp hx).2,
    fun hx => mem_sep.mpr ⟨mem_sUnion.mpr ⟨W, hw, h key x hx⟩, hx⟩⟩

theorem block_small (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : SmallInputs M.interp I ls ps as) (key : ι.Key) :
    M.meaning.block ps as key ∈ S_ (I.level{ls}.eval ![]) := by
  have ⟨W, hw, h⟩ := M.carrier_small hp ha
  have hsub : M.meaning.block ps as key ⊆ W := fun x hx => h key x (mem_sep.mp hx).2
  cases hl : I.level{ls}.eval ![] with
  | zero =>
    rw [hl] at hw
    exact mem_powerset.mpr fun _ hx => mem_powerset.mp hw (hsub hx)
  | succ k =>
    rw [hl] at hw
    exact mem_type_of_subset hw hsub

end Metalean.StrongInductiveModel
