/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Constructor
import Mathlib.SetTheory.Ordinal.Univ

@[expose] public section

universe u

namespace Metalean

open ZFSet

namespace StrongInductiveModel

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0} (model : StrongInductiveModel.{u} E₁ I ls)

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

theorem exists_block (γ : Slots ι.nparams) :
    ∃ block : ι.Key → ZFSet,
      (∀ key x, x ∈ block key ↔ model.Generated (I.level{ls}.eval ![]) γ key x) ∧
      ∀ key, block key ∈ S_ (I.level{ls}.eval ![]) := by
  classical
  cases hk : I.level{ls}.eval ![] with
  | zero =>
    refine ⟨fun key => verum.sep (model.Generated 0 γ key),
      fun key x => ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨?_, h⟩⟩,
      fun _ => mem_powerset.mpr sep_subset⟩
    cases h
    exact proof_mem_verum
  | succ level =>
    have hdoms := model.domsIn level hk
    let Label := (s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) ×
      Subtype (model.ordinary s c γ).Fits
    let Branch (a : Label) := model.Branch a.1 a.2.1 (Fin.append γ a.2.2.val)
    have hκ := Cardinal.inaccessible_isInaccessible.{u} level
    have htree : Cardinal.mk (WType Branch) <
        Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
      apply hκ.lift.wType_lt
      · simp only [Label, Cardinal.mk_sigma]
        refine Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
          (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le) fun s => ?_
        exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
          (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
          fun c => Domains.card_lt hκ ((hdoms s c).1 γ)
      · intro a
        rw [Cardinal.mk_sigma]
        exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
          (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
          fun f => Domains.card_lt hκ ((hdoms a.1 a.2.1).2 f (Fin.append γ a.2.2.val))
    have : Small.{u} (WType Branch) :=
      Cardinal.small_of_lift_mk_le_lift (by rw [Cardinal.lift_id'.{u, u + 1}]; exact htree.le)
    let node (a : Label) (children : Branch a → ZFSet) :=
      entryValue a.1 a.2.1 (model.pack a.1 a.2.1 γ a.2.2.val children)
    let value : WType Branch → ZFSet := WType.elim _ fun p => node p.1 p.2
    have hsmall : range value ∈ U_ level := by
      refine range_mem_type ?_ fun t => ?_
      · apply Cardinal.lift_lt.{u, u + 1}.mp
        rwa [Cardinal.lift_mk_shrink'']
      induction t with
      | mk a children ih =>
        rw [show value (.mk a children) = node a (fun p => value (children p)) from rfl]
        refine pair_mem_type (pair_mem_type (numeral_mem_type level _) (numeral_mem_type level _))
          (pair_mem_type (encode_mem_type fun f => ?_) (encode_mem_type fun f => ?_))
        · exact a.2.2.property.mem_type ((hdoms a.1 a.2.1).1 γ) f
        · refine Domains.lam_mem_type ((hdoms a.1 a.2.1).2 f _) fun δ hδ => ?_
          rw [dite_eq_left hδ]
          exact ih ⟨f, δ, hδ⟩
    refine ⟨fun key => (range value).sep (model.Generated (level + 1) γ key),
      fun key x => ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨?_, h⟩⟩,
      fun _ => mem_type_of_subset hsmall sep_subset⟩
    induction h with
    | @ctor s c values children hv _ ih =>
      let a : Label := ⟨s, c, values, hv⟩
      let ts : Branch a → WType Branch := fun p => (mem_range.mp (ih p)).choose
      refine mem_range.mpr ⟨.mk a ts, ?_⟩
      exact congrArg (node a) (funext fun p => (mem_range.mp (ih p)).choose_spec)

noncomputable def block (ps : Slots ι.nparams) : ι.Key → ZFSet :=
  (model.exists_block ps).choose

theorem mem_block {ps : Slots ι.nparams} {key : ι.Key} {x : ZFSet} :
    x ∈ model.block ps key ↔ model.Generated (I.level{ls}.eval ![]) ps key x :=
  (model.exists_block ps).choose_spec.1 key x

theorem fibre_mem_sort (ps : Slots ι.nparams) (key : ι.Key) :
    model.block ps key ∈ S_ (I.level{ls}.eval ![]) :=
  (model.exists_block ps).choose_spec.2 key

end StrongInductiveModel

end Metalean
