/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Recursion
import Mathlib.SetTheory.Ordinal.Univ

public section

universe u

namespace Metalean

open ZFSet

variable {ι : IndSig} {level : Nat}

structure CtorCode.DomsIn {sig : CtorSig ι.nsorts} (level : Nat) (code : CtorCode ι sig) : Prop where
  ordinary : ∀ γ, (code.ordinary γ).Bounded (U_ level)
  recursive : ∀ f δ, (code.recursive f δ).Bounded (U_ level)

theorem exists_block {codes : Codes.{u} ι}
    (hdoms : ∀ k, level = k + 1 → ∀ s c, (codes s c).DomsIn k) (γ : Slots ι.nparams) :
    ∃ block : ι.Key → ZFSet, (∀ key x, x ∈ block key ↔ Generated codes level γ key x) ∧
      ∀ key, block key ∈ S_ level := by
  classical
  cases level with
  | zero =>
    refine ⟨fun key => verum.sep (Generated codes 0 γ key),
      fun key x => ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨?_, h⟩⟩,
      fun _ => mem_powerset.mpr sep_subset⟩
    cases h
    exact proof_mem_verum
  | succ level =>
    specialize hdoms level rfl
    let Label := (s : Fin ι.nsorts) × (c : Fin (ι.nctors s)) ×
      Subtype ((codes s c).ordinary γ).Fits
    let Branch (a : Label) := (codes a.1 a.2.1).Branch (Fin.append γ a.2.2.val)
    have hκ := Cardinal.inaccessible_isInaccessible.{u} level
    have htree : Cardinal.mk (WType Branch) <
        Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
      apply hκ.lift.wType_lt
      · simp only [Label, Cardinal.mk_sigma]
        refine Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
          (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le) fun s => ?_
        exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
          (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
          fun c => Domains.card_lt hκ ((hdoms s c).ordinary γ)
      · intro a
        rw [Cardinal.mk_sigma]
        exact Cardinal.sum_lt_lift_of_isRegular hκ.lift.isRegular
          (lt_of_lt_of_le (by simp) hκ.lift.isRegular.aleph0_le)
          fun f => Domains.card_lt hκ ((hdoms a.1 a.2.1).recursive f (Fin.append γ a.2.2.val))
    have : Small.{u} (WType Branch) :=
      Cardinal.small_of_lift_mk_le_lift (by rw [Cardinal.lift_id'.{u, u + 1}]; exact htree.le)
    let node (a : Label) (children : Branch a → ZFSet) :=
      entryValue a.1 a.2.1 ((codes a.1 a.2.1).pack γ a.2.2.val children)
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
        · exact a.2.2.property.mem_type ((hdoms a.1 a.2.1).ordinary γ) f
        · refine Domains.lam_mem_type ((hdoms a.1 a.2.1).recursive f _) fun δ hδ => ?_
          rw [dite_eq_left hδ]
          exact ih ⟨f, δ, hδ⟩
    refine ⟨fun key => (range value).sep (Generated codes (level + 1) γ key),
      fun key x => ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨?_, h⟩⟩,
      fun _ => mem_type_of_subset hsmall sep_subset⟩
    induction h with
    | @ctor s c values children hv _ ih =>
      let a : Label := ⟨s, c, values, hv⟩
      let ts : Branch a → WType Branch := fun p => (mem_range.mp (ih p)).choose
      refine mem_range.mpr ⟨.mk a ts, ?_⟩
      exact congrArg (node a) (funext fun p => (mem_range.mp (ih p)).choose_spec)

end Metalean
