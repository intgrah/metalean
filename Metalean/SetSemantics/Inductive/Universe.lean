/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module
import Mathlib.Data.Fintype.Shrink

public import Metalean.SetSemantics.Inductive.Recursion
public import Metalean.SetTheory.ZFC.SmallSupport
import Metalean.SetTheory.ZFC.Aczel.Universe

public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {a b n m level : Nat} {nctors : Fin m → Nat}

structure CtorCode.DomsIn (level : Nat) (code : CtorCode n) : Prop where
  ordinary : code.ordinary.DomsIn level
  recursive : ∀ f, (code.recursive f).tele.DomsIn level

theorem CtorCode.DomsIn.mono {level₁ level₂ : Nat} (hle : level₁ ≤ level₂)
    {code : CtorCode n} (h : code.DomsIn level₁) : code.DomsIn level₂ :=
  ⟨h.ordinary.mono hle, fun f => (h.recursive f).mono hle⟩

theorem recFieldSet_mem_type {Δ : SemTele n b} (hdoms : Δ.DomsIn level)
    {index : Dom b} {block : ZFSet} (hblock : ∀ key, fibreOp block key ∈ U_ level)
    (γ : Slots n) : recFieldSet Δ index block γ ∈ U_ level :=
  Δ.pi_mem_type hdoms (fun current => hblock (index current)) γ

theorem CtorCode.support_card_lt {code : CtorCode.{u} n}
    (hdoms : code.DomsIn level) (γ : Slots n) :
    Cardinal.mk (code.Support γ) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hreg : (Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level)).IsRegular := hκ.isRegular.lift
  have hbase {m : Nat} (δ : Slots m) :
      Cardinal.mk {s // s = δ} < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hreg.aleph0_le
  simp only [CtorCode.Support, Cardinal.mk_sigma]
  refine Cardinal.sum_lt_of_isRegular hreg
    (Reachable.card_lt hκ hdoms.ordinary (hbase γ)) fun final => ?_
  exact Cardinal.sum_lt_lift_of_isRegular hreg
    (lt_of_lt_of_le (by simp) hreg.aleph0_le)
    fun f => Reachable.card_lt hκ (hdoms.recursive f) (hbase final.val)

theorem CtorCode.argSet_mem_type {code : CtorCode.{u} n}
    (hdoms : code.DomsIn level) {block : ZFSet}
    (hblock : ∀ key, fibreOp block key ∈ U_ level) (γ : Slots n) :
    code.argSet block γ ∈ U_ level := by
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  refine sUnion_mem_type (range_mem_type ?_ fun final => ?_)
  · apply Cardinal.lift_lt.{u, u + 1}.mp
    rw [Cardinal.lift_mk_shrink'']
    exact Reachable.card_lt hκ hdoms.ordinary (by
      rw [Cardinal.mk_eq_one]
      exact Cardinal.one_lt_aleph0.trans_le hκ.isRegular.lift.aleph0_le)
  · refine image_mem_type ?_ fun tail ht => pair_mem_type
      (tuple_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun f => ?_) ?_
    · exact tupleSet_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun f =>
        recFieldSet_mem_type (hdoms.recursive f) hblock final.val
    · exact Reachable.mem_type_of_domsIn final.property hdoms.ordinary _ (by simp)
    · have ⟨hfields, heq⟩ := mem_tupleSet.mp ht
      rw [← heq]
      exact tuple_mem_vonNeumann Cardinal.ord_inaccessible_isSuccLimit fun f =>
        mem_type_of_mem (recFieldSet_mem_type (hdoms.recursive f) hblock final.val) (hfields f)

abbrev CodesDomsIn (level : Nat) (codes : (s : Fin m) → Fin (nctors s) → CtorCode n) : Prop :=
  ∀ s c, (codes s c).DomsIn level

noncomputable def bodyOp (codes : (s : Fin m) → Fin (nctors s) → CtorCode.{u} n)
    (keys : ZFSet.{u}) (γ : Slots.{u} n) (body : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ range fun s => ⋃₀ range fun c =>
    image (entryValue (tagOf s c)) ((codes s c).argSet (prod keys body) γ)

theorem mem_bodyOp {codes : (s : Fin m) → Fin (nctors s) → CtorCode n}
    {keys body value : ZFSet} {γ : Slots n} :
    value ∈ bodyOp codes keys γ body ↔
      ∃ s c, ∃ args ∈ (codes s c).argSet (prod keys body) γ, entryValue (tagOf s c) args = value := by
  simp [bodyOp]

theorem bodyOp_mono {codes : (s : Fin m) → Fin (nctors s) → CtorCode n} {keys : ZFSet}
    {γ : Slots n} {body₁ body₂ : ZFSet} (h : body₁ ⊆ body₂) :
    bodyOp codes keys γ body₁ ⊆ bodyOp codes keys γ body₂ := by
  intro value hvalue
  have ⟨s, c, args, ha, he⟩ := mem_bodyOp.mp hvalue
  refine mem_bodyOp.mpr ⟨s, c, args, CtorCode.argSet_mono ?_ _ γ ha, he⟩
  intro member hmember
  have ⟨key, hkey, v, hv, hpair⟩ := mem_prod.mp hmember
  exact mem_prod.mpr ⟨key, hkey, v, h hv, hpair⟩

theorem bodyOp_mem_type {codes : (s : Fin m) → Fin (nctors s) → CtorCode n}
    (hdoms : CodesDomsIn level codes)
    (keys : ZFSet) (γ : Slots n) {body : ZFSet} (hbody : body ∈ U_ level) :
    bodyOp codes keys γ body ∈ U_ level := by
  refine sUnion_mem_type (range_mem_type
    (Cardinal.mk_lt_aleph0.trans (Cardinal.inaccessible_isInaccessible _).aleph0_lt) fun s =>
      sUnion_mem_type (range_mem_type
        (Cardinal.mk_lt_aleph0.trans (Cardinal.inaccessible_isInaccessible _).aleph0_lt) fun c => ?_))
  have hargs := CtorCode.argSet_mem_type (hdoms s c) (block := prod keys body) (fun _ =>
    mem_type_of_subset hbody fun _ h => (pair_mem_prod.mp (mem_fibre.mp h)).2) γ
  exact image_mem_type hargs fun _ ha =>
    pair_mem_type (numeral_mem_type level _) (mem_type_of_mem hargs ha)

theorem exists_bodyOp_closed {codes : (s : Fin m) → Fin (nctors s) → CtorCode.{u} n}
    (hdoms : CodesDomsIn level codes)
    (bound : ZFSet) (γ : Slots n) :
    ∃ body, body ∈ U_ level ∧ bodyOp codes bound γ body ⊆ body := by
  let I := (s : Fin m) × (c : Fin (nctors s)) × (codes s c).Support γ
  have hκ := Cardinal.inaccessible_isInaccessible.{u} level
  have hI : Cardinal.mk I < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    simp only [I, Cardinal.mk_sigma]
    refine Cardinal.sum_lt_lift_of_isRegular hκ.isRegular.lift
      (lt_of_lt_of_le (by simp) hκ.isRegular.lift.aleph0_le) fun s => ?_
    exact Cardinal.sum_lt_lift_of_isRegular hκ.isRegular.lift
      (lt_of_lt_of_le (by simp) hκ.isRegular.lift.aleph0_le)
      fun c => by simpa [CtorCode.Support, Cardinal.mk_sigma] using
        CtorCode.support_card_lt (hdoms s c) γ
  have hsmall : Cardinal.lift.{u + 1} (Cardinal.mk (Shrink.{u} I)) <
      Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} level) := by
    rwa [Cardinal.lift_mk_shrink'' I]
  refine exists_closed_of_indexed_support hκ
    (fun _ _ h => bodyOp_mono h)
    (fun _ hbody => bodyOp_mem_type hdoms bound γ hbody)
    (ι := I) (Cardinal.lift_lt.mp hsmall) ?_
  intro body value hvalue
  have ⟨s, c, vargs, hargs, heq⟩ := mem_bodyOp.mp hvalue
  let read : I → ZFSet := fun point =>
    snd ((codes point.1 point.2.1).readSupport γ vargs point.2.2)
  let small := (range read).sep (· ∈ body)
  refine ⟨small, fun _ h => (mem_sep.mp h).2, ⟨read, sep_subset⟩, ?_⟩
  refine mem_bodyOp.mpr ⟨s, c, vargs, ?_, heq⟩
  apply CtorCode.argSet_mem_of_support _ γ vargs hargs
  intro point hpoint
  obtain ⟨key, hkey, member, hmember, hpair⟩ := mem_prod.mp hpoint
  have hsnd : read ⟨s, c, point⟩ = member := by simp [read, hpair]
  exact mem_prod.mpr ⟨key, hkey, member,
    mem_sep.mpr ⟨hsnd ▸ mem_range_self (f := read) ⟨s, c, point⟩, hmember⟩, hpair⟩

theorem exists_block {codes : (s : Fin m) → Fin (nctors s) → CtorCode n}
    (hdoms : CodesDomsIn level codes) (γ : Slots n) :
    ∃ block, (∀ x, x ∈ block ↔ Generated codes γ x) ∧
      ∀ key, fibreOp block key ∈ U_ level := by
  let key : ((s : Fin m) × (c : Fin (nctors s)) ×
      {δ // Reachable (· = γ) (codes s c).ordinary δ}) → ZFSet :=
    fun p => (codes p.1 p.2.1).target p.2.2.val
  let keys := range key
  have ⟨body, hbody, hclosed⟩ := exists_bodyOp_closed hdoms keys γ
  refine ⟨(prod keys body).sep (Generated codes γ), fun x =>
    ⟨fun h => (mem_sep.mp h).2, fun h => mem_sep.mpr ⟨?_, h⟩⟩, fun _ =>
    mem_type_of_subset hbody fun _ hv => (pair_mem_prod.mp (sep_subset (mem_fibre.mp hv))).2⟩
  induction h with
  | @ctor s c args children ha _ ih =>
    exact pair_mem_prod.mpr ⟨mem_range_self (f := key)
      ⟨s, c, ⟨_, (CtorCode.mem_argSet.mp ha).1⟩⟩, hclosed (mem_bodyOp.mpr
        ⟨s, c, args, CtorCode.argSet_mono (fun x => ih x) _ γ ha, rfl⟩)⟩

end Metalean
