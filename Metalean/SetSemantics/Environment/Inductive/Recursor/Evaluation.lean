/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment.Inductive.Recursor.Telescope
import Metalean.SetSemantics.Inductive.Recursion
import Metalean.Syntax.Inductive.LargeElimination

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ε₂ : Atom ζ₂ 0 → ZFSet.{u}}
  {ι : IndSig} {I : Inductive ζ₁ ι} {η : Head ζ₂ (.inductive ι)}
  {ls : Fin ι.nlevels → Level 0}

namespace StrongInductiveModel

variable (model : StrongInductiveModel.{u} E₁ I ls)

theorem run_congr_key
    (hsubsingleton : I.Subsingleton) (hlevel : (I.level{ls}.eval ![]) = 0)
    (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots ι s)
    (hγ : model.RecArgs s l γ)
    {left right : ZFSet}
    (hleft : left ∈ model.block (RecSlots.params γ))
    (hright : right ∈ model.block (RecSlots.params γ))
    (hkeys : fst left = fst right) :
    model.run s γ left = model.run s γ right := by
  have hmaps := model.mapsTo γ.params
  replace hleft := (mem_sep.mp hleft).2
  induction hleft generalizing right with
  | @ctor s₁ c₁ args₁ children hargs₁ hchildren ih =>
    rw [block, ← indSet_unfold hmaps] at hright
    obtain ⟨s₂, c₂, args₂, hargs₂, rfl⟩ := mem_indOp.mp hright
    simp only [entry_eq, fst_pair] at hkeys
    rw [model.codeOf_targetIndex, model.codeOf_targetIndex] at hkeys
    have hk := sortKey_injective hkeys
    obtain rfl : s₁ = s₂ := Fin.ext (congrArg Prod.fst hk)
    obtain rfl : c₁ = c₂ := hsubsingleton.unique s₁ c₁ c₂
    have hfields := model.large_ordinary_eq (hsubsingleton.eligible s₁ c₁) γ.params hγ.params
      (CtorCode.mem_argSet.mp hargs₁).1 (CtorCode.mem_argSet.mp hargs₂).1
      (Encode.injective (congrArg Prod.snd hk))
    rw [run, runRec_iota hargs₁ hchildren, runRec_iota hargs₂ (fun _ h => (mem_sep.mp h).2)]
    unfold run at ih
    rw [hlevel] at ih ⊢
    exact (model.codeOf s₁ c₁).applyMinor_zero_congr
      (fun _ _ _ h₁ h₂ => ih _ h₁ h₂ (by simp)) hargs₁ hargs₂ hfields _

noncomputable def recLeaf (s : Fin ι.nsorts) (γ : RecSlots ι s) : ZFSet :=
  model.run s γ (model.recrState s γ)

theorem recLeaf_mem (s : Fin ι.nsorts) (l : Level 0) (γ : RecSlots ι s)
    (hγ : model.RecArgs s l γ) :
    model.recLeaf s γ ∈ [zf|$(γ.motives s) $(γ.indices)... $(γ.major)] := by
  rw [← model.fibre_motive_recrState s l γ hγ]
  exact runRec_mem (model.mapsTo γ.params) hγ.step
    (model.recrState_mem s l γ hγ)

theorem recLeaf_iota
    (s : Fin ι.nsorts) (l : Level 0)
    (hallowed : I.RecAllowed ls l) (γ : RecSlots ι s)
    (hγ : model.RecArgs s l γ)
    (c : Fin (ι.nctors s)) {vargs : ZFSet}
    (hargs : vargs ∈ (model.codeOf s c).argSet
      (model.block (RecSlots.params γ)) (RecSlots.params γ))
    (htarget : (model.codeOf s c).targetIndex (RecSlots.params γ) vargs =
      sortKey s.val (encode (RecSlots.indices γ)))
    (hmaj : RecSlots.major γ =
      propVal (I.level{ls}.eval ![]) (entryValue (tagOf s c) vargs)) :
    model.recLeaf s γ =
      (model.codeOf s c).applyMinor (I.level{ls}.eval ![]) (model.run s γ) γ.params
        (γ.cases s c)
        vargs := by
  have hmaps := model.mapsTo (RecSlots.params γ)
  have hstateMem := model.recrState_mem s l γ hγ
  have hentry :
      pair (sortKey s.val (encode (RecSlots.indices γ))) (entryValue (tagOf s c) vargs) ∈
        model.block (RecSlots.params γ) := by
    have h := entry_mem_indSet hmaps hargs
    rwa [htarget] at h
  have hiota := runRec_iota (level := (I.level{ls}.eval ![])) (minors := γ.cases)
    hargs (fun _ h => (mem_sep.mp h).2)
  rw [htarget, entry_eq] at hiota
  rw [recLeaf]
  refine Eq.trans ?_ hiota
  by_cases hresult : l.eval ![] = 0
  · have hsorted := hγ.result
    rw [hresult] at hsorted
    have h := runRec_mem hmaps hγ.step hentry
    rw [bundleMotive_apply, ← hmaj] at h
    exact eq_of_mem_truth hsorted (model.recLeaf_mem s l γ hγ) h
  by_cases hlevel : (I.level{ls}.eval ![]) = 0
  · exact model.run_congr_key
      (hallowed.subsingleton hresult hlevel) hlevel s l γ hγ
      hstateMem hentry (by rw [recrState, fst_pair, fst_pair])
  rw [recrState, show model.recrMajorOf s γ = entryValue (tagOf s c) vargs from by
    have h := model.propVal_recrMajorOf s l γ hγ
    rw [hmaj] at h
    simpa [propVal_of_ne_zero hlevel] using h]
  rfl

end StrongInductiveModel

end Metalean
