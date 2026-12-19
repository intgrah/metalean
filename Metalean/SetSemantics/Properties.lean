/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Block
public import Metalean.SetSemantics.Validity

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

theorem carrier_iff {key : ι.Key} {x : ZFSet} :
    x ∈ M.meaning.carrier ps as key ↔ M.Layer ps as (M.meaning.carrier ps as) key x := by
  have he := (M.operator ps as).map_lfp
  exact Iff.of_eq (congrArg (fun Y => x ∈ Y key) he.symm)

theorem carrier_erased (hz : I.level{ls}.eval ![] = 0) (key : ι.Key)
    (x : ZFSet) (hx : x ∈ M.meaning.carrier ps as key) :
    x = proof := by
  cases (M.carrier_iff.mp hx) with
  | ctor => simp [hz]

theorem fibre_cases {key : ι.Key} {x : ZFSet} (hx : x ∈ M.meaning.block ps as key) :
    ∃ c, ∃ fs : Slots (ι.ctors key.1 c).nfields, ∃ rs : Slots (ι.ctors key.1 c).nrecFields,
      (M.ordinary key.1 c ps).Fits fs ∧
      (∀ j, rs j ∈ ((I.ctors key.1 c).recursive j){ls}.values M.interp ![]
        (M.meaning.carrier ps as) as (Fin.append ps fs)) ∧
      M.targetValues key.1 c (Fin.append ps fs) = key.2 ∧
      propVal (I.level{ls}.eval ![]) (entryValue key.1 c fs rs) = x := by
  have h := M.carrier_iff.mp (mem_sep.mp hx).2
  cases h with
  | ctor s c fs rs hf hr => exact ⟨c, fs, rs, hf, hr, rfl, rfl⟩

theorem ordinary_ctx (hp : M.interp[![]] ⊨ ps : I.params{ls}) (hf : (M.ordinary s c ps).Fits fs) :
    M.interp[![]] ⊨ Fin.append ps fs : (I.params ++ (I.ctors s c).ordinaryTele){ls} := by
  rw [Ctx.instL_append]
  exact hp.append hf

theorem semField (hp : M.interp[![]] ⊨ ps : I.params{ls}) (hf : (M.ordinary s c ps).Fits fs)
    (j : Fin (ι.ctors s c).nrecFields) :
    SemField E M.interp I ls ps (Fin.append ps fs) ((I.ctors s c).recursive j){ls} :=
  ((M.wf.ctors s c).recursive j).semField M hp (M.ordinary_ctx hp hf) (Subst.denote_wkN ps fs)

theorem ordinary_eq_proof (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (hf : (M.ordinary s c ps).Fits fs) (f : Fin (ι.ctors s c).nfields)
    (hzero : ((I.ctors s c).ordinary f).level{ls}.eval ![] = 0) :
    fs f = proof := by
  have h := M.ordinary_ctx hp hf
  have ht := (M.sound (((M.wf.ctors s c).ordinaryTele_get f).instLevel ls) _ h).mem
  have hx := h.get (Fin.natAdd ι.nparams f)
  simp only [Ctx.get_instL, Expr.inst_sort, Expr.denote] at ht hx
  rw [hzero] at ht
  rw [Fin.append_right] at hx
  exact mem_verum.mp (mem_powerset.mp ht hx)

theorem fields_erased (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as) (hf : (M.ordinary s c ps).Fits fs)
    {X : ι.Key → Set ZFSet} (hX : X ≤ M.meaning.carrier ps as)
    (hr : ∀ j, rs j ∈ ((I.ctors s c).recursive j){ls}.values M.interp ![] X as (Fin.append ps fs))
    (hz : I.level{ls}.eval ![] = 0) (hsub : I.Subsingleton E) :
    (∀ f, fs f = proof) ∧ (∀ j, rs j = proof) :=
  ⟨fun f => M.ordinary_eq_proof hp hf f (hsub.field_eval_zero hz f),
    fun j => (M.semField hp hf j).erased M.earlier ha
      (fun h key x hx => M.carrier_erased h key x (hX key hx))
      (by simpa using hsub.recursive_eval_zero hz j) (hr j)⟩

end Metalean.StrongInductiveModel
