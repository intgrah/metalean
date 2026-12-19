/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive
public import Metalean.SetSemantics.Validity

import Metalean.SetTheory.ZFC.Aczel.Universe

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0}
  {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {n : Nat} {γ : Slots.{u} n}
  {d : FieldSig ι.toIndArity} {fd : RecField ζ 0 n d}

theorem Inductive.Sound.semField (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs)
    (j : Fin (ι.ctors s c).nrecFields) :
    SemField E ε (E.get η).block ls ps (Fin.append ps fs)
      (((E.get η).block.ctors s c).recursive j){ls} := by
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp hf ⊢
  have hp' : M.interp[![]] ⊨ ps : I₀.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have hf' : (M.ordinary s c ps).Fits fs := by
    simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL,
      Ctx.domains_map pre.sigs hm] at hf
    exact hf
  simpa [Inductive.map, Ctor.map, ← RecField.map_instL] using (M.semField hp' hf' j).map pre hm

theorem Inductive.Sound.target (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs) :
    (Ctx.domains ε ![] (E.get η).block.params{ls} ((E.get η).block.indices s){ls} ps).Fits
      (fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧) := by
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp hf ⊢
  have hp' : M.interp[![]] ⊨ ps : I₀.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have hf' : (M.ordinary s c ps).Fits fs := by
    simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL,
      Ctx.domains_map pre.sigs hm] at hf
    exact hf
  have hctx := M.ordinary_ctx hp' hf'
  have htarget : (Ctx.domains M.interp ![] I₀.params{ls} (I₀.indices s){ls} ps).Fits
      (fun i => M.interp[Fin.append ps fs]⟦(((I₀.ctors s c).targetIndices i){ls})⟧) := by
    intro i
    have ht := (M.sound (((M.wf.ctors s c).targetIndices i).instLevel ls) _ hctx).mem
    rw [Inductive.indexType_instL, Inductive.indexType, Expr.denote_subst, Fin.append_comp] at ht
    rw [Subst.wkN_instL, Subst.denote_wkN] at ht
    simp only [Ctx.domains, ite_eq_left hp']
    rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, ← Ctx.proj_eq_entry i (I₀.indices s)]
    exact ht
  simpa [Inductive.map, Ctor.map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm,
    ← Expr.map_instL, Expr.denote_map pre.sigs hm] using htarget

theorem SemField.small (h : SemField E ε I ls ps γ fd)
    (hE : ∀ {κ} (η : Head ζ (.inductive κ)) us, Inductive.Sound E ε η us)
    (ha : SmallInputs ε I ls ps as) {X : ι.Key.{u} → Set ZFSet.{u}}
    (hX : ∀ key, ∃ A ∈ S_ (I.level{ls}.eval ![]), X key = {x | x ∈ A}) :
    ∃ A ∈ S_ ((fd.level E I ls).eval ![]), fd.values ε ![] X as γ = {x | x ∈ A} := by
  induction h with
  | const ht => exact ⟨_, ht, rfl⟩
  | leaf => exact hX _
  | input hx => exact ha.small _ _ hx
  | @pi n γ t u d b ht hb ih =>
    choose! B hB he using ih
    have hsmall : Aczel.pi ε[γ]⟦t⟧ B ∈ S_ (Nat.imax (u.eval ![]) ((b.level E I ls).eval ![])) :=
      pi_mem_sort_imax ht hB
    have heq : (RecField.pi t u b).values ε ![] X as γ = {x | x ∈ Aczel.pi ε[γ]⟦t⟧ B} := by
      ext x
      simp only [RecField.values, Set.mem_ofPred_eq, Aczel.mem_pi]
      exact exists_congr fun _ => and_congr_left' (forall_congr' fun z =>
        forall_congr' fun hz => by simp [he z hz])
    exact ⟨_, by simpa [RecField.level] using hsmall, heq⟩
  | @nested n γ κ fields t η ds args us qs is hp hargs hl ih =>
    have ha' : SmallInputs ε (E.get η).block us (ε[γ]⟦qs ·⟧)
        (fun i xs => (args i).values ε ![] X as (Fin.append γ xs)) :=
      ⟨fun i xs hx => by
        have hh := ih i xs hx
        rw [hl i] at hh
        exact hh⟩
    exact ⟨_, (hE η us).small hp ha' ⟨t, (ε[γ]⟦is ·⟧)⟩, rfl⟩

end Metalean
