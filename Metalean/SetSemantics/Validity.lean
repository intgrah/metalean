/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.FieldMap
public import Metalean.SetSemantics.Inputs

import Metalean.Meta.Judgement

public section

universe u

namespace Metalean

open ZFSet Filter

variable {ζ : Sigs} {ι : IndSig}

judgement SemField (E : Env ζ) (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level 0) (δ : Slots.{u} ι.nparams) :
    {n : Nat} → Slots.{u} n → {d : FieldSig ι.toIndArity} → RecField ζ 0 n d → Prop where

  ε[γ]⟦t⟧ ∈ S_ (u.eval ![])
  ──────────────────── const {n} {γ : Slots n} {t u}
  SemField E ε I ls δ γ (.const t u)

  ε[γ]⟦t⟧ ∈ S_ (u.eval ![])
  ∀ z ∈ ε[γ]⟦t⟧, SemField E ε I ls δ (γ.snoc z) b
  ──────────────────── pi {n} {γ : Slots n} {t u}
    {d : FieldSig ι.toIndArity} {b : RecField ζ 0 (n + 1) d}
  SemField E ε I ls δ γ (.pi t u b)

  ──────────────────── leaf {n} {γ : Slots n} {s} {is : Subst ζ 0 (ι.nindices s) n}
  SemField E ε I ls δ γ (.leaf is)

  (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} δ).Fits (ε[γ]⟦xs ·⟧)
  ──────────────────── input {n} {γ : Slots n} {i xs}
  SemField E ε I ls δ γ (.input xs)

  ε[![]] ⊨ (ε[γ]⟦ps ·⟧) : (E.get η).block.params{us}
  ∀ i xs, (Ctx.domains ε ![] (E.get η).block.params{us} ((E.get η).block.inputs i){us}
    (ε[γ]⟦ps ·⟧)).Fits xs → SemField E ε I ls δ (Fin.append γ xs) (args i)
  ∀ i, (args i).level E I ls = ((E.get η).block.inputLevels i){us}
  ──────────────────── nested {n} {γ : Slots n} {κ : IndArity} {fields t}
    {η : Head ζ (.inductive ⟨κ, fields⟩)} {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → RecField ζ 0 (n + κ.arity i) (ds i)}
    {us ps} {is : Subst ζ 0 (κ.nindices t) n}
  SemField E ε I ls δ γ (.nested η us ps args is)

variable {E : Env ζ} {ε : SemEnv.{u} ζ 0} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0}
  {n : Nat} {γ : Slots.{u} n} {δ : Slots.{u} ι.nparams} {d : FieldSig ι.toIndArity}
  {fd : RecField ζ 0 n d}

theorem SemField.map {ζ₂ : Sigs} {E₂ : Env ζ₂} {ε₂ : SemEnv.{u} ζ₂ 0}
    (pre : E.Prefix E₂) (hm : SemEnv.Agrees pre.sigs ε ε₂)
    (h : SemField E ε I ls δ γ fd) :
    SemField E₂ ε₂ (I.map pre.sigs) ls δ γ (fd.map pre.sigs) := by
  induction h with
  | const ht =>
    exact .const (by simpa [Expr.denote_map pre.sigs hm] using ht)
  | pi ht hb ih =>
    exact .pi (by simpa [Expr.denote_map pre.sigs hm] using ht)
      fun z hz => ih z (by simpa [Expr.denote_map pre.sigs hm] using hz)
  | leaf => exact .leaf
  | input hx =>
    exact .input (by
      simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm, Expr.denote_map pre.sigs hm,
        Subst.map] using hx)
  | @nested n γ κ fields t η ds args us ps is hp ha hl ih =>
    apply SemField.nested
    · simpa [Env.get_map pre, Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm,
        Expr.denote_map pre.sigs hm, Subst.map] using hp
    · intro i xs hxs
      exact ih i xs (by
        simpa [Env.get_map pre, Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm,
          Expr.denote_map pre.sigs hm, Subst.map] using hxs)
    · intro i
      rw [RecField.level_map, Env.get_map pre]
      simpa [Inductive.map] using hl i

theorem SemField.subst {m : Nat} {ξ : Slots.{u} m} (σ : Subst ζ 0 n m)
    (he : (ε[ξ]⟦σ ·⟧) = γ) (h : SemField E ε I ls δ γ fd) :
    SemField E ε I ls δ ξ (fd.subst σ) := by
  induction h generalizing m with
  | const ht =>
    exact .const (by simpa [he] using ht)
  | pi ht hb ih =>
    apply SemField.pi (by simpa [he] using ht)
    intro z hz
    apply ih z (by simpa [he] using hz)
    rw [Expr.denote_substLift, he]
  | leaf => exact .leaf
  | input hx =>
    exact .input (by simpa [he, Subst.comp] using hx)
  | @nested n γ κ fields t η ds args us ps is hp ha hl ih =>
    apply SemField.nested
    · simpa [he, Subst.comp] using hp
    · intro i xs hxs
      apply ih i xs (by simpa [he, Subst.comp] using hxs)
      rw [Expr.denote_substLiftN, ← he]
      simp
    · intro i
      simpa using hl i

theorem RecFieldWF.semField {Γ : Ctx ζ ι.nlevels 0 n} {ps : Subst ζ ι.nlevels ι.nparams n}
    {fd : RecField ζ ι.nlevels n d} (h : RecFieldWF E I Γ ps fd)
    (M : StrongInductiveModel.{u} E I ls) (hδ : M.interp[![]] ⊨ δ : I.params{ls})
    (hγ : M.interp[![]] ⊨ γ : Γ{ls}) (hp : (M.interp[γ]⟦ps{ls} ·⟧) = δ) :
    SemField E M.interp I ls δ γ fd{ls} := by
  induction h with
  | const ht => exact .const (M.sound (ht.instLevel ls) γ hγ).mem
  | pi ht _ ih =>
    apply SemField.pi (M.sound (ht.instLevel ls) γ hγ).mem
    intro z hz
    apply ih (hγ.snoc hz)
    simpa [Subst.comp, Subst.denote_wk] using hp
  | leaf => exact .leaf
  | input hxs =>
    apply SemField.input
    rw [← hp]
    exact SemCtx.input (hp.symm ▸ hδ) fun j => by
      simpa using (M.sound ((hxs j).instLevel ls) γ hγ).mem
  | @nested n Γ ps κ fields t η ds args us qs is hqs hargs hlevels hi ih =>
    have hθ : M.interp[![]] ⊨ (M.interp[γ]⟦qs{ls} ·⟧) : (E.get η).block.params{us{ls}} :=
      SemCtx.params (ps := qs{ls}) fun p => by simpa using (M.sound ((hqs p).instLevel ls) γ hγ).mem
    apply SemField.nested hθ
    · intro i xs hxs
      have hγ' : M.interp[![]] ⊨ Fin.append γ xs : (Γ ++ (E.get η).block.inputTele us qs i){ls} := by
        rw [Ctx.instL_append, Inductive.inputTele_instL]
        exact SemCtx.substN qs{ls} rfl hθ hγ hxs
      apply ih i hγ'
      simpa [Subst.comp, Subst.denote_wkN] using hp
    · intro i
      have hlevel := RecField.level_instL ls E I Level.param (args i)
      rw [Level.inst_param_tuple, hlevels i, Level.inst_inst] at hlevel
      exact hlevel.symm

namespace SemField

variable (h : SemField E ε I ls δ γ fd)
  (hE : ∀ {κ} (η : Head ζ (.inductive κ)) us, RegularBlock ε (E.get η).block us (ε.get η us))
  {as : ι.Inputs.{u}} {X : ι.Key.{u} → Set ZFSet.{u}}

include h hE

theorem values_mono {as₁ as₂ : ι.Inputs} {X₁ X₂ : ι.Key → Set ZFSet}
    (ha : ∀ i xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} δ).Fits xs →
      as₁ i xs ⊆ as₂ i xs)
    (hX : X₁ ≤ X₂) :
    fd.values ε ![] X₁ as₁ γ ⊆ fd.values ε ![] X₂ as₂ γ := by
  induction h with
  | const => exact Set.Subset.rfl
  | pi _ _ ih =>
    intro x ⟨f, hf, he⟩
    exact ⟨f, fun z hz => ih z hz (hf z hz), he⟩
  | leaf => exact hX _
  | input hx => exact ha _ _ hx
  | nested hp _ _ ih => exact fun _ hx => (hE _ _).mono hp ih _ hx

theorem erased (ha : ErasedInputs ε I ls δ as)
    (hX : I.level{ls}.eval ![] = 0 → ∀ key, ∀ x ∈ X key, x = proof)
    (hz : (fd.level E I ls).eval ![] = 0) {x : ZFSet} (hx : x ∈ fd.values ε ![] X as γ) :
    x = proof := by
  induction h generalizing x with
  | const ht =>
    simp only [RecField.level] at hz
    rw [hz] at ht
    exact mem_verum.mp (mem_powerset.mp ht hx)
  | pi _ _ ih =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Aczel.lam_eq_empty fun z h => ih z h (by simpa [RecField.level] using hz) (hf z h)
  | leaf => exact hX hz _ x hx
  | input hf => exact ha.proof _ hz _ hf x hx
  | nested => exact IndSig.Interp.erased ((hE _ _).level.trans hz) hx

theorem hyp_congr {hs₁ hs₂ : ι.Sections} {r₁ r₂ : ι.Key → ZFSet → ZFSet}
    (ha : ErasedInputs ε I ls δ as)
    (he : I.level{ls}.eval ![] = 0 → ∀ key, ∀ x ∈ X key, x = proof)
    (hh : ∀ i xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} δ).Fits xs →
      Set.EqOn (hs₁ i xs) (hs₂ i xs) (as i xs))
    (hr : ∀ key, Set.EqOn (r₁ key) (r₂ key) (X key)) (q : SemChoice d) :
    Set.EqOn (fd.hyp ε ![] r₁ hs₁ γ q) (fd.hyp ε ![] r₂ hs₂ γ q)
      (fd.values ε ![] X as γ) := by
  induction h with (cases q; case skip => exact fun _ _ => rfl)
  | pi _ _ ih =>
    case pi q =>
      rintro x ⟨f, hf, rfl⟩
      simp only [RecField.hyp]
      apply Aczel.lam_congr
      intro z hz
      rw [Aczel.app_lam hz]
      exact ih z hz (q z) (hf z hz)
  | leaf => exact hr _
  | input hx => exact hh _ _ hx
  | @nested n γ κ fields t η ds args us ps is hp hargs hl ih =>
    case nested mins qs es =>
      have ha' : ErasedInputs ε (E.get η).block us (ε[γ]⟦ps ·⟧)
          (fun i xs => (args i).values ε ![] X as (Fin.append γ xs)) :=
        ⟨fun i hz xs hx _ hy => (hargs i xs hx).erased hE ha he (by rw [hl]; exact hz) hy⟩
      exact (hE η us).congr hp ha' (fun i xs hx => ih i xs hx (es i xs))
        mins qs ⟨t, (ε[γ]⟦is ·⟧)⟩

theorem bounded {k : Nat} {as : ZFSet → ι.Inputs} {X : ZFSet → ι.Key → Set ZFSet}
    (ha : BoundedInputs ε I ls δ k as)
    (he : I.level{ls}.eval ![] = 0 → ∀ W key, ∀ x ∈ X W key, x = proof)
    (hX : ∀ᶠ W in closedFilter k, ∀ key, ∀ x ∈ X W key, x ∈ W)
    (hl : (fd.level E I ls).eval ![] ≤ k + 1) :
    ∀ᶠ W in closedFilter k, ∀ x ∈ fd.values ε ![] (X W) (as W) γ, x ∈ W := by
  induction h with
  | const ht =>
    exact (eventually_closed (mem_type_of_mem_sort hl ht)).mono fun W hW x hx => hW.subset hx
  | @pi n γ t u d b ht hb ih =>
    by_cases hz : (b.level E I ls).eval ![] = 0
    · apply (eventually_closed empty_mem_type).mono
      intro W hW x hx
      have hx' := (SemField.pi ht hb).erased hE (ha.erased W) (fun h => he h W)
        (by simpa [RecField.level] using hz) hx
      exact hx'.symm ▸ hW.empty
    rw [RecField.level, Level.eval_imax, Nat.imax_le_iff] at hl
    have ⟨hu, hb'⟩ := hl hz
    have hA := mem_type_of_mem_sort hu ht
    have hcard : Cardinal.mk (↥ε[γ]⟦t⟧) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} k) := by
      rw [cardinalMk_coe_sort]
      exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann (Cardinal.inaccessible_isInaccessible k) hA)
    have hf := eventually_all_of_card_lt hcard fun z => ih z.val z.property hb'
    apply ((eventually_closed (singleton_mem_type hA)).and hf).mono
    rintro W hW x ⟨f, hf, rfl⟩
    exact hW.1.lam (mem_singleton.mpr rfl) fun z hz => hW.2 ⟨z, hz⟩ _ (hf z hz)
  | leaf => exact hX.mono fun W hW => hW _
  | input hx => exact ha.bound _ hl _ hx
  | @nested n γ κ fields t η ds args us ps is hp hargs hlevels ih =>
    have ha' : BoundedInputs ε (E.get η).block us (ε[γ]⟦ps ·⟧) k
        (fun W i xs => (args i).values ε ![] (X W) (as W) (Fin.append γ xs)) :=
      ⟨fun W => ⟨fun i hz xs hx _ hy =>
          (hargs i xs hx).erased hE (ha.erased W) (fun h => he h W) (by rw [hlevels]; exact hz) hy⟩,
        fun i hi xs hx => ih i xs hx (by rw [hlevels]; exact hi)⟩
    exact ((hE η us).bounded hp hl ha').mono fun W hW => hW ⟨t, (ε[γ]⟦is ·⟧)⟩

end SemField

end Metalean
