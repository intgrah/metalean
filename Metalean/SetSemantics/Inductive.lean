/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Order.FixedPoint
public import Metalean.SetSemantics.Denotation
public import Metalean.SetTheory.ZFC.ClosureFilter
public import Metalean.Typing.Inductive
public import Metalean.Typing.InstLevel

import Metalean.Meta.Judgement
import Metalean.Typing.Inductive.Ordinary

@[expose] public section

universe u

namespace Metalean

open ZFSet

section Regular

open Filter

variable {ζ : Sigs} {ι : IndSig} {ε : SemEnv.{u} ζ 0}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0} {J : ι.Interp.{u}}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}

/-- At level zero, every member of an input family at a fitting tuple is the proof value. -/
structure ErasedInputs (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots.{u} ι.nparams) (as : ι.Inputs.{u}) : Prop where
  proof : ∀ i, (I.inputLevels i){ls}.eval ![] = 0 →
    ∀ xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
    ∀ x ∈ as i xs, x = ZFSet.proof

/--
The inputs erase proofs and, at levels at most `k + 1`, their values eventually lie
in the bounding set `W` along the closed filter.
-/
structure BoundedInputs (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots.{u} ι.nparams) (k : Nat) (as : ZFSet.{u} → ι.Inputs.{u}) : Prop where
  erased : ∀ W, ErasedInputs ε I ls ps (as W)
  bound : ∀ i, (I.inputLevels i){ls}.eval ![] ≤ k + 1 →
    ∀ xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
    ∀ᶠ W in closedFilter k, ∀ x ∈ as W i xs, x ∈ W

/--
The interpretation has the declared level, is monotone and bounded in its inputs,
and gives equal results for sections agreeing on those inputs.
-/
structure RegularBlock (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (J : ι.Interp.{u}) : Prop where
  level : J.level = I.level{ls}.eval ![]
  mono : ∀ {ps : Slots ι.nparams} {as₁ as₂ : ι.Inputs},
    ε[![]] ⊨ ps : I.params{ls} →
    (∀ i xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs → as₁ i xs ⊆ as₂ i xs) →
    ∀ key, J.block ps as₁ key ⊆ J.block ps as₂ key
  bounded : ∀ {ps : Slots ι.nparams} {k : Nat} {as : ZFSet → ι.Inputs},
    ε[![]] ⊨ ps : I.params{ls} →
    I.level{ls}.eval ![] ≤ k + 1 →
    BoundedInputs ε I ls ps k as →
    ∀ᶠ W in closedFilter k, ∀ key, ∀ x ∈ J.block ps (as W) key, x ∈ W
  congr : ∀ {ps : Slots ι.nparams} {as : ι.Inputs} {hs₁ hs₂ : ι.Sections},
    ε[![]] ⊨ ps : I.params{ls} →
    ErasedInputs ε I ls ps as →
    (∀ i xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
      Set.EqOn (hs₁ i xs) (hs₂ i xs) (as i xs)) →
    ∀ mins qs key, ∀ x ∈ J.block ps as key, J.run ps hs₁ mins qs key x = J.run ps hs₂ mins qs key x

theorem IndSig.Interp.erased (h : J.level = 0) {key : ι.Key} {x : ZFSet}
    (hx : x ∈ J.block ps as key) : x = proof := by
  have hv := (mem_sep.mp hx).1
  rw [h] at hv
  have ⟨p, hp, hx⟩ := mem_sUnion.mp hv
  exact mem_verum.mp (mem_powerset.mp hp hx)

theorem SemCtx.params_of_map {ζ₂ : Sigs} {ε₂ : SemEnv.{u} ζ₂ 0}
    (pre : ζ ≤ ζ₂) (hm : SemEnv.Agrees pre ε ε₂)
    (hp : ε₂[![]] ⊨ ps : (I.map pre).params{ls}) :
    ε[![]] ⊨ ps : I.params{ls} := by
  simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre hm] using hp

theorem RegularBlock.map {ζ₂ : Sigs} {ε₂ : SemEnv.{u} ζ₂ 0}
    (pre : ζ ≤ ζ₂) (hmap : SemEnv.Agrees pre ε ε₂)
    (h : RegularBlock ε I ls J) :
    RegularBlock ε₂ (I.map pre) ls J := by
  have he {ps : Slots ι.nparams} {as : ι.Inputs}
      (ha : ErasedInputs ε₂ (I.map pre) ls ps as) : ErasedInputs ε I ls ps as := by
    constructor
    simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using ha.proof
  constructor
  · exact h.level
  · intro ps as₁ as₂ hp ha
    apply h.mono (hp.params_of_map pre hmap)
    simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using ha
  · intro ps k as hp hl ha
    apply h.bounded (hp.params_of_map pre hmap) hl
    exact ⟨fun W => he (ha.erased W), by
      simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using ha.bound⟩
  · intro ps as hs₁ hs₂ hp ha hh
    apply h.congr (hp.params_of_map pre hmap) (he ha)
    simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using hh

/--
A well-formed block over a well-formed environment with a sound interpretation
in which all earlier blocks are regular at every universe instantiation.
-/
structure StrongInductiveModel (E : Env ζ) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level 0) where
  interp : SemEnv.{u} ζ 0
  env : E ⊢ ok
  wf : InductiveWF E I
  sound : SemSound E interp ![]
  earlier : ∀ {κ} (η : Head ζ (.inductive κ)) us,
    RegularBlock interp (E.get η).block us (interp.get η us)

end Regular

section Inputs

variable {ζ ζ₁ ζ₂ : Sigs} {ι : IndSig} {ε : SemEnv.{u} ζ 0}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}

/-- At every fitting tuple, each input family is represented by a set in its declared universe. -/
structure SmallInputs (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots.{u} ι.nparams) (as : ι.Inputs.{u}) : Prop where
  small : ∀ i xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
    ∃ A ∈ S_ ((I.inputLevels i){ls}.eval ![]), as i xs = {x | x ∈ A}

theorem SmallInputs.erased (h : SmallInputs ε I ls ps as) :
    ErasedInputs ε I ls ps as := by
  constructor
  intro i hz xs hxs x hx
  have ⟨A, hA, he⟩ := h.small i xs hxs
  rw [hz] at hA
  rw [he] at hx
  exact mem_verum.mp (mem_powerset.mp hA hx)

theorem SmallInputs.bounded (h : SmallInputs ε I ls ps as) (k : Nat) :
    BoundedInputs ε I ls ps k (fun _ => as) := by
  refine ⟨fun _ => h.erased, ?_⟩
  intro i hi xs hx
  have ⟨A, hA, he⟩ := h.small i xs hx
  rw [he]
  exact (eventually_closed (mem_type_of_mem_sort hi hA)).mono fun W hw _ hx => hw.subset hx

theorem SmallInputs.of_map {ε₂ : SemEnv.{u} ζ₂ 0} (pre : ζ ≤ ζ₂)
    (hmap : SemEnv.Agrees pre ε ε₂) (h : SmallInputs ε₂ (I.map pre) ls ps as) :
    SmallInputs ε I ls ps as := by
  constructor
  simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using h.small

variable {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι}

theorem SmallInputs.denote (hγ : ε[![]] ⊨ γ : Γ)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : I.params{a.levels})
    (ha : ∀ i δ, ε[![]] ⊨ δ : (Γ ++ I.inputTele a.levels a.params i) →
      ε[δ]⟦a.inputs i⟧ ∈ S_ ((I.inputLevels i){a.levels}.eval ![])) :
    SmallInputs ε I a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ) := by
  constructor
  intro i xs hx
  exact ⟨_, ha i (Fin.append γ xs)
    (SemCtx.substN (Δ := (I.inputs i){a.levels}) a.params rfl hp hγ hx), rfl⟩

theorem IndArgs.denoteArgs (a : IndArgs ζ 0 n ι) {qs : Subst ζ 0 ι.nparams n}
    {bs : (i : Fin ι.nnestables) → Expr ζ 0 (n + ι.arity i)} (hγ : ε[![]] ⊨ γ : Γ)
    (hp : ∀ p δ, ε[![]] ⊨ δ : Γ → ε[δ] ⊨ a.params p ≡ qs p : I.paramType a.levels a.params p)
    (ha : ∀ i δ, ε[![]] ⊨ δ : (Γ ++ I.inputTele a.levels a.params i) →
      ε[δ] ⊨ a.inputs i ≡ bs i : .sort ((I.inputLevels i){a.levels})) :
    ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : I.params{a.levels} ∧
    SmallInputs ε I a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ) := by
  have h := SemCtx.params (I := I) (ls := a.levels) (ps := a.params) fun p => (hp p γ hγ).mem
  exact ⟨h, .denote hγ h fun i δ hδ => (ha i δ hδ).mem⟩

end Inputs

section Validity

open Filter

variable {ζ : Sigs} {ι : IndSig}

/--
The positive field satisfies its formation premises in the set model at the given
parameters and local assignment.
-/
judgement SemField (E : Env ζ) (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level 0) (δ : Slots.{u} ι.nparams) :
    {n : Nat} → Slots.{u} n → {d : FieldSig ι.toIndArity} → PosField ζ 0 n d → Prop where

  ε[γ]⟦t⟧ ∈ S_ (u.eval ![])
  ──────────────────── const {n} {γ : Slots n} {t u}
  SemField E ε I ls δ γ (.const t u)

  ε[γ]⟦t⟧ ∈ S_ (u.eval ![])
  ∀ z ∈ ε[γ]⟦t⟧, SemField E ε I ls δ (Fin.snoc γ z) b
  ──────────────────── pi {n} {γ : Slots n} {t u}
    {d : FieldSig ι.toIndArity} {b : PosField ζ 0 (n + 1) d}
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
    {args : (i : Fin κ.nnestables) → PosField ζ 0 (n + κ.arity i) (ds i)}
    {us ps} {is : Subst ζ 0 (κ.nindices t) n}
  SemField E ε I ls δ γ (.nested η us ps args is)

variable {E : Env ζ} {ε : SemEnv.{u} ζ 0} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0}
  {n : Nat} {γ : Slots.{u} n} {δ : Slots.{u} ι.nparams} {d : FieldSig ι.toIndArity}
  {fd : PosField ζ 0 n d}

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
      simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm,
        Expr.denote_map pre.sigs hm,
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
      rw [PosField.level_map pre, Env.get_map pre]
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
    exact .input (by simpa [he] using hx)
  | @nested n γ κ fields t η ds args us ps is hp ha hl ih =>
    apply SemField.nested
    · simpa [he] using hp
    · intro i xs hxs
      apply ih i xs (by simpa [he] using hxs)
      rw [Expr.denote_substLiftN, ← he]
      simp
    · intro i
      simpa using hl i

theorem PosFieldWF.semField {Γ : Ctx ζ ι.nlevels 0 n} {ps : Subst ζ ι.nlevels ι.nparams n}
    {fd : PosField ζ ι.nlevels n d} (h : E[Γ] ⊢[I; ps] fd pos)
    (M : StrongInductiveModel.{u} E I ls) (hδ : M.interp[![]] ⊨ δ : I.params{ls})
    (hγ : M.interp[![]] ⊨ γ : Γ{ls}) (hp : (M.interp[γ]⟦ps{ls} ·⟧) = δ) :
    SemField E M.interp I ls δ γ fd{ls} := by
  induction h with
  | const ht => exact .const (M.sound (ht.instLevel ls) γ hγ).mem
  | pi ht _ ih =>
    apply SemField.pi (M.sound (ht.instLevel ls) γ hγ).mem
    intro z hz
    apply ih (hγ.snoc hz)
    simpa [Subst.denote_wk] using hp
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
      have hγ' : M.interp[![]] ⊨ Fin.append γ xs :
        (Γ ++ (E.get η).block.inputTele us qs i){ls} := by
        rw [Ctx.instL_append, Inductive.inputTele_instL]
        exact SemCtx.substN qs{ls} rfl hθ hγ hxs
      apply ih i hγ'
      simpa [Subst.denote_wkN] using hp
    · intro i
      have hlevel := PosField.level_instL ls E I Level.param (args i)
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
    simp only [PosField.level] at hz
    rw [hz] at ht
    exact mem_verum.mp (mem_powerset.mp ht hx)
  | pi _ _ ih =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Aczel.lam_eq_empty fun z h => ih z h (by simpa [PosField.level] using hz) (hf z h)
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
      simp only [PosField.hyp]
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
    (hX : I.level{ls}.eval ![] ≤ k + 1 → ∀ key, ∀ᶠ W in closedFilter k, ∀ x ∈ X W key, x ∈ W)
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
        (by simpa [PosField.level] using hz) hx
      exact hx'.symm ▸ hW.empty
    rw [PosField.level, Level.eval_imax, Nat.imax_le_iff] at hl
    have ⟨hu, hb'⟩ := hl hz
    have hA := mem_type_of_mem_sort hu ht
    have hcard : Cardinal.mk (↥ε[γ]⟦t⟧) < Cardinal.lift.{u + 1} (Cardinal.inaccessible.{u} k) := by
      rw [cardinalMk_coe_sort]
      exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann
        (Cardinal.inaccessible_isInaccessible k) hA)
    have hf := eventually_all_of_card_lt hcard fun z => ih z.val z.property hb'
    apply ((eventually_closed (singleton_mem_type hA)).and hf).mono
    rintro W hW x ⟨f, hf, rfl⟩
    exact hW.1.lam (mem_singleton.mpr rfl) fun z hz => hW.2 ⟨z, hz⟩ _ (hf z hz)
  | leaf => exact hX hl _
  | input hx => exact ha.bound _ hl _ hx
  | @nested n γ κ fields t η ds args us ps is hp hargs hlevels ih =>
    have ha' : BoundedInputs ε (E.get η).block us (ε[γ]⟦ps ·⟧) k
        (fun W i xs => (args i).values ε ![] (X W) (as W) (Fin.append γ xs)) :=
      ⟨fun W => ⟨fun i hz xs hx _ hy =>
          (hargs i xs hx).erased hE (ha.erased W) (fun h => he h W) (by rw [hlevels]; exact hz) hy⟩,
        fun i hi xs hx => ih i xs hx (by rw [hlevels]; exact hi)⟩
    exact ((hE η us).bounded hp hl ha').mono fun W hW => hW ⟨t, (ε[γ]⟦is ·⟧)⟩

theorem small (ha : SmallInputs ε I ls δ as)
    (hX : ∀ key, ∃ A ∈ S_ (I.level{ls}.eval ![]), X key = {x | x ∈ A}) :
    ∃ A ∈ S_ ((fd.level E I ls).eval ![]), fd.values ε ![] X as γ = {x | x ∈ A} := by
  have he (hz : I.level{ls}.eval ![] = 0) (key) (x) (hx : x ∈ X key) : x = proof := by
    have ⟨_, hA, e⟩ := hX key
    rw [hz] at hA
    rw [e] at hx
    exact mem_verum.mp (mem_powerset.mp hA hx)
  cases hl : (fd.level E I ls).eval ![] with
  | zero =>
    exact exists_mem_sort_of_subset (A := verum) (mem_powerset.mpr fun _ h => h)
      fun _ hx => mem_verum.mpr (h.erased hE ha.erased he hl hx)
  | succ k =>
    have hb := h.bounded hE (X := fun _ => X) (ha.bounded k) (fun hz _ => he hz)
      (fun hu key => by
        have ⟨_, hA, e⟩ := hX key
        rw [e]
        exact (eventually_closed (mem_type_of_mem_sort hu hA)).mono fun W hw _ hx =>
          hw.subset hx) hl.le
    have ⟨_, hw, hsub⟩ := exists_mem_type_of_eventually hb
    exact exists_mem_sort_of_subset hw fun {x} hx => hsub x hx

end SemField

end Validity

noncomputable section Block

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
  {ls : Fin ι.nlevels → Level 0}

def IndSig.applyMotive (ι : IndSig) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... value]

namespace StrongInductiveModel

variable (M : StrongInductiveModel.{u} E I ls)

abbrev ordinary (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
  Ctx.domains M.interp ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}

/--
One constructor application gives a member at its target indices. Ordinary fields fit
their telescope and positive fields are interpreted with recursive occurrences in `X`.
-/
inductive Layer (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots ι.nparams)
    (as : ι.Inputs) (X : ι.Key → Set ZFSet) : ι.Key → ZFSet → Prop where
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nposFields) :
    (Ctx.domains ε ![] I.params{ls} (I.ctors s c).ordinaryTele{ls} ps).Fits fs →
    (∀ j, rs j ∈ ((I.ctors s c).positive j){ls}.values ε ![] X as (Fin.append ps fs)) →
    Layer ε I ls ps as X ⟨s, fun i => ε[Fin.append ps fs]⟦((I.ctors s c).targetIndices i){ls}⟧⟩
      (propVal (I.level{ls}.eval ![]) (entryValue s c fs rs))

def operator (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots ι.nparams) :
    ι.Inputs.{u} →o ((ι.Key.{u} → Set ZFSet.{u}) →o (ι.Key.{u} → Set ZFSet.{u})) where
  toFun as :=
    { toFun := fun X key => {x | Layer ε I ls ps as X key x}
      monotone' := by
        intro X₁ X₂ hx key x h
        cases h with
        | ctor s c fs rs hf hr =>
          exact .ctor s c fs rs hf fun j => PosField.values_mono _ hx le_rfl (hr j) }
  monotone' := by
    intro as₁ as₂ ha X key x h
    cases h with
    | ctor s c fs rs hf hr =>
      exact .ctor s c fs rs hf fun j => PosField.values_mono _ le_rfl ha (hr j)

variable (ps : Slots.{u} ι.nparams) (hs : ι.Sections.{u})
  (mins : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)) (qs : ι.Choices.{u})
  (r : ι.Key.{u} → ZFSet.{u} → ZFSet.{u})

def hypotheses (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nposFields)
    (j : Fin (ι.ctors s c).nposFields) : ZFSet :=
  ((I.ctors s c).positive j){ls}.hyp M.interp ![] r hs (Fin.append ps fs) (qs s c j fs) (rs j)

open scoped Classical in
def result (x : ZFSet.{u}) : ZFSet.{u} :=
  if I.level{ls}.eval ![] = 0 ∧ ¬ I.Subsingleton E then proof else x

def step (key : ι.Key.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon fun y => ∀ c fs rs,
    x = propVal (I.level{ls}.eval ![]) (entryValue key.1 c fs rs) →
    (I.level{ls}.eval ![] = 0 → I.Subsingleton E → (∀ f, fs f = proof) ∧ (∀ j, rs j = proof)) →
    y = result (E := E) (I := I) (ls := ls)
      (Aczel.apps (Aczel.apps (mins key.1 c) fs)
        (Fin.interleave rs (M.hypotheses ps hs qs r key.1 c fs rs)))

def meaning : ι.Interp.{u} where
  level := I.level{ls}.eval ![]
  carrier ps := OrderHom.lfp.comp (operator M.interp I ls ps)
  run ps hs mins qs := FixedPoint.run (M.step ps hs mins qs)

theorem step_eq (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (is : Slots (ι.nindices s))
    (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nposFields)
    (h : I.level{ls}.eval ![] = 0 → I.Subsingleton E → (∀ f, fs f = proof) ∧ (∀ j, rs j = proof)) :
    M.step ps hs mins qs r ⟨s, is⟩ (propVal (I.level{ls}.eval ![]) (entryValue s c fs rs)) =
      result (E := E) (I := I) (ls := ls)
        (Aczel.apps (Aczel.apps (mins s c) fs)
          (Fin.interleave rs (M.hypotheses ps hs qs r s c fs rs))) := by
  have pick {P : ZFSet.{u} → Prop} {y : ZFSet.{u}} (hu : ∀ z, P z → z = y) (hy : P y) :
      Classical.epsilon P = y :=
    hu _ (Classical.epsilon_spec ⟨y, hy⟩)
  unfold step
  apply pick
  · exact fun _ hp => hp c fs rs rfl h
  intro c' fs' rs' he h'
  by_cases hz : I.level{ls}.eval ![] = 0
  · by_cases hsub : I.Subsingleton E
    · obtain rfl := hsub.unique s c c'
      obtain rfl := funext fun f => ((h hz hsub).1 f).trans ((h' hz hsub).1 f).symm
      obtain rfl := funext fun j => ((h hz hsub).2 j).trans ((h' hz hsub).2 j).symm
      rfl
    · simp [result, hz, hsub]
  · simp only [propVal_of_ne_zero hz, entryValue] at he
    have ⟨htag, hvals⟩ := pair_inj.mp he
    obtain rfl := Fin.ext (numeral_injective (pair_inj.mp htag).2)
    have ⟨hf, hr⟩ := pair_inj.mp hvals
    rw [encode_injective hf, encode_injective hr]

end StrongInductiveModel

end Block

namespace StrongInductiveModel

open Filter

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
  {ls : Fin ι.nlevels → Level 0} (M : StrongInductiveModel.{u} E I ls)
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs : Slots.{u} (ι.ctors s c).nposFields}

theorem layer_iff {ε : SemEnv.{u} ζ 0} {X : ι.Key → Set ZFSet} {key : ι.Key} {x : ZFSet} :
    Layer ε I ls ps as X key x ↔
    ∃ c, ∃ fs : Slots (ι.ctors key.1 c).nfields, ∃ rs : Slots (ι.ctors key.1 c).nposFields,
      (Ctx.domains ε ![] I.params{ls} (I.ctors key.1 c).ordinaryTele{ls} ps).Fits fs ∧
      (∀ j, rs j ∈ ((I.ctors key.1 c).positive j){ls}.values ε ![] X as (Fin.append ps fs)) ∧
      (fun i => ε[Fin.append ps fs]⟦((I.ctors key.1 c).targetIndices i){ls}⟧) = key.2 ∧
      propVal (I.level{ls}.eval ![]) (entryValue key.1 c fs rs) = x := by
  constructor
  · intro h
    cases h with
    | ctor s c fs rs hf hr => exact ⟨c, fs, rs, hf, hr, rfl, rfl⟩
  · rintro ⟨c, fs, rs, hf, hr, hi, he⟩
    change Layer _ _ _ _ _ _ ⟨key.1, key.2⟩ x
    rw [← hi, ← he]
    exact .ctor _ c fs rs hf hr

theorem ordinary_map {ζ₂ : Sigs} {ε : SemEnv.{u} ζ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    (pre : ζ ≤ ζ₂) (hm : SemEnv.Agrees pre ε ε₂) :
    Ctx.domains ε₂ ![] (I.map pre).params{ls} ((I.map pre).ctors s c).ordinaryTele{ls} ps =
      Ctx.domains ε ![] I.params{ls} (I.ctors s c).ordinaryTele{ls} ps := by
  simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL]
  exact Ctx.domains_map pre hm _ _

theorem operator_map {ζ₂ : Sigs} {ε : SemEnv.{u} ζ 0} {ε₂ : SemEnv.{u} ζ₂ 0}
    (pre : ζ ≤ ζ₂) (hm : SemEnv.Agrees pre ε ε₂) :
    operator ε₂ (I.map pre) ls ps as = operator ε I ls ps as := by
  ext X key x
  change Layer _ _ _ _ _ _ _ _ ↔ Layer _ _ _ _ _ _ _ _
  simp only [layer_iff, ordinary_map pre hm]
  simp [Inductive.map, Ctor.map, ← PosField.map_instL, PosField.values_map pre hm,
    ← Expr.map_instL, Expr.denote_map pre hm]

theorem carrier_iff {key : ι.Key} {x : ZFSet} :
    x ∈ M.meaning.carrier ps as key ↔ Layer M.interp I ls ps as (M.meaning.carrier ps as) key x :=
      by
  have he := (operator M.interp I ls ps as).map_lfp
  exact Iff.of_eq (congrArg (fun Y => x ∈ Y key) he.symm)

theorem carrier_erased (hz : I.level{ls}.eval ![] = 0) (key : ι.Key)
    (x : ZFSet) (hx : x ∈ M.meaning.carrier ps as key) :
    x = proof := by
  cases (M.carrier_iff.mp hx) with
  | ctor => simp [hz]

theorem ordinary_ctx (hp : M.interp[![]] ⊨ ps : I.params{ls}) (hf : (M.ordinary s c ps).Fits fs) :
    M.interp[![]] ⊨ Fin.append ps fs : (I.params ++ (I.ctors s c).ordinaryTele){ls} := by
  rw [Ctx.instL_append]
  exact hp.append hf

theorem semField (hp : M.interp[![]] ⊨ ps : I.params{ls}) (hf : (M.ordinary s c ps).Fits fs)
    (j : Fin (ι.ctors s c).nposFields) :
    SemField E M.interp I ls ps (Fin.append ps fs) ((I.ctors s c).positive j){ls} :=
  ((M.wf.ctors s c).positive j).semField M hp (M.ordinary_ctx hp hf) (Subst.denote_wkN ps fs)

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
    (hr : ∀ j, rs j ∈ ((I.ctors s c).positive j){ls}.values M.interp ![] X as (Fin.append ps fs))
    (hz : I.level{ls}.eval ![] = 0) (hs : I.Subsingleton E ∨ Projectible ι s c) :
    (∀ f, fs f = proof) ∧ (∀ j, rs j = proof) := by
  have zero {l : Level ι.nlevels} (hl : l ≤ I.level) : l{ls}.eval ![] = 0 :=
    Nat.eq_zero_of_le_zero ((Level.inst_mono ls hl ![]).trans_eq hz)
  exact ⟨fun f => M.ordinary_eq_proof hp hf f (hs.elim (fun h => h.field_eval_zero hz f)
      (fun h => zero (M.wf.projection_field_level h f))),
    fun j => (M.semField hp hf j).erased M.earlier ha
      (fun h key x hx => M.carrier_erased h key x (hX key hx))
      (by simpa using (hs.elim (fun h => h.positive_eval_zero hz j)
        (fun h => zero (M.wf.projection_positive_level h j)))) (hr j)⟩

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
  have hlevel {l} (h : I.LevelOK l) : l{ls}.eval ![] ≤ k + 1 :=
    (h.inst_le (ls := ls) (by intro he; simp [he] at hz) ![]).trans hl
  let X (W : ZFSet.{u}) (_ : ι.Key.{u}) : Set ZFSet := {x | x ∈ W}
  have hctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
      ∀ᶠ W in closedFilter k, ∀ fs : Subtype (M.ordinary s c ps).Fits,
      (∀ f, fs.val f ∈ W) ∧ ∀ j, ∀ x ∈ ((I.ctors s c).positive j){ls}.values M.interp ![]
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
        (fun _ _ => Eventually.of_forall fun _ _ hx => hx) (by simpa using hlevel (hc.levelOK j))
  have h := eventually_all.mpr fun s => eventually_all.mpr (hctor s)
  apply (hclosed.and h).mono
  intro W ⟨hw, hc⟩
  change (operator M.interp I ls ps (as W)).lfp ≤ X W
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
    exact exists_mem_type_of_eventually (M.carrier_bounded hp hl.le (ha.bounded k))

variable {hs hs₁ hs₂ : ι.Sections.{u}} {r₁ r₂ : ι.Key.{u} → ZFSet.{u} → ZFSet.{u}}
  (mins : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)) (qs : ι.Choices.{u})

theorem step_congr (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as)
    (hh : ∀ i xs, (Ctx.domains M.interp ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
      Set.EqOn (hs₁ i xs) (hs₂ i xs) (as i xs))
    {X : ι.Key → Set ZFSet} (hX : X ≤ M.meaning.carrier ps as)
    (hr : ∀ key, Set.EqOn (r₁ key) (r₂ key) (X key)) (key : ι.Key) :
    Set.EqOn (M.step ps hs₁ mins qs r₁ key) (M.step ps hs₂ mins qs r₂ key)
      (operator M.interp I ls ps as X key) := by
  intro x hx
  change Layer M.interp I ls ps as X key x at hx
  cases hx with
  | ctor s c fs rs hf hposFds =>
    have her := fun hz h => M.fields_erased hp ha hf hX hposFds hz (.inl h)
    have he : M.hypotheses ps hs₁ qs r₁ s c fs rs = M.hypotheses ps hs₂ qs r₂ s c fs rs := by
      funext j
      exact (M.semField hp hf j).hyp_congr M.earlier ha
        (fun hz key x hx => M.carrier_erased hz key x (hX key hx)) hh hr (qs s c j fs) (hposFds j)
    rw [M.step_eq ps hs₁ mins qs r₁ s c _ fs rs her, M.step_eq ps hs₂ mins qs r₂ s c _ fs rs her,
      he]

theorem run_eq (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as)
    {key : ι.Key} {x : ZFSet} (hx : x ∈ M.meaning.carrier ps as key) :
    M.meaning.run ps hs mins qs key x =
      M.step ps hs mins qs (M.meaning.run ps hs mins qs) key x := by
  change FixedPoint.run (M.step ps hs mins qs) key x = _
  exact FixedPoint.equation (operator M.interp I ls ps as) (fun X hX f g hg key =>
    M.step_congr (hs₁ := hs) (hs₂ := hs) mins qs hp ha (fun _ _ _ _ _ => rfl) hX hg key) hx

theorem run_congr (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as)
    (hh : ∀ i xs, (Ctx.domains M.interp ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
      Set.EqOn (hs₁ i xs) (hs₂ i xs) (as i xs)) (key : ι.Key) {x : ZFSet}
    (hx : x ∈ M.meaning.carrier ps as key) :
    M.meaning.run ps hs₁ mins qs key x = M.meaning.run ps hs₂ mins qs key x := by
  let P j y := M.meaning.run ps hs₁ mins qs j y = M.meaning.run ps hs₂ mins qs j y
  refine FixedPoint.induction (operator M.interp I ls ps as) P ?_ hx
  intro j y hy' hy
  let X k := {z ∈ M.meaning.carrier ps as k | P k z}
  exact (M.run_eq mins qs hp ha hy').trans
    ((M.step_congr (X := X) mins qs hp ha hh (fun _ _ h => h.1)
      (fun _ _ h => h.2) j hy).trans (M.run_eq mins qs hp ha hy').symm)

end StrongInductiveModel

section Inductive

open StrongInductiveModel

variable {ζ : Sigs}

/--
The block and its interpretation come from a strong inductive model over a prefix
on which the semantic environments agree.
-/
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
  have ⟨p, model, hε, hb, hdecl⟩ := h
  refine ⟨p.trans pre, model, ?_, ?_, (ha η ls).trans hdecl⟩
  · exact hε.trans ha
  · rw [Env.get_map pre, Entry.block_map, hb, Inductive.map_map]

variable {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {I : Inductive ζ ι}
  {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs : Slots.{u} (ι.ctors s c).nposFields}

theorem Inductive.Sound.regular (h : Inductive.Sound E ε η ls) :
    RegularBlock ε (E.get η).block ls (ε.get η ls) := by
  have ⟨pre, M, hm, hb, hd⟩ := h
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

theorem Inductive.Sound.carrier_small (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as) :
    ∃ W ∈ S_ ((E.get η).block.level{ls}.eval ![]), ∀ key, ∀ x ∈ (ε.get η ls).carrier ps as key,
      x ∈ W := by
  have ⟨pre, M, hm, hb, hd⟩ := h
  rw [hb] at hp ha ⊢
  rw [hd]
  exact M.carrier_small (hp.params_of_map pre.sigs hm) (ha.of_map pre.sigs hm)

theorem Inductive.Sound.small (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as) (key : ι.Key) :
    (ε.get η ls).block ps as key ∈ S_ ((E.get η).block.level{ls}.eval ![]) := by
  have ⟨_, hw, hsub⟩ := h.carrier_small hp ha
  exact mem_sort_of_subset hw fun x hx => hsub key x (mem_sep.mp hx).2

theorem Inductive.Sound.carrier_eq (h : Inductive.Sound E ε η ls) :
    (ε.get η ls).carrier ps as = (operator ε (E.get η).block ls ps as).lfp := by
  have ⟨pre, M, hm, hb, hd⟩ := h
  rw [hb, hd, operator_map pre.sigs hm]
  rfl

theorem Inductive.Sound.block_eq (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as) :
    (fun key => {x | x ∈ (ε.get η ls).block ps as key}) =
      (operator ε (E.get η).block ls ps as).lfp := by
  rw [← h.carrier_eq]
  have ⟨_, hw, hsub⟩ := h.carrier_small hp ha
  rw [← h.regular.level] at hw
  funext key
  exact Set.ext fun x => ⟨fun hx => (mem_sep.mp hx).2,
    fun hx => mem_sep.mpr ⟨mem_sUnion.mpr ⟨_, hw, hsub key x hx⟩, hx⟩⟩

theorem Inductive.Sound.invert (h : Inductive.Sound E ε η ls) (hb : (E.get η).block = I)
    {is : Slots (ι.nindices s)} {a : ZFSet}
    (ha : a ∈ (ε.get η ls).block ps as ⟨s, is⟩) :
    ∃ c, ∃ xs : Slots (ι.ctors s c).nfields,
      (∀ f, xs f ∈ ε[Fin.append ps (fun i : Fin f.val => xs (i.castLE f.isLt.le))]⟦
        ((I.ctors s c).ordinary f).type{ls}⟧) ∧
      ∀ i, ε[Fin.append ps xs]⟦((I.ctors s c).targetIndices i){ls}⟧ = is i := by
  subst I
  have hx := (mem_sep.mp ha).2
  rw [h.carrier_eq, ← OrderHom.map_lfp] at hx
  have ⟨c, fs, _, hf, _, hv, _⟩ := layer_iff.mp hx
  refine ⟨c, fs, ?_, congrFun hv⟩
  intro f
  have h := hf f
  simp only [Ctx.domains] at h
  split at h
  · rwa [Ctx.proj_instL, Ctx.proj_ofEntries] at h
  · simp at h

theorem Inductive.Sound.induction (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as) (P : ι.Key → ZFSet → Prop)
    (hc : ∀ s c (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nposFields),
      (Ctx.domains ε ![] (E.get η).block.params{ls}
        ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs →
      (∀ j, rs j ∈ (((E.get η).block.ctors s c).positive j){ls}.values ε ![]
        (fun key => {x ∈ (ε.get η ls).block ps as key | P key x}) as (Fin.append ps fs)) →
      P ⟨s, fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧⟩
        (propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs)))
    (key : ι.Key) (x : ZFSet) (hx : x ∈ (ε.get η ls).block ps as key) :
    P key x := by
  have he := h.block_eq hp ha
  refine FixedPoint.induction (operator ε (E.get η).block ls ps as) P ?_ (he.le _ hx)
  rw [← he]
  intro j y _ hy
  cases hy with
  | ctor s c fs rs hf hr => exact hc s c fs rs hf hr

theorem Inductive.Sound.mem (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as)
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get η).block.ctors s c).positive j){ls}.values ε ![]
      (fun key => {x | x ∈ (ε.get η ls).block ps as key}) as (Fin.append ps fs)) :
    propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs) ∈
      (ε.get η ls).block ps as
        ⟨s, fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧⟩ := by
  change _ ∈ (fun key => {x | x ∈ (ε.get η ls).block ps as key}) _
  rw [h.block_eq hp ha, ← OrderHom.map_lfp]
  rw [h.block_eq hp ha] at hr
  exact .ctor s c fs rs hf hr

theorem Inductive.Sound.ctor (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as)
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get η).block.ctors s c).positive j){ls}.values ε ![]
      (fun key => {x | x ∈ (ε.get η ls).block ps as key}) as (Fin.append ps fs)) :
    (Projectible ι s c → (E.get η).block.level{ls}.eval ![] = 0 →
      (∀ f, fs f = proof) ∧ (∀ j, rs j = proof)) ∧
    ∀ (hs : ι.Sections) (mins : (s : Fin ι.nsorts) → Slots (ι.nctors s)) (qs : ι.Choices),
    let r := (ε.get η ls).run ps hs mins qs
    r ⟨s, fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧⟩
      (propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs)) =
      result (E := E) (I := (E.get η).block) (ls := ls)
        (Aczel.apps (Aczel.apps (mins s c) fs) (Fin.interleave rs fun j =>
          (((E.get η).block.ctors s c).positive j){ls}.hyp ε ![] r hs
            (Fin.append ps fs) (qs s c j fs) (rs j))) := by
  rw [h.block_eq hp ha, ← h.carrier_eq] at hr
  have ⟨pre, M, hm, hb, hd⟩ := h
  rename_i I₀
  rw [hb] at hp ha hf hr ⊢
  rw [hd] at hr ⊢
  have hp₀ := hp.params_of_map pre.sigs hm
  have ha₀ := (ha.of_map pre.sigs hm).erased
  rw [ordinary_map pre.sigs hm] at hf
  simp only [Inductive.map, Ctor.map, ← PosField.map_instL, PosField.values_map pre.sigs hm] at hr
  have her := M.fields_erased hp₀ ha₀ hf le_rfl hr
  refine ⟨fun hs hz => her hz (.inr hs), ?_⟩
  intro hs mins qs
  have hx := M.carrier_iff.mpr (.ctor s c fs rs hf hr)
  have hs' := M.run_eq (hs := hs) mins qs hp₀ ha₀ hx
  rw [M.step_eq ps hs mins qs _ s c _ fs rs (fun hz h => her hz (.inl h))] at hs'
  simp only [StrongInductiveModel.result, Inductive.subsingleton_map I₀ pre]
  simp only [Inductive.map, Ctor.map, ← Expr.map_instL, Expr.denote_map pre.sigs hm,
    ← PosField.map_instL, PosField.hyp_map pre.sigs hm]
  exact hs'

end Inductive

section Fibre

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0}
  {ι : IndSig} {I : Inductive ζ ι} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {n : Nat} {γ : Slots.{u} n}
  {d : FieldSig ι.toIndArity} {fd : PosField ζ 0 n d}

theorem Inductive.Sound.semField (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs)
    (j : Fin (ι.ctors s c).nposFields) :
    SemField E ε (E.get η).block ls ps (Fin.append ps fs)
      (((E.get η).block.ctors s c).positive j){ls} := by
  have ⟨pre, M, hm, hb, _⟩ := h
  rw [hb] at hp hf ⊢
  rw [StrongInductiveModel.ordinary_map pre.sigs hm] at hf
  simpa [Inductive.map, Ctor.map, ← PosField.map_instL] using
    (M.semField (hp.params_of_map pre.sigs hm) hf j).map pre hm

theorem Inductive.Sound.target (h : Inductive.Sound E ε η ls)
    (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (hf : (Ctx.domains ε ![] (E.get η).block.params{ls}
      ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs) :
    (Ctx.domains ε ![] (E.get η).block.params{ls} ((E.get η).block.indices s){ls} ps).Fits
      (fun i => ε[Fin.append ps fs]⟦(((E.get η).block.ctors s c).targetIndices i){ls}⟧) := by
  have ⟨pre, M, hm, hb, hd⟩ := h
  rename_i I₀
  rw [hb] at hp hf ⊢
  have hp' := hp.params_of_map pre.sigs hm
  rw [StrongInductiveModel.ordinary_map pre.sigs hm] at hf
  have hctx := M.ordinary_ctx hp' hf
  have htarget : (Ctx.domains M.interp ![] I₀.params{ls} (I₀.indices s){ls} ps).Fits
      (fun i => M.interp[Fin.append ps fs]⟦(((I₀.ctors s c).targetIndices i){ls})⟧) := by
    intro i
    have ht := (M.sound (((M.wf.ctors s c).targetIndices i).instLevel ls) _ hctx).mem
    rw [Inductive.indexType_instL, Inductive.indexType, Expr.denote_subst, Fin.append_comp] at ht
    rw [Subst.wkN_instL, Subst.denote_wkN] at ht
    simp only [Ctx.domains, ite_eq_left hp']
    rw [Ctx.proj_instL]
    exact ht
  simpa [Inductive.map, Ctor.map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm,
    ← Expr.map_instL, Expr.denote_map pre.sigs hm] using htarget

end Fibre

section Constructor

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {F : Eliminator ζ 0 n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nposFields}

theorem Ctor.positive_mem {C : Ctor ζ ι s c}
    {fds : Subst ζ 0 (ι.ctors s c).nfields n} {posFds : Subst ζ 0 (ι.ctors s c).nposFields n}
    (hr : ∀ j, ε[γ]⟦posFds j⟧ ∈ ε[γ]⟦C.positiveFieldExpr a fds j⟧)
    (j : Fin (ι.ctors s c).nposFields) :
    ε[γ]⟦posFds j⟧ ∈ (C.positive j){a.levels}.values ε ![] (a.denote ε ![] γ)
      (a.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦a.params ·⟧) (ε[γ]⟦fds ·⟧)) := by
  have h : ε[γ]⟦posFds j⟧ ∈ {x | x ∈ ε[γ]⟦C.positiveFieldExpr a fds j⟧} := hr j
  rw [positiveFieldExpr, PosField.instantiatedType, PosField.denote_type,
    PosField.values_subst, Fin.append_comp] at h
  exact h

theorem Eliminator.field_values (E : Env ζ) (F : Eliminator ζ 0 n ι)
    (fs : Slots (ι.ctors s c).nfields) (j : Fin (ι.ctors s c).nposFields) :
    {x | x ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧} =
      (((E.get F.args.head).block.ctors s c).positive j){F.args.levels}.values ε ![]
        (F.args.denote ε ![] γ) (F.args.denoteInputs ε ![] γ)
          (Fin.append (ε[γ]⟦F.args.params ·⟧) fs) := by
  rw [field, PosField.interpret_type, PosField.denote_type]
  change ((F.args.posField E s c j).values ε ![]
    ((F.args.subst (Subst.wkN _)).denote ε ![] (Fin.append γ fs))
    ((F.args.subst (Subst.wkN _)).denoteInputs ε ![] (Fin.append γ fs)) (Fin.append γ fs)) = _
  simp [IndArgs.posField, Expr.denote_substLiftN, Subst.wkN, Expr.denote]

theorem Eliminator.field_value (E : Env ζ) (F : Eliminator ζ 0 n ι)
    (fs : Slots (ι.ctors s c).nfields) (j : Fin (ι.ctors s c).nposFields) (x : ZFSet) :
    ε[Fin.snoc (Fin.append γ fs) x]⟦(F.field E s c j).value⟧ =
      (((E.get F.args.head).block.ctors s c).positive j){F.args.levels}.hyp ε ![]
        (F.denote ε ![] γ) (F.denoteSections ε ![] γ) (Fin.append (ε[γ]⟦F.args.params ·⟧) fs)
        (F.denoteChoices ε ![] γ s c j fs) x := by
  simp [field, PosField.denote_interpret, IndArgs.posField, Expr.denote_substLiftN, Subst.wkN,
    Expr.denote, denoteChoices]

end Constructor

section Case

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {γ : Slots.{u} n} {F : Eliminator ζ 0 n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs ys : Slots.{u} (ι.ctors s c).nposFields}

theorem Ctx.proj_mem_substN {m k : Nat} {Δ : Ctx ζ 0 m (m + k)} {Γ : Ctx ζ 0 0 m}
    {ps : Subst ζ 0 m n} {xs : Slots k} (hp : ε[![]] ⊨ (ε[γ]⟦ps ·⟧) : Γ)
    (hx : (Ctx.domains ε ![] Γ Δ (ε[γ]⟦ps ·⟧)).Fits xs) (i : Fin k) :
    xs i ∈ ε[Fin.append γ (fun j => xs (j.castLE i.isLt.le))]⟦(Δ.substN ps k).proj i⟧ := by
  rw [Ctx.proj_substN, Expr.denote_substLiftN_append]
  simpa [Ctx.domains, hp] using hx i

theorem Eliminator.motive_mem
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    {is : Slots (ι.nindices s)} {x : ZFSet}
    (hi : (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.indices s){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits is)
    (hx : x ∈ F.args.denote ε ![] γ ⟨s, is⟩)
    (hm : ε[γ]⟦F.motive s⟧ ∈ ε[γ]⟦F.motiveType s E⟧) :
    ι.applyMotive (ε[γ]⟦F.motive ·⟧) ⟨s, is⟩ x ∈ S_ (F.level.eval ![]) := by
  let Δ := (E.get F.args.head).block.indexTele F.args.levels s F.args.params
  let a := F.args.subst (Subst.wkN (ι.nindices s))
  let A := a.ind s (Expr.boundVars n (ι.nindices s) 0)
  change ε[γ]⟦F.motive s⟧ ∈ ε[γ]⟦Δ.pi (.forallE A (.sort F.level))⟧ at hm
  have h := Ctx.apps_mem Δ (xs := is) hm (Ctx.proj_mem_substN hp hi)
  have hx' : x ∈ ε[Fin.append γ is]⟦A⟧ := by
    simpa [A, a, IndArgs.ind, IndArgs.denote, IndArgs.denoteInputs,
      Subst.wkN, Expr.boundVars, Expr.denote, Expr.denote_substLiftN] using! hx
  exact Aczel.app_mem h hx'

theorem Eliminator.case_mem
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (hf : (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.ctors s c).ordinaryTele{F.args.levels}
        (ε[γ]⟦F.args.params ·⟧)).Fits fs)
    (hr : ∀ j, rs j ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧)
    (hy : ∀ j, ys j ∈ ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).predicate⟧)
    (hm : ε[γ]⟦F.minor s c⟧ ∈ ε[γ]⟦F.caseFnType E s c⟧) :
    Aczel.apps (Aczel.apps ε[γ]⟦F.minor s c⟧ fs) (Fin.interleave rs ys) ∈
      ι.applyMotive (ε[γ]⟦F.motive ·⟧)
        ⟨s, fun i => ε[Fin.append (ε[γ]⟦F.args.params ·⟧) fs]⟦
          (((E.get F.args.head).block.ctors s c).targetIndices i){F.args.levels}⟧⟩
        (propVal (ε.get F.args.head F.args.levels).level (entryValue s c fs rs)) := by
  let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Θ := Lifting.tele (F.field E s c)
  change ε[γ]⟦F.minor s c⟧ ∈ ε[γ]⟦(Δ ++ Θ).pi (F.caseType E s c)⟧ at hm
  rw [Ctx.pi, Tele.foldr_append] at hm
  have h := Ctx.apps_mem Δ (xs := fs) hm (Ctx.proj_mem_substN hp hf)
  have h' := Lifting.apps_mem (F.field E s c) h hr hy
  have hrs (j : Fin (ι.ctors s c).nposFields) :
      ε[Fin.append (Fin.append γ fs) (Fin.interleave rs ys)]⟦(ι.ctors s c).casePositive j⟧ =
        rs j := by
    change Fin.append (Fin.append γ fs) (Fin.interleave rs ys)
      (Fin.natAdd (n + (ι.ctors s c).nfields) ⟨2 * j.val, by omega⟩) = rs j
    rw [Fin.append_right, Fin.interleave_left]
  simpa [Eliminator.caseType, Eliminator.iotaType, Eliminator.targetIndices, Ctor.targetIndex,
    CtorSig.caseOrdinary, Expr.boundVars, IndArgs.ctor,
    Subst.wkN, Expr.denote, Fin.append_comp, IndSig.applyMotive, hrs] using! h'

end Case

section Structure

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {maj : Expr ζ 0 n}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nposFields}

theorem Inductive.Sound.cases {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {ps : Slots ι.nparams} {as : ι.Inputs} {is : Slots (ι.nindices s)} {x : ZFSet}
    (h : Inductive.Sound E ε η ls) (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as)
    (hx : x ∈ (ε.get η ls).block ps as ⟨s, is⟩) :
    ∃ c, ∃ fs : Slots (ι.ctors s c).nfields, ∃ rs : Slots (ι.ctors s c).nposFields,
      (Ctx.domains ε ![] (E.get η).block.params{ls}
        ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs ∧
      (∀ j, rs j ∈ (((E.get η).block.ctors s c).positive j){ls}.values ε ![]
        (fun key => {x | x ∈ (ε.get η ls).block ps as key}) as (Fin.append ps fs)) ∧
      propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs) = x := by
  change x ∈ (fun key => {x | x ∈ (ε.get η ls).block ps as key}) _ at hx
  rw [h.block_eq hp ha, ← OrderHom.map_lfp] at hx
  have ⟨c, fs, rs, hf, hr, _, he⟩ := StrongInductiveModel.layer_iff.mp hx
  rw [h.block_eq hp ha]
  exact ⟨c, fs, rs, hf, hr, he⟩

theorem Inductive.Sound.projection (h : Inductive.Sound E ε a.head a.levels)
    (hs : Projectible ι s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hf : (Ctx.domains ε ![] (E.get a.head).block.params{a.levels}
      ((E.get a.head).block.ctors s c).ordinaryTele{a.levels} (ε[γ]⟦a.params ·⟧)).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get a.head).block.ctors s c).positive j){a.levels}.values ε ![]
      (a.denote ε ![] γ) (a.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦a.params ·⟧) fs))
    (he : propVal ((E.get a.head).block.level{a.levels}.eval ![]) (entryValue s c fs rs) =
      ε[γ]⟦maj⟧)
    (f : (ι.ctors s c).Field) :
    ε[γ]⟦.proj f.index maj⟧ = Sum.elim fs rs f := by
  rw [Expr.denote, ← he]
  by_cases hz : (E.get a.head).block.level{a.levels}.eval ![] = 0
  · have ⟨hf₀, hr₀⟩ := (h.ctor hp ha hf hr).1 hs hz
    cases f with
    | inl f => simp [hz, hf₀ f]
    | inr j => simp [hz, hr₀ j]
  · simp [propVal_of_ne_zero hz, fieldValue_entryValue f]

end Structure

section Choice

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {F : Eliminator ζ 0 n ι} {s : Fin ι.nsorts}

/--
On each admissible field value, the section given by the first choice agrees with
the induction hypothesis given by the second and inhabits its predicate.
-/
structure SemChoiceEq (E : Env ζ) (ε : SemEnv.{u} ζ 0) (Γ : Ctx ζ 0 0 n)
    (F : Eliminator ζ 0 n ι) {d : FieldSig ι.toIndArity}
    (fd : PosField ζ 0 n d) (q₁ q₂ : FieldElim ζ 0 n d) : Prop where
  hyp : ∀ {γ : Slots n} {X : ι.Key → Set ZFSet} {as : ι.Inputs}
    {r : ι.Key → ZFSet → ZFSet} {hs : ι.Sections},
    ε[![]] ⊨ γ : Γ →
    ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels} →
    SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ) →
    SemField E ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧) γ fd →
    X ≤ F.args.denote ε ![] γ →
    as ≤ F.args.denoteInputs ε ![] γ →
    (∀ key, ∀ x ∈ X key, F.denote ε ![] γ key x = r key x ∧
      F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x) →
    (∀ i xs, (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.inputs i){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits xs →
      ∀ x ∈ as i xs, F.denoteSections ε ![] γ i xs x = hs i xs x ∧
      F.denoteSections ε ![] γ i xs x ∈ ε[Fin.snoc (Fin.append γ xs) x]⟦F.predicates i⟧) →
    ∀ x ∈ fd.values ε ![] X as γ,
      ε[Fin.snoc γ x]⟦(fd.interpret E F q₁).value⟧ = fd.hyp ε ![] r hs γ (q₂.denote ε ![] γ) x ∧
      ε[Fin.snoc γ x]⟦(fd.interpret E F q₁).value⟧ ∈ ε[Fin.snoc γ x]⟦(fd.interpret
        E F q₁).predicate⟧

theorem SemChoiceEq.subst {m : Nat} {Δ : Ctx ζ 0 0 m} {δ : Slots m} {σ : Subst ζ 0 n m}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ 0 m d} {q₁ q₂}
    {X : ι.Key → Set ZFSet} {as : ι.Inputs} {r : ι.Key → ZFSet → ZFSet} {hs : ι.Sections}
    (h : SemChoiceEq E ε Δ (F.subst σ) fd q₁ q₂) (hσ : (ε[δ]⟦σ ·⟧) = γ)
    (hδ : ε[![]] ⊨ δ : Δ)
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (ha : SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ))
    (hd : SemField E ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧) δ fd)
    (hx : X ≤ F.args.denote ε ![] γ) (hb : as ≤ F.args.denoteInputs ε ![] γ)
    (hr : ∀ key, ∀ x ∈ X key, F.denote ε ![] γ key x = r key x ∧
      F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x)
    (hh : ∀ i ys, (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.inputs i){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits ys →
      ∀ x ∈ as i ys, F.denoteSections ε ![] γ i ys x = hs i ys x ∧
      F.denoteSections ε ![] γ i ys x ∈ ε[Fin.snoc (Fin.append γ ys) x]⟦F.predicates i⟧)
    (x : ZFSet) (hm : x ∈ fd.values ε ![] X as δ) :
    let L := fd.interpret E (F.subst σ) q₁
    ε[Fin.snoc δ x]⟦L.value⟧ = fd.hyp ε ![] r hs δ (q₂.denote ε ![] δ) x ∧
    ε[Fin.snoc δ x]⟦L.value⟧ ∈ ε[Fin.snoc δ x]⟦L.predicate⟧ := by
  have he := h.hyp (X := X) (as := as) (r := r) (hs := hs) hδ
  simp only [Subst.comp, Expr.denote_subst, hσ, IndArgs.denoteInputs_subst, IndArgs.denote_subst,
    Eliminator.denote_subst, Eliminator.denoteSections_subst, Expr.denote_substLift,
    Expr.denote_substLiftN, Fin.append_left, Fin.append_right] at he
  exact he hp ha hd hx hb hr hh x hm

end Choice

section Elimination

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {F : Eliminator ζ 0 n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nposFields}

theorem SmallInputs.mono {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0}
    {ps : Slots ι.nparams} {as₁ as₂ : ι.Inputs} (h : SmallInputs ε I ls ps as₁)
    (ha : as₂ ≤ as₁) :
    SmallInputs ε I ls ps as₂ := by
  constructor
  intro i xs hx
  have ⟨A, hA, he⟩ := h.small i xs hx
  exact exists_mem_sort_of_subset hA (he ▸ ha i xs)

variable {as : ι.Inputs.{u}} {hs : ι.Sections.{u}}

theorem Inductive.Sound.run (h : Inductive.Sound E ε F.args.head F.args.levels)
    (hγ : ε[![]] ⊨ γ : Γ)
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (ha : SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ))
    (hb : as ≤ F.args.denoteInputs ε ![] γ)
    (hh : ∀ i xs, (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.inputs i){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits xs →
      ∀ x ∈ as i xs, F.denoteSections ε ![] γ i xs x = hs i xs x ∧
      F.denoteSections ε ![] γ i xs x ∈ ε[Fin.snoc (Fin.append γ xs) x]⟦F.predicates i⟧)
    (hl : (E.get F.args.head).block.RecAllowed E F.level)
    (hm : ∀ s, ε[γ]⟦F.motive s⟧ ∈ ε[γ]⟦F.motiveType s E⟧)
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
      FieldElim ζ 0 (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (hc : ∀ s c, ε[γ] ⊨ F.minor s c ≡ mins s c : F.caseFnType E s c)
    (hq : ∀ s c j, SemChoiceEq E ε
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.posField E s c j) (F.choices s c j) (qs s c j))
    (key : ι.Key) (x : ZFSet)
    (hx : x ∈ (ε.get F.args.head F.args.levels).block (ε[γ]⟦F.args.params ·⟧) as key) :
    F.denote ε ![] γ key x =
      (ε.get F.args.head F.args.levels).run (ε[γ]⟦F.args.params ·⟧) hs (ε[γ]⟦mins · ·⟧)
        (fun s c j fs => (qs s c j).denote ε ![] (Fin.append γ fs)) key x ∧
    F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x := by
  let I := (E.get F.args.head).block
  let J := ε.get F.args.head F.args.levels
  let ps : Slots ι.nparams := (ε[γ]⟦F.args.params ·⟧)
  let qs₂ : ι.Choices := fun s c j fs => (qs s c j).denote ε ![] (Fin.append γ fs)
  let r₂ := J.run ps hs (ε[γ]⟦mins · ·⟧) qs₂
  let P (key : ι.Key) (x : ZFSet) : Prop :=
    F.denote ε ![] γ key x = r₂ key x ∧
    F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x
  apply h.induction hp (ha.mono hb) P _ key x hx
  intro s c fs rs hf hr
  let X (key : ι.Key) : Set ZFSet := {x ∈ J.block ps as key | P key x}
  let fd (j : Fin (ι.ctors s c).nposFields) := ((I.ctors s c).positive j){F.args.levels}
  let ys (j : Fin (ι.ctors s c).nposFields) :=
    ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).value⟧
  let key' : ι.Key :=
    ⟨s, fun i => ε[Fin.append ps fs]⟦((I.ctors s c).targetIndices i){F.args.levels}⟧⟩
  let x' := propVal (I.level{F.args.levels}.eval ![]) (entryValue s c fs rs)
  have hX : X ≤ (fun key => {x | x ∈ J.block ps as key}) := fun _ _ hx => hx.1
  have hD : X ≤ F.args.denote ε ![] γ := fun key x hx => J.block_mono ps hb key (hX key hx)
  have hr' (j : Fin (ι.ctors s c).nposFields) :=
    (fd j).values_mono hX le_rfl (hr j)
  have htypes (j : Fin (ι.ctors s c).nposFields) :
      rs j ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧ := by
    change rs j ∈ {x | x ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧}
    rw [F.field_values E fs j]
    exact (fd j).values_mono hD hb (hr j)
  have hγ' : ε[![]] ⊨ Fin.append γ fs :
      (Γ ++ (I.ctors s c).ordinaryFieldTele F.args.levels F.args.params) :=
    SemCtx.substN F.args.params rfl hp hγ hf
  have hσ : (ε[Fin.append γ fs]⟦F.args.params.liftN (ι.ctors s c).nfields ·⟧) =
    Fin.append ps fs := by
    rw [Expr.denote_substLiftN]
    simp [ps]
  have hys (j : Fin (ι.ctors s c).nposFields) :
      ys j = (fd j).hyp ε ![] r₂ hs (Fin.append ps fs) (qs₂ s c j fs) (rs j) ∧
      ys j ∈ ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).predicate⟧ := by
    have hfield : SemField E ε I F.args.levels ps (Fin.append γ fs) (F.args.posField E s c j) :=
      (h.semField hp hf j).subst _ hσ
    have hval : rs j ∈ (F.args.posField E s c j).values ε ![] X as (Fin.append γ fs) := by
      rw [IndArgs.posField, PosField.values_subst, hσ]
      exact hr j
    have he := (hq s c j).subst (Subst.denote_wkN γ fs)
      hγ' hp ha hfield hD hb (fun _ _ hx => hx.2) hh _ hval
    simpa [ys, fd, qs₂, Eliminator.field, IndArgs.posField, hσ] using he
  let ys₁ (j : Fin (ι.ctors s c).nposFields) := (fd j).hyp ε ![] (F.denote ε ![] γ)
    (F.denoteSections ε ![] γ) (Fin.append ps fs) (F.denoteChoices ε ![] γ s c j fs) (rs j)
  let ys₂ (j : Fin (ι.ctors s c).nposFields) := (fd j).hyp ε ![] r₂ hs
    (Fin.append ps fs) (qs₂ s c j fs) (rs j)
  have hy₁ : ys₁ = ys := funext fun j => (F.field_value E fs j (rs j)).symm
  have hy₂ : ys₂ = ys := funext fun j => (hys j).1.symm
  let v := Aczel.apps (Aczel.apps ε[γ]⟦F.minor s c⟧ fs) (Fin.interleave rs ys)
  have run := (h.ctor hp (ha.mono hb) hf hr').2
  have hv₁ : F.denote ε ![] γ key' x' = StrongInductiveModel.result (E := E) (I :=
    I) (ls := F.args.levels) v := by
    have he : F.denote ε ![] γ key' x' =
        StrongInductiveModel.result
          (Aczel.apps (Aczel.apps ε[γ]⟦F.minor s c⟧ fs) (Fin.interleave rs ys₁)) :=
      run (F.denoteSections ε ![] γ)
        (ε[γ]⟦F.minor · ·⟧) (F.denoteChoices ε ![] γ)
    rw [hy₁] at he
    exact he
  have hv₂ : r₂ key' x' = StrongInductiveModel.result (E := E) (I := I) (ls := F.args.levels) v :=
    by
    have he : r₂ key' x' =
        StrongInductiveModel.result
          (Aczel.apps (Aczel.apps ε[γ]⟦mins s c⟧ fs) (Fin.interleave rs ys₂)) :=
      run hs (ε[γ]⟦mins · ·⟧) qs₂
    rw [hy₂, ← (hc s c).eq] at he
    exact he
  have hcase : v ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key' x' := by
    have he := Eliminator.case_mem hp hf htypes (fun j => (hys j).2) (hc s c).mem
    rw [h.regular.level] at he
    exact he
  change P key' x'
  constructor
  · exact hv₁.trans hv₂.symm
  · rw [hv₁, StrongInductiveModel.result]
    by_cases hz : I.level{F.args.levels}.eval ![] = 0 ∧ ¬ I.Subsingleton E
    · rw [ite_eq_left hz]
      have hl₀ : F.level = .zero := hl.resolve_left (fun hl' => hz.2 (hl'.subsingleton hz.1))
      have hx' : x' ∈ F.args.denote ε ![] γ key' :=
        J.block_mono ps hb key' (h.mem hp (ha.mono hb) hf hr')
      have ht := Eliminator.motive_mem hp (h.target hp hf) hx' (hm s)
      rw [hl₀, Level.eval_zero] at ht
      rw [eq_verum_of_mem ht hcase]
      exact proof_mem_verum
    · rw [ite_eq_right hz]
      exact hcase

end Elimination

end Metalean
