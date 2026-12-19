/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Context
public import Metalean.SetSemantics.Field
public import Metalean.SetTheory.ZFC.ClosureFilter
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Typing.InstLevel

@[expose] public section

universe u

namespace Metalean

open ZFSet Filter

variable {ζ : Sigs} {ι : IndSig} {ε : SemEnv.{u} ζ 0}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0} {J : ι.Interp.{u}}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}

structure ErasedInputs (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots.{u} ι.nparams) (as : ι.Inputs.{u}) : Prop where
  proof : ∀ i, (I.inputLevels i){ls}.eval ![] = 0 →
    ∀ xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
    ∀ x ∈ as i xs, x = ZFSet.proof

structure BoundedInputs (ε : SemEnv.{u} ζ 0) (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0)
    (ps : Slots.{u} ι.nparams) (k : Nat) (as : ZFSet.{u} → ι.Inputs.{u}) : Prop where
  erased : ∀ W, ErasedInputs ε I ls ps (as W)
  bound : ∀ i, (I.inputLevels i){ls}.eval ![] ≤ k + 1 →
    ∀ xs, (Ctx.domains ε ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
    ∀ᶠ W in closedFilter k, ∀ x ∈ as W i xs, x ∈ W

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

theorem RegularBlock.map {ζ₂ : Sigs} {ε₂ : SemEnv.{u} ζ₂ 0}
    (pre : Sigs.Prefix ζ ζ₂) (hmap : SemEnv.Agrees pre ε ε₂)
    (h : RegularBlock ε I ls J) :
    RegularBlock ε₂ (I.map pre) ls J := by
  have hps {ps : Slots ι.nparams} (hp : ε₂[![]] ⊨ ps : (I.map pre).params{ls}) :
      ε[![]] ⊨ ps : I.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre hmap] using hp
  have he {ps : Slots ι.nparams} {as : ι.Inputs}
      (ha : ErasedInputs ε₂ (I.map pre) ls ps as) : ErasedInputs ε I ls ps as := by
    constructor
    simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using ha.proof
  constructor
  · exact h.level
  · intro ps as₁ as₂ hp ha
    apply h.mono (hps hp)
    simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using ha
  · intro ps k as hp hl ha
    apply h.bounded (hps hp) hl
    exact ⟨fun W => he (ha.erased W), by
      simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using ha.bound⟩
  · intro ps as hs₁ hs₂ hp ha hh
    apply h.congr (hps hp) (he ha)
    simpa [Inductive.map, ← Ctx.map_instL, Ctx.domains_map pre hmap] using hh

structure StrongInductiveModel (E : Env ζ) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level 0) where
  interp : SemEnv.{u} ζ 0
  env : EnvWF E
  wf : InductiveWF E I
  sound : SemSound E interp ![]
  earlier : ∀ {κ} (η : Head ζ (.inductive κ)) us,
    RegularBlock interp (E.get η).block us (interp.get η us)

end Metalean
