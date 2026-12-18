/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Regular

public section

universe u

namespace Metalean

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs} {ι : IndSig} {ε : SemEnv.{u} ζ 0}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0}
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}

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

theorem SmallInputs.of_map {ε₂ : SemEnv.{u} ζ₂ 0} (pre : Sigs.Prefix ζ ζ₂)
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

end Metalean
