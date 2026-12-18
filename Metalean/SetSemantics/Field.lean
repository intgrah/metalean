/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Denotation
public import Metalean.Syntax.Inductive.Iota

@[expose] public noncomputable section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
  {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {γ : Slots.{u} n}

theorem IndSig.Interp.block_mono (J : ι.Interp) (ps : Slots ι.nparams)
    {as₁ as₂ : ι.Inputs} (ha : as₁ ≤ as₂) (i : ι.Key) :
    J.block ps as₁ i ⊆ J.block ps as₂ i := by
  intro x hx
  have ⟨hv, h⟩ := mem_sep.mp hx
  exact mem_sep.mpr ⟨hv, (J.carrier ps).mono ha i h⟩

def RecField.values (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (X : ι.Key.{u} → Set ZFSet.{u}) (as : ι.Inputs.{u})
    {n : Nat} (γ : Slots n) {d : FieldSig ι.toIndArity} : RecField ζ ℓ n d → Set ZFSet.{u}
  | .const t _ => {x | x ∈ ε[ν; γ]⟦t⟧}
  | .pi t _ b =>
    {x | ∃ f, (∀ z ∈ ε[ν; γ]⟦t⟧, f z ∈ b.values ε ν X as (γ.snoc z)) ∧ x = Aczel.lam ε[ν; γ]⟦t⟧ f}
  | .leaf (t := s) is => X ⟨s, (ε[ν; γ]⟦is ·⟧)⟩
  | .input (i := i) xs => as i (ε[ν; γ]⟦xs ·⟧)
  | .nested (t := t) η ls ps args is =>
    {x | x ∈ (ε.get η ls).block (ε[ν; γ]⟦ps ·⟧)
      (fun i xs => (args i).values ε ν X as (Fin.append γ xs))
      ⟨t, (ε[ν; γ]⟦is ·⟧)⟩}

theorem RecField.values_mono {X₁ X₂ : ι.Key.{u} → Set ZFSet.{u}} {as₁ as₂ : ι.Inputs}
    (fd : RecField ζ ℓ n d) (hx : X₁ ≤ X₂) (ha : as₁ ≤ as₂) :
    fd.values ε ν X₁ as₁ γ ⊆ fd.values ε ν X₂ as₂ γ := by
  induction fd with
  | const => exact Set.Subset.rfl
  | pi t u b ih =>
    intro x ⟨f, hf, he⟩
    exact ⟨f, fun z hz => ih (hf z hz), he⟩
  | leaf => exact hx _
  | input => exact ha _ _
  | nested η ls ps args is ih =>
    exact fun _ h => (ε.get η ls).block_mono _ (fun i xs => ih i) _ h

def RecField.hyp (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (r : ι.Key.{u} → ZFSet.{u} → ZFSet.{u}) (hs : ι.Sections.{u})
    {n : Nat} (γ : Slots n) {d : FieldSig ι.toIndArity} :
    RecField ζ ℓ n d → SemChoice.{u} d → ZFSet.{u} → ZFSet.{u}
  | _, .skip => id
  | .pi t _ b, .pi q => fun x =>
    Aczel.lam ε[ν; γ]⟦t⟧ fun z => b.hyp ε ν r hs (γ.snoc z) (q z) (Aczel.app x z)
  | .leaf (t := s) is, .leaf => r ⟨s, (ε[ν; γ]⟦is ·⟧)⟩
  | .input (i := i) xs, .input => hs i (ε[ν; γ]⟦xs ·⟧)
  | .nested (t := t) η ls ps args is, .nested mins qs es =>
    (ε.get η ls).run (ε[ν; γ]⟦ps ·⟧)
      (fun i xs => (args i).hyp ε ν r hs (Fin.append γ xs) (es i xs))
      mins qs ⟨t, (ε[ν; γ]⟦is ·⟧)⟩

@[simp] theorem RecField.hyp_skip (fd : RecField ζ ℓ n d)
    (r : ι.Key → ZFSet → ZFSet) (hs : ι.Sections) :
    fd.hyp ε ν r hs γ .skip = id := by
  rw [hyp]

def IndArgs.denoteInputs (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
    (a : IndArgs ζ ℓ n ι) : ι.Inputs.{u} :=
  fun i xs => {x | x ∈ ε[ν; Fin.append γ xs]⟦a.inputs i⟧}

def IndArgs.denote (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
    (a : IndArgs ζ ℓ n ι) (key : ι.Key) : Set ZFSet.{u} :=
  {x | x ∈ (ε.get a.head a.levels).block (ε[ν; γ]⟦a.params ·⟧) (a.denoteInputs ε ν γ) key}

def Eliminator.denoteSections (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (F : Eliminator ζ ℓ n ι) : ι.Sections.{u} :=
  fun i xs x => ε[ν; Fin.snoc (Fin.append γ xs) x]⟦F.sections i⟧

def Eliminator.denoteChoices (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (F : Eliminator ζ ℓ n ι) : ι.Choices.{u} :=
  fun s c j fs => (F.choices s c j).denote ε ν (Fin.append γ fs)

def Eliminator.denote (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (F : Eliminator ζ ℓ n ι) : ι.Key.{u} → ZFSet.{u} → ZFSet.{u} :=
  (ε.get F.args.head F.args.levels).run (ε[ν; γ]⟦F.args.params ·⟧)
    (F.denoteSections ε ν γ) (ε[ν; γ]⟦F.minor · ·⟧) (F.denoteChoices ε ν γ)

end Metalean
