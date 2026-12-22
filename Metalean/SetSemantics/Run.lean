/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Properties

public section

universe u

namespace Metalean.StrongInductiveModel

open ZFSet Filter

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
  {ls : Fin ι.nlevels → Level 0} (M : StrongInductiveModel.{u} E I ls)
  {ps : Slots.{u} ι.nparams} {as : ι.Inputs.{u}}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs : Slots.{u} (ι.ctors s c).nposFields}

variable {hs hs₁ hs₂ : ι.Sections.{u}} {r₁ r₂ : ι.Key.{u} → ZFSet.{u} → ZFSet.{u}}
  (mins : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)) (qs : ι.Choices.{u})

theorem step_congr (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as)
    (hh : ∀ i xs, (Ctx.domains M.interp ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
      Set.EqOn (hs₁ i xs) (hs₂ i xs) (as i xs))
    {X : ι.Key → Set ZFSet} (hX : X ≤ M.meaning.carrier ps as)
    (hr : ∀ key, Set.EqOn (r₁ key) (r₂ key) (X key)) (key : ι.Key) :
    Set.EqOn (M.step ps hs₁ mins qs r₁ key) (M.step ps hs₂ mins qs r₂ key)
      (M.operator ps as X key) := by
  intro x hx
  change M.Layer ps as X key x at hx
  cases hx with
  | ctor s c fs rs hf hposFds =>
    have her := M.fields_erased hp ha hf hX hposFds
    have he : M.hypotheses ps hs₁ qs r₁ s c fs rs = M.hypotheses ps hs₂ qs r₂ s c fs rs := by
      funext j
      exact (M.semField hp hf j).hyp_congr M.earlier ha
        (fun hz key x hx => M.carrier_erased hz key x (hX key hx)) hh hr (qs s c j fs) (hposFds j)
    rw [M.step_eq ps hs₁ mins qs r₁ s c _ fs rs her, M.step_eq ps hs₂ mins qs r₂ s c _ fs rs her, he]

theorem run_eq (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as)
    {key : ι.Key} {x : ZFSet} (hx : x ∈ M.meaning.carrier ps as key) :
    M.meaning.run ps hs mins qs key x =
      M.step ps hs mins qs (M.meaning.run ps hs mins qs) key x := by
  change FixedPoint.run (M.step ps hs mins qs) key x = _
  exact FixedPoint.equation (M.operator ps as) (fun X hX f g hg key =>
    M.step_congr (hs₁ := hs) (hs₂ := hs) mins qs hp ha (fun _ _ _ _ _ => rfl) hX hg key) hx

theorem run_congr (hp : M.interp[![]] ⊨ ps : I.params{ls})
    (ha : ErasedInputs M.interp I ls ps as)
    (hh : ∀ i xs, (Ctx.domains M.interp ![] I.params{ls} (I.inputs i){ls} ps).Fits xs →
      Set.EqOn (hs₁ i xs) (hs₂ i xs) (as i xs)) (key : ι.Key) {x : ZFSet}
    (hx : x ∈ M.meaning.carrier ps as key) :
    M.meaning.run ps hs₁ mins qs key x = M.meaning.run ps hs₂ mins qs key x := by
  let X (key : ι.Key) : Set ZFSet :=
    {x ∈ M.meaning.carrier ps as key | M.meaning.run ps hs₁ mins qs key x = M.meaning.run ps hs₂ mins qs key x}
  have hX : X ≤ M.meaning.carrier ps as := fun _ _ hx => hx.1
  have hΦ : M.operator ps as X ≤ X := by
    intro key x hx
    have hx' : x ∈ M.meaning.carrier ps as key := (M.operator ps as).map_le_lfp hX key hx
    have he := M.step_congr mins qs hp ha hh hX (fun _ _ hx => hx.2) key hx
    exact ⟨hx', (M.run_eq mins qs hp ha hx').trans (he.trans (M.run_eq mins qs hp ha hx').symm)⟩
  exact ((M.operator ps as).lfp_le hΦ key hx).2

end Metalean.StrongInductiveModel
