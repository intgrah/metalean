/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Order.FixedPoint
public import Metalean.SetSemantics.Regular

@[expose] public noncomputable section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
  {ls : Fin ι.nlevels → Level 0}

def IndSig.applyMotive (ι : IndSig) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... value]

namespace StrongInductiveModel

variable (M : StrongInductiveModel.{u} E I ls)

def targetValues (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  M.interp[γ]⟦((I.ctors s c).targetIndices i){ls}⟧

abbrev ordinary (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
  Ctx.domains M.interp ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}

inductive Layer (M : StrongInductiveModel.{u} E I ls) (ps : Slots ι.nparams)
    (as : ι.Inputs) (X : ι.Key → Set ZFSet) : ι.Key → ZFSet → Prop where
  | ctor (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nrecFields) :
    (M.ordinary s c ps).Fits fs →
    (∀ j, rs j ∈ ((I.ctors s c).recursive j){ls}.values M.interp ![] X as (Fin.append ps fs)) →
    Layer M ps as X ⟨s, M.targetValues s c (Fin.append ps fs)⟩
      (propVal (I.level{ls}.eval ![]) (entryValue s c fs rs))

def operator (ps : Slots ι.nparams) :
    ι.Inputs.{u} →o ((ι.Key.{u} → Set ZFSet.{u}) →o (ι.Key.{u} → Set ZFSet.{u})) where
  toFun as :=
    { toFun := fun X key => {x | M.Layer ps as X key x}
      monotone' := by
        intro X₁ X₂ hx key x h
        cases h with
        | ctor s c fs rs hf hr =>
          exact .ctor s c fs rs hf fun j => RecField.values_mono _ hx le_rfl (hr j) }
  monotone' := by
    intro as₁ as₂ ha X key x h
    cases h with
    | ctor s c fs rs hf hr =>
      exact .ctor s c fs rs hf fun j => RecField.values_mono _ le_rfl ha (hr j)

variable (ps : Slots.{u} ι.nparams) (hs : ι.Sections.{u})
  (mins : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)) (qs : ι.Choices.{u})
  (r : ι.Key.{u} → ZFSet.{u} → ZFSet.{u})

def hypotheses (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nrecFields)
    (j : Fin (ι.ctors s c).nrecFields) : ZFSet :=
  ((I.ctors s c).recursive j){ls}.hyp M.interp ![] r hs (Fin.append ps fs) (qs s c j fs) (rs j)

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
  carrier ps := OrderHom.lfp.comp (M.operator ps)
  run ps hs mins qs := FixedPoint.run (M.step ps hs mins qs)

theorem step_eq (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (is : Slots (ι.nindices s))
    (fs : Slots (ι.ctors s c).nfields) (rs : Slots (ι.ctors s c).nrecFields)
    (h : I.level{ls}.eval ![] = 0 → I.Subsingleton E → (∀ f, fs f = proof) ∧ (∀ j, rs j = proof)) :
    M.step ps hs mins qs r ⟨s, is⟩ (propVal (I.level{ls}.eval ![]) (entryValue s c fs rs)) =
      result (E := E) (I := I) (ls := ls)
        (Aczel.apps (Aczel.apps (mins s c) fs) (Fin.interleave rs (M.hypotheses ps hs qs r s c fs rs))) := by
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

end Metalean
