/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive.Constructor

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev Codes (ι : IndSig) := (s : Fin ι.nsorts) → Fin (ι.nctors s) → CtorCode ι

variable {ι : IndSig} {level : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {key : ι.Key} {z : ZFSet} {motive : ι.Key → ZFSet → ZFSet}
  {minors : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet}
  {γ : Slots ι.nparams} {codes : Codes ι}

noncomputable def entryValue {m l n k : Nat} (s : Fin m) (c : Fin l)
    (args : Slots n × Slots k) : ZFSet :=
  pair (pair (numeral s.val) (numeral c.val)) (pair (encode args.1) (encode args.2))

inductive Generated (codes : Codes ι) (γ : Slots ι.nparams) : ι.Key → ZFSet → Prop where
  | ctor {s c args} :
    (codes s c).Shape γ args →
    (∀ p : (codes s c).Branch (Fin.append γ args.1),
      Generated codes γ ((codes s c).childKey p) ((codes s c).child args.2 p)) →
    Generated codes γ ((codes s c).targetIndex γ args) (entryValue s c args)

inductive Evaluates (codes : Codes ι)
    (level : Nat) (minors : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet)
    (γ : Slots ι.nparams) : ZFSet → ZFSet → Prop where
  | ctor {s c args x} {run : ZFSet → ZFSet} :
    entryValue s c args = x →
    (codes s c).Shape γ args →
    (∀ p : (codes s c).Branch (Fin.append γ args.1),
      Evaluates codes level minors γ ((codes s c).child args.2 p)
        (run ((codes s c).child args.2 p))) →
    Evaluates codes level minors γ x ((codes s c).applyMinor level run γ (minors s c) args)

theorem Evaluates.unique {v₁ v₂ : ZFSet}
    (h₁ : Evaluates codes level minors γ z v₁) (h₂ : Evaluates codes level minors γ z v₂) :
    v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | @ctor s c args x _ he _ _ ih =>
    subst x
    have .ctor he₂ _ hrec := h₂
    have ⟨htag, ha⟩ := pair_inj.mp he₂
    have ⟨hs, hc⟩ := pair_inj.mp htag
    cases Fin.ext (numeral_injective hs)
    cases Fin.ext (numeral_injective hc)
    have ⟨ho, hr⟩ := pair_inj.mp ha
    cases Prod.ext (encode_injective ho) (encode_injective hr)
    exact CtorCode.applyMinor_congr _ fun p => ih p (hrec p)

noncomputable def runRec (codes : Codes ι)
    (level : Nat) (minors : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet)
    (γ : Slots ι.nparams) (x : ZFSet) : ZFSet :=
  Classical.epsilon (Evaluates codes level minors γ x)

theorem Generated.evaluates (h : Generated codes γ key z) :
    Evaluates codes level minors γ z (runRec codes level minors γ z) := by
  induction h with
  | ctor hargs _ ih => exact Classical.epsilon_spec ⟨_, .ctor rfl hargs ih⟩

theorem runRec_iota {args : (codes s c).Args} (ha : (codes s c).Shape γ args)
    (hc : ∀ p : (codes s c).Branch (Fin.append γ args.1),
      Generated codes γ ((codes s c).childKey p) ((codes s c).child args.2 p)) :
    runRec codes level minors γ (entryValue s c args) =
      (codes s c).applyMinor level (runRec codes level minors γ) γ (minors s c) args :=
  (Generated.ctor ha hc).evaluates.unique
    (.ctor rfl ha fun p => (hc p).evaluates)

def StepSound (codes : Codes ι)
    (motive : ι.Key → ZFSet → ZFSet) (level : Nat)
    (minors : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet) (γ : Slots ι.nparams) : Prop :=
  ∀ s c (args : (codes s c).Args), (codes s c).Shape γ args →
  (∀ p : (codes s c).Branch (Fin.append γ args.1),
      Generated codes γ ((codes s c).childKey p) ((codes s c).child args.2 p)) →
  ∀ run : ZFSet → ZFSet,
  (∀ p : (codes s c).Branch (Fin.append γ args.1),
    run ((codes s c).child args.2 p) ∈
      motive ((codes s c).childKey p) ((codes s c).child args.2 p)) →
  (codes s c).applyMinor level run γ (minors s c) args ∈
    motive ((codes s c).targetIndex γ args) (entryValue s c args)

theorem Generated.runRec_mem (h : Generated codes γ key z)
    (hstep : StepSound codes motive level minors γ) :
    runRec codes level minors γ z ∈ motive key z := by
  induction h with
  | ctor ha hc ih =>
    rw [runRec_iota ha hc]
    exact hstep _ _ _ ha hc _ ih

noncomputable def IndSig.applyMotive (ι : IndSig) (level : Nat) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... $(propVal level value)]

end Metalean
