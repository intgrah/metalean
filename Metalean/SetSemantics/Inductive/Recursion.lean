/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Batteries.Data.Fin.Coding
public import Metalean.SetSemantics.Inductive.Constructor

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {n m level : Nat} {nctors : Fin m → Nat} {s : Fin m} {c : Fin (nctors s)}
  {key z : ZFSet} {motive : ZFSet → ZFSet → ZFSet}
  {minors : (s : Fin m) → Fin (nctors s) → ZFSet}
  {γ : Slots n} {codes : (s : Fin m) → Fin (nctors s) → CtorCode n}

def tagOf (s : Fin m) (c : Fin (nctors s)) : Nat :=
  (Fin.encodeSigma nctors ⟨s, c⟩).val

theorem tagOf_injective {s₁ s₂ : Fin m} {c₁ : Fin (nctors s₁)} {c₂ : Fin (nctors s₂)}
    (h : tagOf s₁ c₁ = tagOf s₂ c₂) :
    (⟨s₁, c₁⟩ : (s : Fin m) × Fin (nctors s)) = ⟨s₂, c₂⟩ := by
  simpa using congrArg (Fin.decodeSigma nctors)
    (Fin.ext h : Fin.encodeSigma nctors ⟨s₁, c₁⟩ = Fin.encodeSigma nctors ⟨s₂, c₂⟩)

noncomputable def sortKey (s : Fin m) (vis : Slots n) : ZFSet :=
  pair (numeral s.val) (encode vis)

noncomputable def entryValue {k : Nat} (tag : Nat) (args : Slots n × Slots k) : ZFSet :=
  pair (numeral tag) (pair (encode args.1) (encode args.2))

inductive Generated (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (γ : Slots n) : ZFSet → ZFSet → Prop where
  | ctor {s c args} :
    (codes s c).Shape γ args →
    (∀ f δ, Reachable (· = Fin.append γ args.1) ((codes s c).recursive f).tele δ →
      Generated codes γ (((codes s c).recursive f).index δ)
        (SemTele.app ((codes s c).recursive f).tele δ (args.2 f))) →
    Generated codes γ ((codes s c).targetIndex γ args) (entryValue (tagOf s c) args)

inductive Evaluates (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (level : Nat) (minors : (s : Fin m) → Fin (nctors s) → ZFSet)
    (γ : Slots n) : ZFSet → ZFSet → Prop where
  | ctor {s c args x} {run : ZFSet → ZFSet} :
    entryValue (tagOf s c) args = x →
    (codes s c).Shape γ args →
    (∀ f δ, Reachable (· = Fin.append γ args.1) ((codes s c).recursive f).tele δ →
      Evaluates codes level minors γ (SemTele.app ((codes s c).recursive f).tele δ (args.2 f))
        (run (SemTele.app ((codes s c).recursive f).tele δ (args.2 f)))) →
    Evaluates codes level minors γ x ((codes s c).applyMinor level run γ (minors s c) args)

theorem Evaluates.unique {v₁ v₂ : ZFSet}
    (h₁ : Evaluates codes level minors γ z v₁) (h₂ : Evaluates codes level minors γ z v₂) :
    v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | @ctor s c args x _ he _ _ ih =>
    subst x
    have .ctor he₂ _ hrec := h₂
    have ⟨htag, ha⟩ := pair_inj.mp he₂
    cases tagOf_injective (numeral_injective htag)
    have ⟨ho, hr⟩ := pair_inj.mp ha
    cases Prod.ext (encode_injective ho) (encode_injective hr)
    exact CtorCode.applyMinor_congr _ fun f δ hδ => ih f δ hδ (hrec f δ hδ)

noncomputable def runRec (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (level : Nat) (minors : (s : Fin m) → Fin (nctors s) → ZFSet)
    (γ : Slots n) (x : ZFSet) : ZFSet :=
  Classical.epsilon (Evaluates codes level minors γ x)

theorem Generated.evaluates (h : Generated codes γ key z) :
    Evaluates codes level minors γ z (runRec codes level minors γ z) := by
  induction h with
  | ctor hargs _ ih => exact Classical.epsilon_spec ⟨_, .ctor rfl hargs ih⟩

theorem runRec_iota {args : (codes s c).Args} (ha : (codes s c).Shape γ args)
    (hc : ∀ f δ, Reachable (· = Fin.append γ args.1) ((codes s c).recursive f).tele δ →
      Generated codes γ (((codes s c).recursive f).index δ)
        (SemTele.app ((codes s c).recursive f).tele δ (args.2 f))) :
    runRec codes level minors γ (entryValue (tagOf s c) args) =
      (codes s c).applyMinor level (runRec codes level minors γ) γ (minors s c) args :=
  (Generated.ctor ha hc).evaluates.unique
    (.ctor rfl ha fun f δ hδ => (hc f δ hδ).evaluates)

def StepSound (codes : (s : Fin m) → Fin (nctors s) → CtorCode n)
    (motive : ZFSet → ZFSet → ZFSet) (level : Nat)
    (minors : (s : Fin m) → Fin (nctors s) → ZFSet) (γ : Slots n) : Prop :=
  ∀ s c (args : (codes s c).Args), (codes s c).Shape γ args →
  (∀ f δ, Reachable (· = Fin.append γ args.1) ((codes s c).recursive f).tele δ →
    Generated codes γ (((codes s c).recursive f).index δ)
      (SemTele.app ((codes s c).recursive f).tele δ (args.2 f))) →
  ∀ run : ZFSet → ZFSet,
  (∀ f δ, Reachable (· = Fin.append γ args.1) ((codes s c).recursive f).tele δ →
    run (SemTele.app ((codes s c).recursive f).tele δ (args.2 f)) ∈
      motive (((codes s c).recursive f).index δ)
        (SemTele.app ((codes s c).recursive f).tele δ (args.2 f))) →
  (codes s c).applyMinor level run γ (minors s c) args ∈
    motive ((codes s c).targetIndex γ args) (entryValue (tagOf s c) args)

theorem Generated.runRec_mem (h : Generated codes γ key z)
    (hstep : StepSound codes motive level minors γ) :
    runRec codes level minors γ z ∈ motive key z := by
  induction h with
  | ctor ha hc ih =>
    rw [runRec_iota ha hc]
    exact hstep _ _ _ ha hc _ ih

variable {count : Nat} {arities : Fin count → Nat}
  {vms : Fin count → ZFSet.{u}} {value : ZFSet.{u}}

noncomputable def bundleMotive (level : Nat) (arities : Fin count → Nat)
    (vms : Fin count → ZFSet) (key value : ZFSet) : ZFSet :=
  Function.extend (fun p : (s : Fin count) × Slots (arities s) => sortKey p.1 p.2)
    (fun p => [zf|$(vms p.1) $(p.2)... $(propVal level value)]) (fun _ => ∅) key

theorem bundleMotive_apply (s : Fin count) (vis : Slots (arities s)) :
    bundleMotive level arities vms (sortKey s vis) value =
      [zf|$(vms s) vis... $(propVal level value)] := by
  have hi : Function.Injective
      (fun p : (s : Fin count) × Slots.{u} (arities s) => sortKey p.1 p.2) := by
    intro ⟨s₁, is₁⟩ ⟨s₂, is₂⟩ h
    have ⟨hs, his⟩ := pair_inj.mp h
    obtain rfl : s₁ = s₂ := Fin.ext (numeral_injective hs)
    exact congrArg (Sigma.mk s₁) (encode_injective his)
  unfold bundleMotive
  exact hi.extend_apply _ _ ⟨s, vis⟩

end Metalean
