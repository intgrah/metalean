/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.Typing.Inductive
public import Metalean.Typing.InstLevel
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.Syntax.Sig

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev IndSig.Key (ι : IndSig) := (s : Fin ι.nsorts) × Slots (ι.nindices s)

abbrev CtorSig.Args {nsorts : Nat} (sig : CtorSig nsorts) :=
  Slots.{u} sig.nfields × Slots.{u} sig.nrecFields

noncomputable def entryValue {m l n k : Nat} (s : Fin m) (c : Fin l)
    (args : Slots n × Slots k) : ZFSet :=
  pair (pair (numeral s.val) (numeral c.val)) (pair (encode args.1) (encode args.2))

noncomputable def IndSig.applyMotive (ι : IndSig) (vms : Fin ι.nsorts → ZFSet)
    (key : ι.Key) (value : ZFSet) : ZFSet :=
  [zf|$(vms key.1) $(key.2)... value]

variable {ζ₁ : Sigs} {E₁ : Env ζ₁} {ι : IndSig} {I : Inductive ζ₁ ι}
  {ls : Fin ι.nlevels → Level 0}

structure StrongInductiveModel (E₁ : Env ζ₁) (I : Inductive ζ₁ ι)
    (ls : Fin ι.nlevels → Level 0) where
  atoms : Atom ζ₁ 0 → ZFSet.{u}
  env : EnvWF E₁
  wf : InductiveWF E₁ I
  sound : SemSound E₁ atoms ![]

namespace StrongInductiveModel

variable (model : StrongInductiveModel.{u} E₁ I ls)

noncomputable def targetValues (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots (ι.nparams + (ι.ctors s c).nfields)) (i : Fin (ι.nindices s)) : ZFSet :=
  model.atoms[γ]⟦((I.ctors s c).targetIndices i){ls}⟧

noncomputable abbrev ordinary (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :=
  Ctx.domains model.atoms ![] I.params{ls} (I.ctors s c).ordinaryTele{ls}

noncomputable abbrev recursive (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) :=
  Ctx.domains model.atoms ![] (I.params{ls} ++ (I.ctors s c).ordinaryTele{ls})
    ((I.ctors s c).recursive f).tele{ls}

noncomputable def index (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nrecFields) (δ : Slots (ι.nparams + (ι.ctors s c).nfields))
    (xs : Slots ((ι.ctors s c).recursiveArity f)) : ι.Key :=
  ⟨(ι.ctors s c).recursiveTarget f,
    (model.atoms[Fin.append δ xs]⟦((I.ctors s c).recursive f).indices{ls} ·⟧)⟩

abbrev Branch (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (δ : Slots (ι.nparams + (ι.ctors s c).nfields)) :=
  (f : Fin (ι.ctors s c).nrecFields) × Subtype (model.recursive s c f δ).Fits

open scoped Classical in
noncomputable def pack (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (γ : Slots ι.nparams) (values : Slots (ι.ctors s c).nfields)
    (children : model.Branch s c (Fin.append γ values) → ZFSet) : (ι.ctors s c).Args :=
  (values, fun f =>
    let D := model.recursive s c f (Fin.append γ values)
    D.fold Aczel.lam fun xs => if h : D.Fits xs then children ⟨f, xs, h⟩ else ∅)

inductive Generated (model : StrongInductiveModel.{u} E₁ I ls) (level : Nat)
    (γ : Slots ι.nparams) : ι.Key → ZFSet → Prop where
  | ctor {s c} {values : Slots (ι.ctors s c).nfields}
    {children : model.Branch s c (Fin.append γ values) → ZFSet} :
    (model.ordinary s c γ).Fits values →
    (∀ p, Generated model level γ (model.index s c p.1 (Fin.append γ values) p.2.val) (children p)) →
    Generated model level γ ⟨s, model.targetValues s c (Fin.append γ values)⟩
      (propVal level (entryValue s c (model.pack s c γ values children)))

end StrongInductiveModel

end Metalean
