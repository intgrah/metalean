/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Coding
public import Metalean.Syntax.Sig

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev IndSig.Key (ι : IndSig) := (s : Fin ι.nsorts) × Slots (ι.nindices s)

variable {ι : IndSig} {n b : Nat} {block : ι.Key → ZFSet}
  {run₁ run₂ : ι.Key → ZFSet → ZFSet}

noncomputable def recFieldSet
    (Δ : SemTele n b) (index : Slots b → ι.Key) (block : ι.Key → ZFSet) : Dom n :=
  Δ.pi fun γ => block (index γ)

structure CtorRecCode (ι : IndSig) (n : Nat) : Type (u + 1) where
  arity : Nat
  tele : SemTele n (n + arity)
  index : Slots (n + arity) → ι.Key

noncomputable def CtorRecCode.recMap (code : CtorRecCode ι n) (run : ι.Key → ZFSet → ZFSet)
    (γ : Slots n) (value : ZFSet) : ZFSet :=
  code.tele.lam (fun δ => run (code.index δ) (SemTele.app code.tele δ value)) γ

structure CtorCode (ι : IndSig) : Type (u + 1) where
  nfields : Nat
  nrecFields : Nat
  ordinary : SemTele ι.nparams (ι.nparams + nfields)
  recursive : Fin nrecFields → CtorRecCode ι (ι.nparams + nfields)
  target : Slots (ι.nparams + nfields) → ι.Key

namespace CtorCode

abbrev Args (code : CtorCode.{u} ι) := Slots.{u} code.nfields × Slots.{u} code.nrecFields

abbrev Branch (code : CtorCode ι) (δ : Slots (ι.nparams + code.nfields)) :=
  (f : Fin code.nrecFields) × {ξ // Reachable (· = δ) (code.recursive f).tele ξ}

noncomputable def child (code : CtorCode ι) (fields : Slots code.nrecFields)
    {δ : Slots (ι.nparams + code.nfields)} (p : code.Branch δ) : ZFSet :=
  SemTele.app (code.recursive p.1).tele p.2.val (fields p.1)

def childKey (code : CtorCode ι) {δ : Slots (ι.nparams + code.nfields)}
    (p : code.Branch δ) : ι.Key :=
  (code.recursive p.1).index p.2.val

structure Shape (code : CtorCode ι) (γ : Slots ι.nparams) (args : code.Args) : Prop where
  ordinary : Reachable (· = γ) code.ordinary (Fin.append γ args.1)
  canonical : ∀ f, (code.recursive f).tele.lam
    (fun δ => SemTele.app (code.recursive f).tele δ (args.2 f)) (Fin.append γ args.1) = args.2 f

structure Valid (code : CtorCode ι) (block : ι.Key → ZFSet) (γ : Slots ι.nparams) (args : code.Args) :
    Prop where
  ordinary : Reachable (· = γ) code.ordinary (Fin.append γ args.1)
  recursive : ∀ f, args.2 f ∈ recFieldSet (code.recursive f).tele
    (code.recursive f).index block (Fin.append γ args.1)

variable {code : CtorCode ι} {γ : Slots ι.nparams} {args : code.Args}

theorem Valid.shape (ha : code.Valid block γ args) : code.Shape γ args :=
  ⟨ha.ordinary, fun f => SemTele.lam_app _ _ _ (ha.recursive f)⟩

theorem Valid.child_mem (ha : code.Valid block γ args) (p : code.Branch (Fin.append γ args.1)) :
    code.child args.2 p ∈ block (code.childKey p) :=
  Reachable.app_mem p.2.property (ha.recursive p.1)

theorem Shape.valid (ha : code.Shape γ args)
    (h : ∀ p : code.Branch (Fin.append γ args.1), code.child args.2 p ∈ block (code.childKey p)) :
    code.Valid block γ args := by
  refine ⟨ha.ordinary, fun f => ?_⟩
  rw [← ha.canonical f]
  exact Reachable.lam_mem_pi (fun ξ hξ => h ⟨f, ξ, hξ⟩) _ rfl

noncomputable def applyMinor (run : ι.Key → ZFSet → ZFSet) (code : CtorCode ι)
    (γ : Slots ι.nparams) (minor : ZFSet) (args : code.Args) : ZFSet :=
  [zf|minor $(args.1)... $(args.2)...
    $(fun f => (code.recursive f).recMap run (Fin.append γ args.1) (args.2 f))...]

theorem applyMinor_congr (minor : ZFSet)
    (h : ∀ p : code.Branch (Fin.append γ args.1),
      run₁ (code.childKey p) (code.child args.2 p) = run₂ (code.childKey p) (code.child args.2 p)) :
    code.applyMinor run₁ γ minor args = code.applyMinor run₂ γ minor args := by
  unfold applyMinor
  congr 1
  funext f
  exact SemTele.fold_congr _ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) _
    fun ξ hξ => h ⟨f, ξ, hξ⟩

noncomputable def targetIndex (code : CtorCode ι) (γ : Slots ι.nparams) (args : code.Args) : ι.Key :=
  code.target (Fin.append γ args.1)

end CtorCode

end Metalean
