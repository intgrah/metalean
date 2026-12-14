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

abbrev CtorSig.Args {nsorts : Nat} (sig : CtorSig nsorts) :=
  Slots.{u} sig.nfields × Slots.{u} sig.nrecFields

structure CtorCode (ι : IndSig) (sig : CtorSig ι.nsorts) : Type (u + 1) where
  ordinary : Slots.{u} ι.nparams → Domains.{u} sig.nfields
  recursive (f : Fin sig.nrecFields) (δ : Slots.{u} (ι.nparams + sig.nfields)) :
    Domains.{u} (sig.recursiveArity f)
  index (f : Fin sig.nrecFields) (δ : Slots.{u} (ι.nparams + sig.nfields))
    (xs : Slots.{u} (sig.recursiveArity f)) : ι.Key
  target (δ : Slots.{u} (ι.nparams + sig.nfields)) : ι.Key

namespace CtorCode

variable {ι : IndSig} {sig : CtorSig ι.nsorts} {block : ι.Key → ZFSet}
  {run₁ run₂ : ι.Key → ZFSet → ZFSet}

noncomputable def domain (code : CtorCode ι sig) (f : Fin sig.nrecFields)
    (block : ι.Key → ZFSet) (δ : Slots (ι.nparams + sig.nfields)) : ZFSet :=
  (code.recursive f δ).fold Aczel.pi fun xs => block (code.index f δ xs)

noncomputable def recMap (code : CtorCode ι sig) (f : Fin sig.nrecFields)
    (run : ι.Key → ZFSet → ZFSet) (δ : Slots (ι.nparams + sig.nfields)) (value : ZFSet) : ZFSet :=
  (code.recursive f δ).fold Aczel.lam fun xs => run (code.index f δ xs) (Aczel.apps value xs)

abbrev Branch (code : CtorCode ι sig) (δ : Slots (ι.nparams + sig.nfields)) :=
  (f : Fin sig.nrecFields) × Subtype (code.recursive f δ).Fits

noncomputable def child (code : CtorCode ι sig) (fields : Slots sig.nrecFields)
    {δ : Slots (ι.nparams + sig.nfields)} (p : code.Branch δ) : ZFSet :=
  Aczel.apps (fields p.1) p.2.val

def childKey (code : CtorCode ι sig) {δ : Slots (ι.nparams + sig.nfields)}
    (p : code.Branch δ) : ι.Key :=
  code.index p.1 δ p.2.val

open scoped Classical in
noncomputable def pack (code : CtorCode ι sig) (γ : Slots ι.nparams) (values : Slots sig.nfields)
    (children : code.Branch (Fin.append γ values) → ZFSet) : sig.Args :=
  (values, fun f =>
    let D := code.recursive f (Fin.append γ values)
    D.fold Aczel.lam fun xs => if h : D.Fits xs then children ⟨f, xs, h⟩ else ∅)

structure Valid (code : CtorCode ι sig) (block : ι.Key → ZFSet)
    (γ : Slots ι.nparams) (args : sig.Args) : Prop where
  ordinary : (code.ordinary γ).Fits args.1
  recursive : ∀ f, args.2 f ∈ code.domain f block (Fin.append γ args.1)

variable {code : CtorCode ι sig} {γ : Slots ι.nparams} {args : sig.Args}

theorem Valid.child_mem (ha : code.Valid block γ args) (p : code.Branch (Fin.append γ args.1)) :
    code.child args.2 p ∈ block (code.childKey p) :=
  Domains.apps_mem (ha.recursive p.1) p.2.property

theorem Valid.pack_child (ha : code.Valid block γ args) :
    code.pack γ args.1 (fun p => code.child args.2 p) = args := by
  refine Prod.ext rfl (funext fun f => ?_)
  refine Eq.trans ?_ (Domains.lam_apps (ha.recursive f))
  apply Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
  intro xs hxs
  simp [hxs, child]

variable {values : Slots sig.nfields} {children : code.Branch (Fin.append γ values) → ZFSet}

theorem valid_pack (hv : (code.ordinary γ).Fits values)
    (hc : ∀ p, children p ∈ block (code.childKey p)) :
    code.Valid block γ (code.pack γ values children) := by
  unfold pack
  refine ⟨hv, fun f => ?_⟩
  apply Domains.lam_mem_pi
  intro xs hxs
  simpa [hxs, childKey] using hc ⟨f, xs, hxs⟩

theorem child_pack (code : CtorCode ι sig) (children : code.Branch (Fin.append γ values) → ZFSet)
    (p : code.Branch (Fin.append γ values)) :
    code.child (code.pack γ values children).2 p = children p := by
  simp [child, pack, p.2.property.apps_lam, p.2.property]

noncomputable def applyMinor (run : ι.Key → ZFSet → ZFSet) (code : CtorCode ι sig)
    (γ : Slots ι.nparams) (minor : ZFSet) (args : sig.Args) : ZFSet :=
  [zf|minor $(args.1)... $(args.2)...
    $(fun f => code.recMap f run (Fin.append γ args.1) (args.2 f))...]

theorem applyMinor_congr (minor : ZFSet)
    (h : ∀ p : code.Branch (Fin.append γ args.1),
      run₁ (code.childKey p) (code.child args.2 p) = run₂ (code.childKey p) (code.child args.2 p)) :
    code.applyMinor run₁ γ minor args = code.applyMinor run₂ γ minor args := by
  unfold applyMinor
  congr 1
  funext f
  exact Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    fun xs hxs => h ⟨f, xs, hxs⟩

noncomputable def targetIndex (code : CtorCode ι sig) (γ : Slots ι.nparams) (args : sig.Args) : ι.Key :=
  code.target (Fin.append γ args.1)

end CtorCode

end Metalean
