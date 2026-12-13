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
  {run run₁ run₂ : ZFSet → ZFSet}

noncomputable def recFieldSet
    (Δ : SemTele n b) (index : Slots b → ι.Key) (block : ι.Key → ZFSet) : Dom n :=
  Δ.pi fun γ => block (index γ)

noncomputable def typedRecFieldSet (Δ : SemTele n b) (index : Slots b → ι.Key)
    (block : ι.Key → ZFSet) (level : Nat) : Dom n :=
  Δ.pi fun γ => propSet level (block (index γ))

noncomputable def recoverRecField (Δ : SemTele n b) (index : Slots b → ι.Key)
    (block : ι.Key → ZFSet) (level : Nat) (γ : Slots n) (value : ZFSet) : ZFSet :=
  if level = 0 then
    Δ.lam (fun final => propGet 0 (block (index final)) (SemTele.app Δ final value)) γ
  else value

theorem recoverRecField_apps {k : Nat} {Δ : SemTele n (n + k)} {index : Slots (n + k) → ι.Key}
    {value : ZFSet} {level : Nat} {γ : Slots n} {final : Slots (n + k)}
    (hfinal : Reachable (· = γ) Δ final) :
    Aczel.apps (recoverRecField Δ index block level γ value)
        (fun f => final (Fin.natAdd n f)) =
      propGet level (block (index final))
        (Aczel.apps value (fun f => final (Fin.natAdd n f))) := by
  cases level with
  | zero =>
    rw [← SemTele.app_eq_apps Δ, recoverRecField, ite_eq_left rfl,
      Reachable.app_lam hfinal, SemTele.app_eq_apps]
  | succ l => simp [recoverRecField, propGet_of_ne_zero]

theorem eraseRecField_mem (Δ : SemTele n b) (index : Slots b → ι.Key)
    {level : Nat} {γ : Slots n} {value : ZFSet}
    (hfield : value ∈ recFieldSet Δ index block γ) :
    propVal level value ∈ typedRecFieldSet Δ index block level γ := by
  cases level with
  | succ => exact hfield
  | zero =>
    rw [propVal_zero, proof, ← Δ.lam_empty γ]
    exact Reachable.lam_mem_pi (reach := (· = γ))
      (fun _ h => proof_mem_squash (Reachable.app_mem h hfield)) γ rfl

theorem recoverRecField_mem (Δ : SemTele n b) (index : Slots b → ι.Key)
    {level : Nat} {γ : Slots n} {value : ZFSet}
    (hfield : value ∈ typedRecFieldSet Δ index block level γ) :
    recoverRecField Δ index block level γ value ∈ recFieldSet Δ index block γ := by
  cases level with
  | succ l =>
    rw [recoverRecField, ite_eq_right (Nat.succ_ne_zero l)]
    exact hfield
  | zero =>
    exact Reachable.lam_mem_pi (reach := (· = γ))
      (fun _ h => propGet_mem (Reachable.app_mem h hfield)) γ rfl

theorem propVal_recoverRecField {level : Nat}
    (Δ : SemTele n b) (index : Slots b → ι.Key) (block : ι.Key → ZFSet) (γ : Slots n) (value : ZFSet)
    (hfield : value ∈ typedRecFieldSet Δ index block level γ) :
    propVal level (recoverRecField Δ index block level γ value) = value := by
  cases level with
  | succ l => simp [recoverRecField]
  | zero =>
    have ht : typedRecFieldSet Δ index block 0 γ ∈ truth :=
      Δ.pi_mem_truth (fun _ => squash_mem_truth _) γ
    exact propVal_eq_self_of_mem (level := 0) ht hfield

noncomputable def recMap (Δ : SemTele n b) (run : ZFSet → ZFSet)
    (γ : Slots n) (value : ZFSet) : ZFSet :=
  Δ.lam (fun final => run (SemTele.app Δ final value)) γ

structure CtorRecCode (ι : IndSig) (n : Nat) : Type (u + 1) where
  arity : Nat
  tele : SemTele n (n + arity)
  index : Slots (n + arity) → ι.Key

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

noncomputable def applyMinor (level : Nat) (run : ZFSet → ZFSet) (code : CtorCode ι)
    (γ : Slots ι.nparams) (minor : ZFSet) (args : code.Args) : ZFSet :=
  [zf|minor $(args.1)... $(fun f => propVal level (args.2 f))...
    $(fun f => recMap (code.recursive f).tele run (Fin.append γ args.1) (args.2 f))...]

theorem applyMinor_congr {level : Nat} (minor : ZFSet)
    (h : ∀ p : code.Branch (Fin.append γ args.1),
      run₁ (code.child args.2 p) = run₂ (code.child args.2 p)) :
    code.applyMinor level run₁ γ minor args = code.applyMinor level run₂ γ minor args := by
  unfold applyMinor
  congr 1
  funext f
  exact SemTele.fold_congr _ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) _
    fun ξ hξ => h ⟨f, ξ, hξ⟩

noncomputable def targetIndex (code : CtorCode ι) (γ : Slots ι.nparams) (args : code.Args) : ι.Key :=
  code.target (Fin.append γ args.1)

noncomputable def pack (block : ι.Key → ZFSet) (level : Nat) (code : CtorCode ι)
    (γ : Slots ι.nparams) (values : Slots code.nfields) (fields : Slots code.nrecFields) : code.Args :=
  (values, fun f => recoverRecField (code.recursive f).tele
    (code.recursive f).index block level (Fin.append γ values) (fields f))

theorem pack_mem {reach : Slots ι.nparams → Prop} {γ : Slots ι.nparams} {values : Slots code.nfields}
    {fields : Slots code.nrecFields} {level : Nat}
    (hfinal : Reachable reach code.ordinary (Fin.append γ values))
    (hfields : ∀ f, fields f ∈ typedRecFieldSet
      (code.recursive f).tele (code.recursive f).index block level (Fin.append γ values)) :
    code.Valid block γ (code.pack block level γ values fields) :=
  ⟨Reachable.fixed_append hfinal, fun f => recoverRecField_mem _ _ (hfields f)⟩

theorem applyMinor_pack (code : CtorCode ι) (block : ι.Key → ZFSet) (run : ZFSet → ZFSet) (level : Nat)
    (γ : Slots ι.nparams) (values : Slots code.nfields) (fields : Slots code.nrecFields)
    (hfields : ∀ f, fields f ∈ typedRecFieldSet
      (code.recursive f).tele (code.recursive f).index block level (Fin.append γ values))
    (minor : ZFSet) :
    code.applyMinor level run γ minor (code.pack block level γ values fields) =
      [zf|minor values... fields...
        $(fun f => recMap (code.recursive f).tele run (Fin.append γ values)
          (recoverRecField (code.recursive f).tele (code.recursive f).index block level
            (Fin.append γ values) (fields f)))...] := by
  unfold applyMinor pack
  congr 2
  funext f
  exact propVal_recoverRecField _ _ _ _ _ (hfields f)

end CtorCode

end Metalean
