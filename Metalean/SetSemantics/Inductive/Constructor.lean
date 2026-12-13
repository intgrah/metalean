/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Coding
import Metalean.Data.Fin

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {n b : Nat} {block : ZFSet → ZFSet}
  {run run₁ run₂ : ZFSet → ZFSet}

noncomputable def recFieldSet
    (Δ : SemTele n b) (index : Dom b) (block : ZFSet → ZFSet) : Dom n :=
  Δ.pi fun γ => block (index γ)

noncomputable def typedRecFieldSet (Δ : SemTele n b) (index : Dom b)
    (block : ZFSet → ZFSet) (level : Nat) : Dom n :=
  Δ.pi fun γ => propSet level (block (index γ))

noncomputable def recoverRecField (Δ : SemTele n b) (index : Dom b)
    (block : ZFSet → ZFSet) (level : Nat) (γ : Slots n) (value : ZFSet) : ZFSet :=
  if level = 0 then
    Δ.lam (fun final => propGet 0 (block (index final)) (SemTele.app Δ final value)) γ
  else value

theorem recoverRecField_apps {k : Nat} {Δ : SemTele n (n + k)} {index : Dom (n + k)}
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

theorem eraseRecField_mem (Δ : SemTele n b) (index : Dom b)
    {level : Nat} {γ : Slots n} {value : ZFSet}
    (hfield : value ∈ recFieldSet Δ index block γ) :
    propVal level value ∈ typedRecFieldSet Δ index block level γ := by
  cases level with
  | succ => exact hfield
  | zero =>
    rw [propVal_zero, proof, ← Δ.lam_empty γ]
    exact Reachable.lam_mem_pi (reach := (· = γ))
      (fun _ h => proof_mem_squash (Reachable.app_mem h hfield)) γ rfl

theorem recoverRecField_mem (Δ : SemTele n b) (index : Dom b)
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
    (Δ : SemTele n b) (index : Dom b) (block : ZFSet → ZFSet) (γ : Slots n) (value : ZFSet)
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

structure CtorRecCode (n : Nat) : Type (u + 1) where
  arity : Nat
  tele : SemTele n (n + arity)
  index : Dom (n + arity)

structure CtorCode (n : Nat) : Type (u + 1) where
  nfields : Nat
  nrecFields : Nat
  ordinary : SemTele n (n + nfields)
  recursive : Fin nrecFields → CtorRecCode (n + nfields)
  target : Dom (n + nfields)

namespace CtorCode

abbrev Args (code : CtorCode.{u} n) := Slots.{u} code.nfields × Slots.{u} code.nrecFields

structure Shape (code : CtorCode n) (γ : Slots n) (args : code.Args) : Prop where
  ordinary : Reachable (· = γ) code.ordinary (Fin.append γ args.1)
  canonical : ∀ f, (code.recursive f).tele.lam
    (fun δ => SemTele.app (code.recursive f).tele δ (args.2 f)) (Fin.append γ args.1) = args.2 f

structure Valid (code : CtorCode n) (block : ZFSet → ZFSet) (γ : Slots n) (args : code.Args) :
    Prop where
  ordinary : Reachable (· = γ) code.ordinary (Fin.append γ args.1)
  recursive : ∀ f, args.2 f ∈ recFieldSet (code.recursive f).tele
    (code.recursive f).index block (Fin.append γ args.1)

variable {code : CtorCode n} {γ : Slots n} {args : code.Args}

theorem Valid.shape (ha : code.Valid block γ args) : code.Shape γ args :=
  ⟨ha.ordinary, fun f => SemTele.lam_app _ _ _ (ha.recursive f)⟩

theorem Shape.valid (ha : code.Shape γ args)
    (h : ∀ f δ, Reachable (· = Fin.append γ args.1) (code.recursive f).tele δ →
      SemTele.app (code.recursive f).tele δ (args.2 f) ∈ block ((code.recursive f).index δ)) :
    code.Valid block γ args := by
  refine ⟨ha.ordinary, fun f => ?_⟩
  rw [← ha.canonical f]
  exact Reachable.lam_mem_pi (h f) _ rfl

noncomputable def applyMinor (level : Nat) (run : ZFSet → ZFSet) (code : CtorCode n)
    (γ : Slots n) (minor : ZFSet) (args : code.Args) : ZFSet :=
  [zf|minor $(args.1)... $(fun f => propVal level (args.2 f))...
    $(fun f => recMap (code.recursive f).tele run (Fin.append γ args.1) (args.2 f))...]

theorem applyMinor_congr {level : Nat} (minor : ZFSet)
    (h : ∀ f δ, Reachable (· = Fin.append γ args.1) (code.recursive f).tele δ →
      run₁ (SemTele.app (code.recursive f).tele δ (args.2 f)) =
      run₂ (SemTele.app (code.recursive f).tele δ (args.2 f))) :
    code.applyMinor level run₁ γ minor args = code.applyMinor level run₂ γ minor args := by
  unfold applyMinor
  congr 1
  funext f
  exact SemTele.fold_congr _ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) _ (h f)

noncomputable def targetIndex (code : CtorCode n) (γ : Slots n) (args : code.Args) : ZFSet :=
  code.target (Fin.append γ args.1)

noncomputable def pack (block : ZFSet → ZFSet) (level : Nat) (code : CtorCode n)
    (γ : Slots n) (values : Slots code.nfields) (fields : Slots code.nrecFields) : code.Args :=
  (values, fun f => recoverRecField (code.recursive f).tele
    (code.recursive f).index block level (Fin.append γ values) (fields f))

theorem pack_mem {reach : Slots n → Prop} {γ : Slots n} {values : Slots code.nfields}
    {fields : Slots code.nrecFields} {level : Nat}
    (hfinal : Reachable reach code.ordinary (Fin.append γ values))
    (hfields : ∀ f, fields f ∈ typedRecFieldSet
      (code.recursive f).tele (code.recursive f).index block level (Fin.append γ values)) :
    code.Valid block γ (code.pack block level γ values fields) :=
  ⟨Reachable.fixed_append hfinal, fun f => recoverRecField_mem _ _ (hfields f)⟩

theorem applyMinor_pack (code : CtorCode n) (block run : ZFSet → ZFSet) (level : Nat)
    (γ : Slots n) (values : Slots code.nfields) (fields : Slots code.nrecFields)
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
