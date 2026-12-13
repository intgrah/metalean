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

attribute [local instance 2000] Classical.allZFSetDefinable

variable {n b : Nat} {block block₁ block₂ : ZFSet}
  {run run₁ run₂ : ZFSet → ZFSet}

noncomputable def recFieldSet
    (Δ : SemTele n b) (index : Dom b) (block : ZFSet) : Dom n :=
  Δ.pi fun γ => fibreOp block (index γ)

noncomputable def typedRecFieldSet (Δ : SemTele n b) (index : Dom b)
    (block : ZFSet) (level : Nat) : Dom n :=
  Δ.pi fun γ => propSet level (fibreOp block (index γ))

noncomputable def recoverRecField (Δ : SemTele n b) (index : Dom b)
    (block : ZFSet) (level : Nat) (γ : Slots n) (value : ZFSet) : ZFSet :=
  if level = 0 then
    Δ.lam (fun final => propGet 0 (fibreOp block (index final)) (SemTele.app Δ final value)) γ
  else value

theorem recoverRecField_apps {k : Nat} {Δ : SemTele n (n + k)} {index : Dom (n + k)}
    {block value : ZFSet} {level : Nat} {γ : Slots n} {final : Slots (n + k)}
    (hfinal : Reachable (· = γ) Δ final) :
    Aczel.apps (recoverRecField Δ index block level γ value)
        (fun f => final (Fin.natAdd n f)) =
      propGet level (fibreOp block (index final))
        (Aczel.apps value (fun f => final (Fin.natAdd n f))) := by
  cases level with
  | zero =>
    rw [← SemTele.app_eq_apps Δ, recoverRecField, ite_eq_left rfl,
      Reachable.app_lam hfinal, SemTele.app_eq_apps]
  | succ l => simp [recoverRecField, propGet_of_ne_zero]

theorem eraseRecField_mem (Δ : SemTele n b) (index : Dom b)
    {block : ZFSet} {level : Nat} {γ : Slots n} {value : ZFSet}
    (hfield : value ∈ recFieldSet Δ index block γ) :
    propVal level value ∈ typedRecFieldSet Δ index block level γ := by
  cases level with
  | succ => exact hfield
  | zero =>
    rw [propVal_zero, proof, ← Δ.lam_empty γ]
    exact Reachable.lam_mem_pi (reach := (· = γ))
      (fun _ h => proof_mem_squash (Reachable.app_mem h hfield)) γ rfl

theorem recoverRecField_mem (Δ : SemTele n b) (index : Dom b)
    {block : ZFSet} {level : Nat} {γ : Slots n} {value : ZFSet}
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
    (Δ : SemTele n b) (index : Dom b) (block : ZFSet) (γ : Slots n) (value : ZFSet)
    (hfield : value ∈ typedRecFieldSet Δ index block level γ) :
    propVal level (recoverRecField Δ index block level γ value) = value := by
  cases level with
  | succ l => simp [recoverRecField]
  | zero =>
    have ht : typedRecFieldSet Δ index block 0 γ ∈ truth :=
      Δ.pi_mem_truth (fun _ => squash_mem_truth _) γ
    exact propVal_eq_self_of_mem (level := 0) ht hfield

theorem recFieldSet_mono (Δ : SemTele n b) (index : Dom b) (h : block₁ ⊆ block₂)
    (γ : Slots n) : recFieldSet Δ index block₁ γ ⊆ recFieldSet Δ index block₂ γ :=
  Δ.pi_mono_cod (fun s => fibre_mono h (index s)) γ

noncomputable def recMap (Δ : SemTele n b) (index : Dom b) (run : ZFSet → ZFSet)
    (γ : Slots n) (value : ZFSet) : ZFSet :=
  Δ.lam (fun final => run (pair (index final) (SemTele.app Δ final value))) γ

theorem recMap_congr (Δ : SemTele n b) (index : Dom b)
    (h : ∀ value ∈ block, run₁ value = run₂ value) (γ : Slots n) (value : ZFSet)
    (hfield : value ∈ recFieldSet Δ index block γ) :
    recMap Δ index run₁ γ value = recMap Δ index run₂ γ value :=
  Δ.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) γ fun _ hf =>
    h _ (mem_fibre.mp (Reachable.app_mem hf hfield))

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

noncomputable def values (code : CtorCode n) (γ : Slots n) (args : ZFSet) :
    Slots (n + code.nfields) :=
  Fin.append γ (tupleValues code.nfields (fst args))

noncomputable def argSet (block : ZFSet) (code : CtorCode n) (γ : Slots n) : ZFSet :=
  ⋃₀ range fun final : {s // Reachable (· = γ) code.ordinary s} =>
    image (pair (tuple fun f : Fin code.nfields => final.val (Fin.natAdd n f))) (tupleSet fun f =>
      recFieldSet (code.recursive f).tele (code.recursive f).index block final.val)

theorem mem_argSet {code : CtorCode n} {γ : Slots n} {args : ZFSet} :
    args ∈ code.argSet block γ ↔
      Reachable (· = γ) code.ordinary (code.values γ args) ∧
      snd args ∈ (tupleSet fun f =>
        recFieldSet (code.recursive f).tele (code.recursive f).index block (code.values γ args)) ∧
      pair (tuple (tupleValues code.nfields (fst args))) (snd args) = args := by
  constructor
  · intro h
    have ⟨_, ht, ha⟩ := mem_sUnion.mp h
    obtain ⟨⟨final, hf⟩, rfl⟩ := mem_range.mp ht
    obtain ⟨tail, htail, rfl⟩ := mem_image.mp ha
    have hbase := Reachable.base hf
    change (fun i => final (Fin.castAdd code.nfields i)) = γ at hbase
    subst γ
    simp only [values, fst_pair, snd_pair, tupleValues_tuple, Fin.append_castAdd_natAdd]
    exact ⟨hf, htail, trivial⟩
  · rintro ⟨hf, ht, he⟩
    refine mem_sUnion.mpr ⟨_, mem_range_self ⟨_, hf⟩, mem_image.mpr ⟨_, ht, ?_⟩⟩
    simpa [values] using he

abbrev Support (code : CtorCode.{u} n) (γ : Slots.{u} n) :=
  (final : {s // Reachable (· = γ) code.ordinary s}) ×
    (f : Fin code.nrecFields) × {s // Reachable (· = final.val) (code.recursive f).tele s}

noncomputable def readSupport (code : CtorCode n) (γ : Slots n) (vargs : ZFSet)
    (point : code.Support γ) : ZFSet :=
  let ⟨_, field, final⟩ := point
  let f := code.recursive field
  pair (f.index final.val) (SemTele.app f.tele final.val
    (tupleValues code.nrecFields (snd vargs) field))

variable {blockW : ZFSet} {γ : Slots n} {vargs : ZFSet}

theorem argSet_mono (h : block₁ ⊆ block₂) (code : CtorCode n) (γ : Slots n) :
    code.argSet block₁ γ ⊆ code.argSet block₂ γ := by
  intro args ha
  have ⟨hf, ht, hp⟩ := mem_argSet.mp ha
  have ⟨hfields, heq⟩ := mem_tupleSet.mp ht
  exact mem_argSet.mpr ⟨hf, mem_tupleSet.mpr
    ⟨fun f => recFieldSet_mono _ _ h _ (hfields f), heq⟩, hp⟩

theorem argSet_inter (hw : ∀ value ∈ block₁, value ∈ block₂ → value ∈ blockW)
    (code : CtorCode n) (γ : Slots n) (vargs : ZFSet)
    (h₁ : vargs ∈ code.argSet block₁ γ) (h₂ : vargs ∈ code.argSet block₂ γ) :
    vargs ∈ code.argSet blockW γ := by
  have ⟨hf, ht, hp⟩ := mem_argSet.mp h₁
  have ⟨hfields, heq⟩ := mem_tupleSet.mp ht
  have hfields₂ := (mem_tupleSet.mp (mem_argSet.mp h₂).2.1).1
  exact mem_argSet.mpr ⟨hf, mem_tupleSet.mpr ⟨fun f => (code.recursive f).tele.pi_inter_cod
    (fun _ _ hv₁ hv₂ => mem_fibre.mpr (hw _ (mem_fibre.mp hv₁) (mem_fibre.mp hv₂)))
    _ _ (hfields f) (hfields₂ f), heq⟩, hp⟩

theorem argSet_mem_of_support
    (code : CtorCode n) (γ : Slots n) (vargs : ZFSet)
    (hargs : vargs ∈ code.argSet block₁ γ)
    (hsupport : ∀ point : code.Support γ,
      code.readSupport γ vargs point ∈ block₁ → code.readSupport γ vargs point ∈ block₂) :
    vargs ∈ code.argSet block₂ γ := by
  obtain ⟨hfinal, htail, hpack⟩ := CtorCode.mem_argSet.mp hargs
  obtain ⟨hfields, htuple⟩ := mem_tupleSet.mp htail
  refine CtorCode.mem_argSet.mpr ⟨hfinal, mem_tupleSet.mpr ⟨fun f => ?_, htuple⟩, hpack⟩
  refine ((code.recursive f).tele.pi_mem_iff _ _ (hfields f)).mpr fun final hreach => ?_
  exact mem_fibre.mpr (hsupport ⟨⟨_, hfinal⟩, f, ⟨final, hreach⟩⟩
    (mem_fibre.mp (Reachable.app_mem hreach (hfields f))))

noncomputable def applyMinor (level : Nat) (run : ZFSet → ZFSet) (code : CtorCode n)
    (γ : Slots n) (minor vargs : ZFSet) : ZFSet :=
  let final := code.values γ vargs
  let fields := tupleValues code.nrecFields (snd vargs)
  [zf|$(SemTele.app code.ordinary final minor)
    $(fun f => propVal level (fields f))...
    $(fun f => recMap (code.recursive f).tele (code.recursive f).index run final (fields f))...]

theorem applyMinor_congr {level : Nat} (h : ∀ value ∈ block, run₁ value = run₂ value)
    (code : CtorCode n) (γ : Slots n) (minor vargs : ZFSet)
    (hargs : vargs ∈ code.argSet block γ) :
    code.applyMinor level run₁ γ minor vargs = code.applyMinor level run₂ γ minor vargs := by
  dsimp only [applyMinor]
  congr 1
  funext f
  exact recMap_congr _ _ h _ _ ((mem_tupleSet.mp (CtorCode.mem_argSet.mp hargs).2.1).1 f)

noncomputable def targetIndex (code : CtorCode n) (γ : Slots n) (vargs : ZFSet) : ZFSet :=
  code.target (code.values γ vargs)

variable {code : CtorCode n}

noncomputable def pack (block : ZFSet) (level : Nat) (code : CtorCode n)
    (γ : Slots n) (values : Slots code.nfields) (fields : Slots code.nrecFields) : ZFSet :=
  pair (tuple values) (tuple fun f => recoverRecField (code.recursive f).tele
    (code.recursive f).index block level (Fin.append γ values) (fields f))

@[simp] theorem values_pack (code : CtorCode n) (block : ZFSet) (level : Nat)
    (γ : Slots n) (values : Slots code.nfields) (fields : Slots code.nrecFields) :
    code.values γ (code.pack block level γ values fields) = Fin.append γ values := by
  simp [CtorCode.values, pack]

theorem pack_mem {reach : Slots n → Prop} {γ : Slots n} {values : Slots code.nfields}
    {fields : Slots code.nrecFields} {level : Nat}
    (hfinal : Reachable reach code.ordinary (Fin.append γ values))
    (hfields : ∀ f, fields f ∈ typedRecFieldSet
      (code.recursive f).tele (code.recursive f).index block level (Fin.append γ values)) :
    code.pack block level γ values fields ∈ code.argSet block γ := by
  apply mem_argSet.mpr
  rw [values_pack]
  simp only [pack, fst_pair, snd_pair, tupleValues_tuple]
  exact ⟨Reachable.fixed_append hfinal,
    tuple_mem_tupleSet fun f => recoverRecField_mem _ _ (hfields f), trivial⟩

theorem applyMinor_pack (code : CtorCode n) (block : ZFSet) (run : ZFSet → ZFSet) (level : Nat)
    (γ : Slots n) (values : Slots code.nfields) (fields : Slots code.nrecFields)
    (hfields : ∀ f, fields f ∈ typedRecFieldSet
      (code.recursive f).tele (code.recursive f).index block level (Fin.append γ values))
    (minor : ZFSet) :
    code.applyMinor level run γ minor (code.pack block level γ values fields) =
      [zf|minor values... fields...
        $(fun f => recMap (code.recursive f).tele (code.recursive f).index run (Fin.append γ values)
          (recoverRecField (code.recursive f).tele (code.recursive f).index block level
            (Fin.append γ values) (fields f)))...] := by
  simp only [applyMinor, values_pack]
  simp only [pack, snd_pair, tupleValues_tuple, SemTele.app_eq_apps, Fin.append_right]
  congr 2
  funext f
  exact propVal_recoverRecField _ _ _ _ _ (hfields f)

theorem pack_erase (code : CtorCode n) {γ : Slots n} {vargs : ZFSet}
    (hargs : vargs ∈ code.argSet block γ) (level tag : Nat) :
    propVal level (entryValue tag (code.pack block level γ
      (fun f => code.values γ vargs (Fin.natAdd n f))
      (fun f => propVal level (tupleValues code.nrecFields (snd vargs) f)))) =
      propVal level (entryValue tag vargs) := by
  obtain ⟨_, htail, hpack⟩ := CtorCode.mem_argSet.mp hargs
  have htuple := (mem_tupleSet.mp htail).2
  cases level with
  | zero => simp
  | succ level =>
    simp [values, pack, recoverRecField, htuple, hpack]

theorem applyMinor_zero_congr (code : CtorCode n)
    {γ : Slots n} {left right : ZFSet} {run : ZFSet → ZFSet}
    (hrun : ∀ key value₁ value₂,
      pair key value₁ ∈ block₁ → pair key value₂ ∈ block₂ →
      run (pair key value₁) = run (pair key value₂))
    (hleft : left ∈ code.argSet block₁ γ) (hright : right ∈ code.argSet block₂ γ)
    (hordinary : code.values γ left = code.values γ right)
    (minor : ZFSet) :
    code.applyMinor 0 run γ minor left = code.applyMinor 0 run γ minor right := by
  have hl := (mem_tupleSet.mp (CtorCode.mem_argSet.mp hleft).2.1).1
  have hr := (mem_tupleSet.mp (CtorCode.mem_argSet.mp hright).2.1).1
  rw [hordinary] at hl
  simp only [applyMinor, hordinary, propVal_zero]
  congr 1
  funext f
  apply SemTele.fold_congr _ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
  exact fun final hfinal => hrun _ _ _
    (mem_fibre.mp (Reachable.app_mem hfinal (hl f)))
    (mem_fibre.mp (Reachable.app_mem hfinal (hr f)))

end CtorCode

end Metalean
