/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetTheory.ZFC.Quotient
public import Metalean.SetTheory.ZFC.Aczel
public import Metalean.Meta.ZF
public import Metalean.SetTheory.ZFC.Universe.Sort
public import Metalean.SetSemantics.Realization
public import Metalean.Syntax.Quot
public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Erasure

public section

universe v

namespace Metalean

open ZFSet

@[expose] noncomputable def quotientCompat (equality : ZFSet → ZFSet → ZFSet → ZFSet)
    (α r β fn : ZFSet) : ZFSet :=
  [zf|(a₁ a₂ : α) → r a₁ a₂ → $(equality β [zf|fn a₁] [zf|fn a₂])]

@[expose] def EqualitySeparates (n : Nat) (equality : ZFSet → ZFSet → ZFSet → ZFSet) : Prop :=
  ∀ β ∈ S_ n, ∀ b₁ ∈ β, ∀ b₂ ∈ β, ∀ w, w ∈ equality β b₁ b₂ → b₁ = b₂

theorem quotientCompat_respects {n : Nat} {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h : ZFSet}
    (hseparates : EqualitySeparates n equality) (hb : β ∈ S_ n)
    (hf : fn ∈ [zf|α → β])
    (hh : h ∈ quotientCompat equality α r β fn) :
    ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂] := by
  intro a₁ hx a₂ hy hr
  have hrel : proof ∈ [zf|r a₁ a₂] := hr ▸ proof_mem_verum
  have hhx := Aczel.app_mem hh hx
  have hhxy := Aczel.app_mem hhx hy
  have heq := Aczel.app_mem hhxy hrel
  exact hseparates β hb _ (Aczel.app_mem hf hx) _ (Aczel.app_mem hf hy) _ heq

theorem quotientMk_eq_of_rel {n : Nat} {α r a₁ a₂ : ZFSet}
    (hx : a₁ ∈ α) (hy : a₂ ∈ α)
    (hr : [zf|r a₁ a₂] = verum) :
    quotientMk n α r a₁ = quotientMk n α r a₂ :=
  congrArg (propVal n) (equivClosure_eq_of_rel hx hy hr)

theorem quotientMk_mem {n : Nat} {α r a : ZFSet} (hx : a ∈ α) :
    quotientMk n α r a ∈ quotientCarrier n α r :=
  propVal_mem_propSet (mem_quotient.mpr ⟨a, hx, rfl⟩)

theorem quotientCarrier_mem_sort {n : Nat} {α r : ZFSet} (ha : α ∈ S_ n) :
    quotientCarrier n α r ∈ S_ n := by
  cases n with
  | zero => exact squash_mem_truth _
  | succ k =>
    refine mem_type_of_subset (powerset_mem_type (n := k) ha) fun c hc => ?_
    obtain ⟨x, _, rfl⟩ := mem_quotient.mp hc
    exact mem_powerset.mpr equivClosure_subset

theorem quotientMk_zero {α r a : ZFSet} (ha : α ∈ S_ 0) (hx : a ∈ α) :
    quotientMk 0 α r a = a := by
  simp [quotientMk, ← mem_verum.mp (eq_verum_of_mem ha hx ▸ hx)]

theorem quotientCarrier_representation {n : Nat} {α r c : ZFSet}
    (hc : c ∈ quotientCarrier n α r) :
    ∃ a ∈ α, c = quotientMk n α r a := by
  cases n with
  | zero =>
    have ⟨v, hv, he⟩ := mem_squash.mp hc
    have ⟨a, hx, _⟩ := mem_quotient.mp hv
    exact ⟨a, hx, he⟩
  | succ _ => exact mem_quotient.mp hc

theorem quotientLift_mk {n : Nat} {α r fn a : ZFSet} (ha : α ∈ S_ n)
    (hcompat : ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂])
    (hx : a ∈ α) :
    quotientLift n fn (quotientMk n α r a) = [zf|fn a] := by
  cases n with
  | zero => simp [quotientLift, quotientMk_zero ha hx]
  | succ k =>
    exact quotientLift_equivClosure hx hcompat

theorem quotientIndResult_mem {n : Nat} {α r motive minor c : ZFSet}
    (hmotive : motive ∈ [zf|$(quotientCarrier n α r) → $(S_ 0)])
    (hminor : minor ∈ [zf|(a : α) → motive $(quotientMk n α r a)])
    (hc : c ∈ quotientCarrier n α r) :
    proof ∈ [zf|motive c] := by
  have ⟨a, hx, hc⟩ := quotientCarrier_representation hc
  have hm := Aczel.app_mem hmotive (quotientMk_mem (n := n) (r := r) hx)
  have h := Aczel.app_mem hminor hx
  rw [hc, eq_verum_of_mem hm h]
  exact proof_mem_verum

theorem quotientLiftResult_mk {n m : Nat} {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h a : ZFSet}
    (hseparates : EqualitySeparates m equality)
    (ha : α ∈ S_ n) (hb : β ∈ S_ m)
    (hf : fn ∈ [zf|α → β]) (hh : h ∈ quotientCompat equality α r β fn)
    (hx : a ∈ α) :
    propVal m (quotientLift n fn (quotientMk n α r a)) = [zf|fn a] := by
  rw [quotientLift_mk ha (quotientCompat_respects hseparates hb hf hh) hx]
  exact propVal_eq_self_of_mem hb (Aczel.app_mem hf hx)

theorem quotientLiftResult_mem {n m : Nat} {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h c : ZFSet}
    (hseparates : EqualitySeparates m equality)
    (ha : α ∈ S_ n) (hb : β ∈ S_ m)
    (hf : fn ∈ [zf|α → β]) (hh : h ∈ quotientCompat equality α r β fn)
    (hc : c ∈ quotientCarrier n α r) :
    propVal m (quotientLift n fn c) ∈ β := by
  obtain ⟨a, hx, rfl⟩ := quotientCarrier_representation hc
  rw [quotientLiftResult_mk hseparates ha hb hf hh hx]
  exact Aczel.app_mem hf hx

variable {ζ : Sigs} {ε : SemEnv.{v} ζ 0}

theorem denote_compatType {n : Nat} (γ : Slots n) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[γ]⟦Quot.compatType eqHead l α r β f⟧ =
      quotientCompat (fun b x y => (ε.get eqHead (fun _ => l)).block ![b, x] ⟨0, ![y]⟩)
        ε[γ]⟦α⟧ ε[γ]⟦r⟧ ε[γ]⟦β⟧ ε[γ]⟦f⟧ := by
  simp! [quotientCompat, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]

namespace SemDefeq

variable {n : Nat} {γ : Slots n} {η : Head ζ .quot}
  {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
  {l l₁ l₂ : Level 0}

theorem quot :
    ε[γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[γ] ⊨ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort l := by
  intro hα hr
  exact ⟨by simp! [hα.eq, hr.eq], quotientCarrier_mem_sort hα.mem⟩

theorem quotMk :
    ε[γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : α₁ →
    ε[γ] ⊨ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁ := by
  intro hα hr ha
  exact ⟨by simp! [hα.eq, hr.eq, ha.eq], quotientMk_mem ha.mem⟩

theorem quotInd :
    ε[γ] ⊨ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ →
    ε[γ] ⊨ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : .quot η l α₁ r₁ →
    ε[γ] ⊨ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁ := by
  intro ⟨_, hm⟩ ⟨_, hn⟩ ⟨_, hx⟩
  simp! [Quot.motiveType, Quot.minorType, Quot.minorQuotMk] at hm hn hx
  exact ⟨rfl, quotientIndResult_mem hm hn hx⟩

variable {eqHead : Head ζ (.inductive Eq.sig)}
  (hsep : EqualitySeparates (l₂.eval ![]) fun b x y =>
    (ε.get eqHead (fun _ => l₂)).block ![b, x] ⟨0, ![y]⟩)

include hsep in
theorem quotLift :
    ε[γ] ⊨ α₁ ≡ α₂ : .sort l₁ →
    ε[γ] ⊨ β₁ ≡ β₂ : .sort l₂ →
    ε[γ] ⊨ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    ε[γ] ⊨ h₁ ≡ h₂ : Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    ε[γ] ⊨ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
      .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁ := by
  intro hα hβ hf ⟨_, hp⟩ ha
  rw [denote_compatType] at hp
  exact ⟨by simp! [hf.eq, ha.eq],
    quotientLiftResult_mem hsep hα.mem hβ.mem (by simpa! using hf.mem) hp ha.mem⟩

include hsep in
theorem quotIota {α r β f h a : Expr ζ 0 n} :
    ε[γ] ⊨ α ≡ α : .sort l₁ →
    ε[γ] ⊨ β ≡ β : .sort l₂ →
    ε[γ] ⊨ f ≡ f : .forallE α β.wk →
    ε[γ] ⊨ h ≡ h : Quot.compatType eqHead l₂ α r β f →
    ε[γ] ⊨ a ≡ a : α →
    ε[γ]⟦.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)⟧ = ε[γ]⟦.app f a⟧ := by
  intro hα hβ hf ⟨_, hp⟩ ha
  rw [denote_compatType] at hp
  exact quotientLiftResult_mk hsep hα.mem hβ.mem (by simpa! using hf.mem) hp ha.mem

end SemDefeq

end Metalean
