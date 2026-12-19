/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Meta.ZF
public import Metalean.SetSemantics.Realization
public import Metalean.SetSemantics.Telescope
public import Metalean.SetTheory.ZFC.Aczel
public import Metalean.SetTheory.ZFC.Erasure
public import Metalean.SetTheory.ZFC.Quotient
public import Metalean.SetTheory.ZFC.Universe.Sort
public import Metalean.Syntax.Quot

public section

universe v

namespace Metalean

open ZFSet

@[expose] noncomputable def quotientCompat (equality : ZFSet → ZFSet → ZFSet → ZFSet)
    (α r β fn : ZFSet) : ZFSet :=
  [zf|(a₁ a₂ : α) → r a₁ a₂ → $(equality β [zf|fn a₁] [zf|fn a₂])]

@[expose] def EqualitySeparates (equality : ZFSet → ZFSet → ZFSet → ZFSet) : Prop :=
  ∀ β x y w, w ∈ equality β x y → x = y

theorem quotientCompat_respects {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h : ZFSet}
    (hseparates : EqualitySeparates equality)
    (hh : h ∈ quotientCompat equality α r β fn) :
    ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂] := by
  intro a₁ hx a₂ hy hr
  have hrel : proof ∈ [zf|r a₁ a₂] := hr ▸ proof_mem_verum
  have heq := Aczel.app_mem (Aczel.app_mem (Aczel.app_mem hh hx) hy) hrel
  exact hseparates β _ _ _ heq

theorem quotientMk_eq_of_rel {α r a₁ a₂ : ZFSet}
    (hx : a₁ ∈ α) (hy : a₂ ∈ α)
    (hr : [zf|r a₁ a₂] = verum) :
    quotientMk α r a₁ = quotientMk α r a₂ :=
  equivClosure_eq_of_rel hx hy hr

theorem quotientMk_mem {α r a : ZFSet} (hx : a ∈ α) :
    quotientMk α r a ∈ quotientCarrier α r :=
  mem_quotient.mpr ⟨a, hx, rfl⟩

theorem quotientCarrier_mem_sort {n : Nat} {α r : ZFSet} (ha : α ∈ S_ n) :
    quotientCarrier α r ∈ S_ (max 1 n) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show max 1 n ≠ 0 by omega)
  rw [hk]
  have hα := mem_type_of_mem_sort (k := k) (by omega) ha
  refine mem_type_of_subset (powerset_mem_type hα) fun c hc => ?_
  obtain ⟨x, _, rfl⟩ := mem_quotient.mp hc
  exact mem_powerset.mpr equivClosure_subset

theorem quotientIndResult_mem {α r motive minor c : ZFSet}
    (hmotive : motive ∈ [zf|$(quotientCarrier α r) → $(S_ 0)])
    (hminor : minor ∈ [zf|(a : α) → motive $(quotientMk α r a)])
    (hc : c ∈ quotientCarrier α r) :
    proof ∈ [zf|motive c] := by
  have ⟨a, hx, hc⟩ := mem_quotient.mp hc
  have hm := Aczel.app_mem hmotive (quotientMk_mem (r := r) hx)
  have h := Aczel.app_mem hminor hx
  rw [hc]
  change proof ∈ [zf|motive $(quotientMk α r a)]
  rw [eq_verum_of_mem hm h]
  exact proof_mem_verum

theorem quotientLiftResult_mem {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h c : ZFSet}
    (hseparates : EqualitySeparates equality)
    (hf : fn ∈ [zf|α → β]) (hh : h ∈ quotientCompat equality α r β fn)
    (hc : c ∈ quotientCarrier α r) :
    quotientLift (fun x => [zf|fn x]) c ∈ β := by
  obtain ⟨a, hx, rfl⟩ := mem_quotient.mp hc
  rw [quotientLift_equivClosure hx (quotientCompat_respects hseparates hh)]
  exact Aczel.app_mem hf hx

variable {ζ : Sigs} {ε : SemEnv.{v} ζ 0}

theorem denote_compatType {n : Nat} (γ : Slots n) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[γ]⟦Quot.compatType eqHead l α r β f⟧ =
      quotientCompat (fun b x y => (ε.get eqHead (fun _ => l)).block ![b, x] (fun i => i.elim0) ⟨0, ![y]⟩)
        ε[γ]⟦α⟧ ε[γ]⟦r⟧ ε[γ]⟦β⟧ ε[γ]⟦f⟧ := by
  have he (as : Eq.sig.Inputs.{v}) : as = fun i => i.elim0 := funext nofun
  simp! [quotientCompat, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one, he]

namespace SemDefeq

variable {n : Nat} {γ : Slots n} {η : Head ζ .quot}
  {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
  {l l₁ l₂ : Level 0}

theorem quot :
    ε[γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[γ] ⊨ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort (.max .one l) := by
  intro hα hr
  refine ⟨by simp! [hα.eq, hr.eq], ?_⟩
  simpa! using quotientCarrier_mem_sort (r := ε[γ]⟦r₁⟧) hα.mem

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
  (hsep : EqualitySeparates fun b x y =>
    (ε.get eqHead (fun _ => l₂)).block ![b, x] (fun i => i.elim0) ⟨0, ![y]⟩)

include hsep in
theorem quotLift :
    ε[γ] ⊨ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    ε[γ] ⊨ h₁ ≡ h₂ : Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁ →
    ε[γ] ⊨ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    ε[γ] ⊨ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
      .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁ := by
  intro hf ⟨_, hp⟩ ha
  rw [denote_compatType] at hp
  exact ⟨by simp! [hf.eq, ha.eq],
    quotientLiftResult_mem hsep (by simpa! using hf.mem) hp ha.mem⟩

include hsep in
theorem quotIota {α r β f h a : Expr ζ 0 n} :
    ε[γ] ⊨ h ≡ h : Quot.compatType eqHead l₂ α r β f →
    ε[γ] ⊨ a ≡ a : α →
    ε[γ]⟦.quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a)⟧ = ε[γ]⟦.app f a⟧ := by
  intro ⟨_, hp⟩ ha
  rw [denote_compatType] at hp
  exact quotientLift_equivClosure ha.mem (quotientCompat_respects hsep hp)

end SemDefeq

end Metalean
