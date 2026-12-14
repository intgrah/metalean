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
public import Metalean.SetSemantics.Denotation
public import Metalean.Syntax.Quot
public import Metalean.SetSemantics.Telescope
import Metalean.SetTheory.ZFC.Erasure

public section

universe v

namespace Metalean

open ZFSet

@[expose] noncomputable def quotientArrow (α β : ZFSet) : ZFSet := [zf|α → β]

@[expose] noncomputable def quotientProp : ZFSet := S_ 0

@[expose] noncomputable def quotientRel (α : ZFSet) : ZFSet := [zf|α → α → quotientProp]

@[expose] noncomputable def quotientCompat (equality : ZFSet → ZFSet → ZFSet → ZFSet)
    (α r β fn : ZFSet) : ZFSet :=
  [zf|(a₁ a₂ : α) → r a₁ a₂ → $(equality β [zf|fn a₁] [zf|fn a₂])]

@[expose] def EqualitySeparates (n : Nat) (equality : ZFSet → ZFSet → ZFSet → ZFSet) : Prop :=
  ∀ β ∈ S_ n, ∀ b₁ ∈ β, ∀ b₂ ∈ β, ∀ w, w ∈ equality β b₁ b₂ → b₁ = b₂

theorem quotientCompat_respects {n : Nat} {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h : ZFSet}
    (hseparates : EqualitySeparates n equality) (hb : β ∈ S_ n)
    (hf : fn ∈ quotientArrow α β)
    (hh : h ∈ quotientCompat equality α r β fn) :
    ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂] := by
  intro a₁ hx a₂ hy hr
  have hrel : proof ∈ [zf|r a₁ a₂] := hr ▸ proof_mem_verum
  have hhx := Aczel.app_mem hh hx
  have hhxy := Aczel.app_mem hhx hy
  have heq := Aczel.app_mem hhxy hrel
  exact hseparates β hb _ (Aczel.app_mem hf hx) _ (Aczel.app_mem hf hy) _ heq

noncomputable abbrev quotientClass (α r a : ZFSet) : ZFSet :=
  equivClosure α (fun x y => [zf|r x y] = verum) a

noncomputable abbrev quotientClasses (α r : ZFSet) : ZFSet := quotient α (fun x y => [zf|r x y] = verum)

noncomputable def quotientCarrier (n : Nat) (α r : ZFSet) : ZFSet :=
  propSet n (quotientClasses α r)

noncomputable def quotientMk (n : Nat) (α r a : ZFSet) : ZFSet :=
  propVal n (quotientClass α r a)

private theorem mem_type_pred {n : Nat} {α : ZFSet} (ha : α ∈ S_ n) : α ∈ U_ (n - 1) := by
  cases n with
  | zero => exact mem_type_of_mem_sort (by decide) ha
  | succ _ => exact ha

theorem quotientClass_eq_of_rel {α r a₁ a₂ : ZFSet}
    (hx : a₁ ∈ α) (hy : a₂ ∈ α)
    (hr : [zf|r a₁ a₂] = verum) :
    quotientClass α r a₁ = quotientClass α r a₂ :=
  equivClosure_eq_of_rel hx hy hr

theorem quotientMk_eq_of_rel {n : Nat} {α r a₁ a₂ : ZFSet}
    (hx : a₁ ∈ α) (hy : a₂ ∈ α)
    (hr : [zf|r a₁ a₂] = verum) :
    quotientMk n α r a₁ = quotientMk n α r a₂ := by
  simp [quotientMk, quotientClass_eq_of_rel hx hy hr]

theorem quotientMk_mem {n : Nat} {α r a : ZFSet} (hx : a ∈ α) :
    quotientMk n α r a ∈ quotientCarrier n α r :=
  propVal_mem_propSet (mem_quotient.mpr ⟨a, hx, rfl⟩)

theorem quotientCarrier_mem_sort {n : Nat} {α r : ZFSet} (ha : α ∈ S_ n) :
    quotientCarrier n α r ∈ S_ n := by
  cases n with
  | zero => exact squash_mem_truth _
  | succ k =>
    refine mem_type_of_subset (powerset_mem_type (mem_type_pred ha)) fun c hc => ?_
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

noncomputable def quotientLift (n : Nat) (fn c : ZFSet) : ZFSet :=
  if n = 0 then [zf|fn c] else ZFSet.quotientLift (fun x => [zf|fn x]) c

theorem quotientLift_mk {n : Nat} {α r fn a : ZFSet} (ha : α ∈ S_ n)
    (hcompat : ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂])
    (hx : a ∈ α) :
    quotientLift n fn (quotientMk n α r a) = [zf|fn a] := by
  cases n with
  | zero => simp [quotientLift, quotientMk_zero ha hx]
  | succ k =>
    exact quotientLift_equivClosure hx hcompat

theorem quotientLift_mem {n : Nat} {α r β fn c : ZFSet}
    (ha : α ∈ S_ n) (hf : fn ∈ quotientArrow α β)
    (hcompat : ∀ a₁ ∈ α, ∀ a₂ ∈ α, [zf|r a₁ a₂] = verum → [zf|fn a₁] = [zf|fn a₂])
    (hc : c ∈ quotientCarrier n α r) :
    quotientLift n fn c ∈ β := by
  obtain ⟨a, hx, rfl⟩ := quotientCarrier_representation hc
  rw [quotientLift_mk ha hcompat hx]
  exact Aczel.app_mem hf hx

noncomputable def quotientLiftResult (n m : Nat) (fn c : ZFSet) : ZFSet :=
  propVal m (quotientLift n fn c)

theorem quotientIndResult_mem {n : Nat} {α r motive minor c : ZFSet}
    (hmotive : motive ∈ quotientArrow (quotientCarrier n α r) quotientProp)
    (hminor : minor ∈ [zf|(a : α) → motive $(quotientMk n α r a)])
    (hc : c ∈ quotientCarrier n α r) :
    proof ∈ [zf|motive c] := by
  have ⟨a, hx, hc⟩ := quotientCarrier_representation hc
  have hm := Aczel.app_mem hmotive (quotientMk_mem (n := n) (r := r) hx)
  have h := Aczel.app_mem hminor hx
  rw [hc, eq_verum_of_mem hm h]
  exact proof_mem_verum

theorem quotientLiftResult_mem {n m : Nat} {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h c : ZFSet}
    (hseparates : EqualitySeparates m equality)
    (ha : α ∈ S_ n) (hb : β ∈ S_ m)
    (hf : fn ∈ quotientArrow α β) (hh : h ∈ quotientCompat equality α r β fn)
    (hc : c ∈ quotientCarrier n α r) :
    quotientLiftResult n m fn c ∈ β := by
  have h := quotientLift_mem ha hf (quotientCompat_respects hseparates hb hf hh) hc
  rwa [quotientLiftResult, propVal_eq_self_of_mem hb h]

theorem quotientLiftResult_mk {n m : Nat} {equality : ZFSet → ZFSet → ZFSet → ZFSet}
    {α r β fn h a : ZFSet}
    (hseparates : EqualitySeparates m equality)
    (ha : α ∈ S_ n) (hb : β ∈ S_ m)
    (hf : fn ∈ quotientArrow α β) (hh : h ∈ quotientCompat equality α r β fn)
    (hx : a ∈ α) :
    quotientLiftResult n m fn (quotientMk n α r a) = [zf|fn a] := by
  rw [quotientLiftResult, quotientLift_mk ha (quotientCompat_respects hseparates hb hf hh) hx]
  exact propVal_eq_self_of_mem hb (Aczel.app_mem hf hx)

open CategoryTheory

variable {ζ ζ₂ : Sigs} {E : Env ζ} {E₂ : Env ζ₂}
  {ε : Atom ζ 0 → ZFSet.{v}} {ε₂ : Atom ζ₂ 0 → ZFSet.{v}}
  {η : Head ζ .quot}

structure Quot.RulesSound (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{v}) (η : Head ζ .quot) : Prop where
  separates : ∀ l, EqualitySeparates (l.eval ![]) fun b x y =>
    ε (.ind (E.get η).eqHead 0 (fun _ => l) ![b, x] ![y])
  quotAtom : ∀ l a r, ε (.quot η l a r) = quotientCarrier (l.eval ![]) a r
  quotMkAtom : ∀ l a r x, ε (.quotMk η l a r x) = quotientMk (l.eval ![]) a r x
  liftAtom : ∀ l₁ l₂ a r b f h c, ε (.quotLift η l₁ l₂ a r b f h c) =
    quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) f c
  indAtom : ∀ l a r b f c, ε (.quotInd η l a r b f c) = proof

theorem Quot.RulesSound.map (h : Quot.RulesSound E ε η)
    (pre : E.as ⟶ E₂.as) (ha : AtomsMap pre.sigs ε ε₂) :
    Quot.RulesSound E₂ ε₂ (η.map pre.sigs) where
  separates l b hb x hx y hy w hw := by
    apply h.separates l b hb x hx y hy w
    rw [← ha]
    simpa! [dsimp% (Env.lookup .quot).naturality_apply pre η,
      dsimp% Entry.eqHeadNatTrans.naturality_apply] using hw
  quotAtom l a r := (congrFun ha _).trans (h.quotAtom l a r)
  quotMkAtom l a r x := (congrFun ha _).trans (h.quotMkAtom l a r x)
  liftAtom l k a r b f p c := (congrFun ha _).trans (h.liftAtom l k a r b f p c)
  indAtom l a r b f c := (congrFun ha _).trans (h.indAtom l a r b f c)

theorem denote_compatType {n : Nat} (γ : Slots n) (eqHead : Head ζ (.inductive Eq.sig))
    (l : Level 0) (α r β f : Expr ζ 0 n) :
    ε[γ]⟦Quot.compatType eqHead l α r β f⟧ =
      quotientCompat (fun b x y => ε (.ind eqHead 0 (fun _ => l) ![b, x] ![y]))
        ε[γ]⟦α⟧ ε[γ]⟦r⟧ ε[γ]⟦β⟧ ε[γ]⟦f⟧ := by
  simp! [quotientCompat, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]

end Metalean
