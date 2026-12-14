/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Metalean.Meta.ZF
public import Metalean.SetTheory.ZFC.Aczel.Spine
public import Metalean.Data.Fin
public import Metalean.SetTheory.ZFC.Aczel.Universe

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev Slots (n : Nat) : Type (u + 1) := Fin n → ZFSet.{u}

namespace Slots

abbrev snoc {n : Nat} (s : Slots n) (x : ZFSet) : Slots (n + 1) :=
  Fin.snoc s x

end Slots

abbrev Domains (n : Nat) := (i : Fin n) → Slots.{u} i.val → ZFSet.{u}

namespace Domains

variable {n : Nat}

def Fits (D : Domains n) (xs : Slots n) : Prop :=
  ∀ i, xs i ∈ D i (fun j => xs (j.castLE i.isLt.le))

def Bounded (D : Domains n) (U : ZFSet) : Prop :=
  ∀ (i : Fin n) (xs : Slots i.val),
  Fits (n := i.val) (fun j => D (j.castLE i.isLt.le)) xs → D i xs ∈ U

variable {D : Domains (n + 1)} {xs : Slots (n + 1)} {level : Nat} {U : ZFSet}

theorem Fits.init (h : D.Fits xs) : Fits (Fin.init D) (Fin.init xs) :=
  fun i => h i.castSucc

theorem Fits.last (h : D.Fits xs) : xs (Fin.last n) ∈ D (Fin.last n) (Fin.init xs) :=
  h (Fin.last n)

theorem Fits.snoc {ys : Slots n} {x : ZFSet} (h : Fits (Fin.init D) ys)
    (hx : x ∈ D (Fin.last n) ys) : D.Fits (ys.snoc x) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    change ys.snoc x (Fin.last n) ∈ D (Fin.last n) (Fin.init (ys.snoc x))
    simpa [Slots.snoc] using hx
  | cast i =>
    change ys.snoc x i.castSucc ∈ D i.castSucc (fun j => ys.snoc x (j.castLE i.isLt.le).castSucc)
    simp only [Slots.snoc, Fin.snoc_castSucc]
    exact h i

theorem Bounded.init (h : D.Bounded U) : Bounded (Fin.init D) U :=
  fun i => h i.castSucc

theorem Bounded.last (h : D.Bounded U) {ys : Slots n} (hy : Fits (Fin.init D) ys) :
    D (Fin.last n) ys ∈ U :=
  h _ _ hy

theorem Fits.mem_type {D : Domains n} {xs : Slots n} (h : D.Fits xs) (hd : D.Bounded (U_ level))
    (i : Fin n) : xs i ∈ U_ level :=
  mem_type_of_mem (hd i (fun j => xs (j.castLE i.isLt.le))
    fun j => h (j.castLE i.isLt.le)) (h i)

theorem card_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {D : Domains.{u} n} (hd : D.Bounded (V_ κ.ord)) :
    Cardinal.mk (Subtype D.Fits) < Cardinal.lift.{u + 1} κ := by
  induction n with
  | zero =>
    have hone : Unique (Subtype D.Fits) := ⟨⟨⟨![], nofun⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Cardinal.mk_eq_one]
    exact Cardinal.one_lt_aleph0.trans_le hκ.lift.isRegular.aleph0_le
  | succ n ih =>
    let f (x : Subtype D.Fits) :
        (y : Subtype (Fits (Fin.init D))) × D (Fin.last n) y.val :=
      ⟨⟨Fin.init x.val, x.property.init⟩, x.val (Fin.last n), x.property.last⟩
    have hinj : Function.Injective f := by
      intro x y h
      have hi := congrArg (fun p => p.1.val) h
      have hl := congrArg (fun p => p.2.val) h
      apply Subtype.ext
      rw [← Fin.snoc_init_self x.val, ← Fin.snoc_init_self y.val]
      exact congr(Fin.snoc $hi $hl)
    apply (Cardinal.mk_le_of_injective hinj).trans_lt
    rw [Cardinal.mk_sigma]
    exact Cardinal.sum_lt_of_isRegular hκ.isRegular.lift (ih hd.init) fun y => by
      rw [ZFSet.cardinalMk_coe_sort]
      exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann hκ (hd.last y.property))

noncomputable def fold (F : ZFSet → (ZFSet → ZFSet) → ZFSet) :
    {n : Nat} → Domains n → (Slots n → ZFSet) → ZFSet
  | 0 => fun _ leaf => leaf ![]
  | n + 1 => fun D leaf =>
    fold F (Fin.init D) fun xs => F (D (Fin.last n) xs) fun x => leaf (xs.snoc x)

variable {D : Domains n} {xs : Slots n} {leaf cod : Slots n → ZFSet}

theorem Fits.apps_mem (h : D.Fits xs) {fn : ZFSet} (hf : fn ∈ D.fold Aczel.pi cod) :
    Aczel.apps fn xs ∈ cod xs := by
  induction n with
  | zero => rw [Subsingleton.elim xs ![]]; exact hf
  | succ n ih =>
    have hx := Aczel.app_mem (ih h.init (cod := fun ys =>
      Aczel.pi (D (Fin.last n) ys) fun y => cod (ys.snoc y)) hf) h.last
    simpa [Slots.snoc, ← Aczel.apps_snoc] using hx

theorem Fits.apps_lam (h : D.Fits xs) :
    Aczel.apps (D.fold Aczel.lam leaf) xs = leaf xs := by
  induction n with
  | zero => rw [Subsingleton.elim xs ![]]; rfl
  | succ n ih =>
    have he := ih (leaf := fun ys => Aczel.lam (D (Fin.last n) ys) fun y => leaf (ys.snoc y)) h.init
    rw [fold, ← Fin.snoc_init_self xs, Aczel.apps_snoc, he]
    exact Aczel.app_lam h.last

theorem lam_mem_pi (h : ∀ xs, D.Fits xs → leaf xs ∈ cod xs) :
    D.fold Aczel.lam leaf ∈ D.fold Aczel.pi cod := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    rw [fold, fold]
    exact ih fun xs hxs => Aczel.lam_mem_pi fun x hx => h _ (Fits.snoc hxs hx)

theorem fold_congr (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hF : ∀ A f₁ f₂, (∀ x ∈ A, f₁ x = f₂ x) → F A f₁ = F A f₂)
    {leaf₁ leaf₂ : Slots n → ZFSet} (h : ∀ xs, D.Fits xs → leaf₁ xs = leaf₂ xs) :
    D.fold F leaf₁ = D.fold F leaf₂ := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    simp only [fold]
    exact ih fun xs hxs => hF _ _ _ fun x hx => h _ (Fits.snoc hxs hx)

theorem lam_apps {fn : ZFSet} (hf : fn ∈ D.fold Aczel.pi cod) :
    D.fold Aczel.lam (Aczel.apps fn) = fn := by
  induction n with
  | zero =>
    change Aczel.apps fn ![] = fn
    rfl
  | succ n ih =>
    rw [fold] at hf ⊢
    refine Eq.trans ?_ (ih hf)
    apply fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    intro xs hxs
    simpa [Slots.snoc] using Aczel.lam_app (hxs.apps_mem hf)

theorem pi_mem_truth (h : ∀ xs, cod xs ∈ truth) : D.fold Aczel.pi cod ∈ truth := by
  induction n with
  | zero => exact h ![]
  | succ n ih =>
    rw [fold]
    exact ih fun _ => Aczel.pi_mem_truth fun _ _ => h _

theorem lam_mem_type (hd : D.Bounded (U_ level)) (h : ∀ xs, D.Fits xs → leaf xs ∈ U_ level) :
    D.fold Aczel.lam leaf ∈ U_ level := by
  induction n with
  | zero => exact h ![] nofun
  | succ n ih =>
    rw [fold]
    exact ih hd.init fun xs hxs => Aczel.lam_mem_vonNeumann
      (Cardinal.inaccessible_isInaccessible level) (hd.last hxs) fun x hx => h _ (Fits.snoc hxs hx)

end Domains

end Metalean
