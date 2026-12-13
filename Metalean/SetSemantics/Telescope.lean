/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Metalean.Meta.ZF
public import Metalean.Data.Tele
public import Metalean.Data.Fin
public import Metalean.SetTheory.ZFC.Aczel.Universe

@[expose] public section

universe u

namespace Metalean

open ZFSet

abbrev Slots (n : Nat) : Type (u + 1) := Fin n → ZFSet.{u}
abbrev Dom (n : Nat) : Type (u + 1) := Slots n → ZFSet.{u}
abbrev SemTele := Tele Dom

namespace Slots

abbrev snoc {n : Nat} (s : Slots n) (x : ZFSet) : Slots (n + 1) :=
  Fin.snoc s x

end Slots

namespace SemTele

variable {a b : Nat}

noncomputable def fold (former : ZFSet → (ZFSet → ZFSet) → ZFSet) :
    Dom b → SemTele a b → Dom a :=
  Tele.foldr fun domain rest γ => former (domain γ) fun d => rest (γ.snoc d)

noncomputable def pi : Dom b → SemTele a b → Dom a := fold Aczel.pi
noncomputable def lam : Dom b → SemTele a b → Dom a := fold Aczel.lam

noncomputable def app {b : Nat} : SemTele a b → Slots b → ZFSet → ZFSet
  | .nil => fun _ fn => fn
  | .snoc Δ _ => fun γ fn => Aczel.app (app Δ (Fin.init γ) fn) (γ (Fin.last _))

theorem app_eq_apps {count : Nat} (Δ : SemTele a (a + count)) (γ : Slots (a + count))
    (fn : ZFSet) :
    SemTele.app Δ γ fn = Aczel.apps fn (fun f => γ (Fin.natAdd a f)) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc count Δ domain ih =>
    change Aczel.app (SemTele.app Δ (Fin.init γ) fn) (γ (Fin.last (a + count))) = _
    rw [ih, Fin.comp_natAdd_eq_snoc]
    simp

end SemTele

variable {a b : Nat} {reach : Slots.{u} a → Prop}

inductive Reachable {a : Nat} (reach : Slots a → Prop) : {b : Nat} → SemTele a b → Slots b → Prop
  | nil {s : Slots a} :
    reach s →
    Reachable reach .nil s
  | snoc {b : Nat} {Δ : SemTele a b} {domain : Dom b} {s : Slots (b + 1)} :
    Reachable reach Δ (Fin.init s) →
    s (Fin.last b) ∈ domain (Fin.init s) →
    Reachable reach (Δ.snoc domain) s

theorem Reachable.base {Δ : SemTele a b} {γ : Slots b}
    (h : Reachable reach Δ γ) :
    reach (fun base => γ (base.castLE Δ.le)) := by
  induction h with
  | nil hreach => simpa using hreach
  | snoc hprefix hlast ih => simpa [Fin.init] using ih

theorem Reachable.init {Δ : SemTele a b} {domain : Dom b}
    {γ : Slots (b + 1)} :
    Reachable reach (Δ.snoc domain) γ →
    Reachable reach Δ (Fin.init γ)
  | .snoc hprefix _ => hprefix

theorem Reachable.last {Δ : SemTele a b} {domain : Dom b}
    {γ : Slots (b + 1)} :
    Reachable reach (Δ.snoc domain) γ →
    γ (Fin.last b) ∈ domain (Fin.init γ)
  | .snoc _ hlast => hlast

noncomputable def Reachable.snocEquiv (Δ : SemTele a b) (domain : Dom b) :
    {s // Reachable reach (Δ.snoc domain) s} ≃
      (current : {s // Reachable reach Δ s}) × domain current.val where
  toFun final := ⟨⟨Fin.init final.val, Reachable.init final.property⟩,
    ⟨final.val (Fin.last b), Reachable.last final.property⟩⟩
  invFun point := ⟨point.1.val.snoc point.2.val,
    .snoc (by simp [point.1.property]) (by simp [point.2.property])⟩
  left_inv final := Subtype.ext (Fin.snoc_init_self final.val)
  right_inv point := by
    rcases point with ⟨⟨current, hcurrent⟩, ⟨value, hvalue⟩⟩
    apply Sigma.ext (Subtype.ext (show Fin.init (current.snoc value) = current from
      Fin.init_snoc (α := fun _ => ZFSet.{u}) (p := current) (x := value)))
    simp [Slots.snoc, Subtype.heq_iff_coe_eq]

theorem Reachable.card_lt {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {Δ : SemTele a b}
    (hdoms : Tele.Forall (fun _ domain => ∀ γ, domain γ ∈ V_ κ.ord) Δ)
    (hreach : Cardinal.mk (Subtype reach) < Cardinal.lift.{u + 1} κ) :
    Cardinal.mk {s // Reachable reach Δ s} < Cardinal.lift.{u + 1} κ := by
  induction hdoms with
  | nil =>
    exact (Cardinal.mk_le_of_injective
      (f := fun final : {s // Reachable reach (.nil : SemTele a a) s} =>
        (⟨final.val, Reachable.base final.property⟩ : Subtype reach))
      (fun _ _ h => Subtype.ext (congrArg (fun p : Subtype reach => p.val) h))).trans_lt hreach
  | snoc Δ domain ih =>
    rw [Cardinal.mk_congr (Reachable.snocEquiv _ _), Cardinal.mk_sigma]
    exact Cardinal.sum_lt_of_isRegular hκ.isRegular.lift ih fun current => by
      rw [ZFSet.cardinalMk_coe_sort]
      exact Cardinal.lift_lt.mpr (card_lt_of_mem_vonNeumann hκ (domain current.val))

theorem Reachable.app_mem {Δ : SemTele a b} {γ : Slots a} {final : Slots b}
    {domain : Dom b} {fn : ZFSet} (h : Reachable (· = γ) Δ final) (hf : fn ∈ Δ.pi domain γ) :
    SemTele.app Δ final fn ∈ domain final := by
  induction Δ with
  | nil =>
    have .nil he := h
    subst final
    exact hf
  | snoc Δ next ih =>
    have .snoc hprior hlast := h
    simpa [SemTele.app] using Aczel.app_mem (ih hprior hf) hlast

theorem Reachable.app_lam {Δ : SemTele a b} {base : Slots a} {final : Slots b}
    {leaf : Dom b} (h : Reachable (· = base) Δ final) :
    SemTele.app Δ final (Δ.lam leaf base) = leaf final := by
  induction Δ with
  | nil =>
    have .nil hbase := h
    subst final
    rfl
  | snoc Δ domain ih =>
    have .snoc hprior hlast := h
    change Aczel.app
      (SemTele.app Δ (Fin.init final) (SemTele.lam (fun current =>
        Aczel.lam (domain current) fun value => leaf (current.snoc value)) Δ base))
      (final (Fin.last _)) = _
    rw [ih hprior, Aczel.app_lam hlast]
    exact congrArg leaf (Fin.snoc_init_self final)

theorem Reachable.lam_mem_pi {cod leaf : Dom b} {Δ : SemTele a b} :
    (∀ γ, Reachable reach Δ γ → leaf γ ∈ cod γ) →
    ∀ γ, reach γ → Δ.lam leaf γ ∈ Δ.pi cod γ := by
  intro h γ hγ
  induction Δ with
  | nil => exact h γ (.nil hγ)
  | snoc Δ domain ih =>
    refine ih fun current hcurrent => Aczel.lam_mem_pi fun value hvalue => ?_
    exact h _ (.snoc (by simpa using hcurrent) (by simpa using hvalue))

theorem Reachable.fixed {Δ : SemTele a b} {final : Slots b}
    (h : Reachable reach Δ final) :
    Reachable (· = fun i => final (i.castLE Δ.le)) Δ final := by
  induction h with
  | nil => exact .nil rfl
  | snoc _ hx ih => exact .snoc ih hx

theorem Reachable.fixed_append {k : Nat} {Δ : SemTele a (a + k)} {γ : Slots a} {values : Slots k}
    (h : Reachable reach Δ (Fin.append γ values)) :
    Reachable (· = γ) Δ (Fin.append γ values) := by
  have hf := Reachable.fixed h
  rwa [show (fun i : Fin a => Fin.append γ values (i.castLE Δ.le)) = γ from
    funext (Fin.append_left γ values)] at hf

namespace SemTele

theorem fold_congr (Δ : SemTele a b) (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hF : ∀ A f₁ f₂, (∀ x ∈ A, f₁ x = f₂ x) → F A f₁ = F A f₂)
    {leaf₁ leaf₂ : Dom b} (γ : Slots a)
    (h : ∀ final, Reachable (· = γ) Δ final → leaf₁ final = leaf₂ final) :
    Δ.fold F leaf₁ γ = Δ.fold F leaf₂ γ := by
  induction Δ with
  | nil => exact h γ (.nil rfl)
  | snoc Δ domain ih =>
    refine ih fun current hcurrent => hF _ _ _ fun value hvalue => ?_
    exact h (current.snoc value) (.snoc (by simpa using hcurrent) (by simpa using hvalue))

theorem lam_app {cod : Dom b} (Δ : SemTele a b)
    (γ : Slots a) (fn : ZFSet) (hf : fn ∈ Δ.pi cod γ) :
    Δ.lam (fun δ => SemTele.app Δ δ fn) γ = fn := by
  induction Δ with
  | nil => rfl
  | snoc Δ domain ih =>
    refine Eq.trans ?_ (ih (cod := fun δ => Aczel.pi (domain δ)
      fun x => cod (δ.snoc x)) hf)
    apply fold_congr Δ Aczel.lam (fun _ _ _ h => Aczel.lam_congr h)
    intro δ hδ
    simpa [app, Slots.snoc] using Aczel.lam_app (Reachable.app_mem hδ hf)

theorem app_empty (Δ : SemTele a b) (γ : Slots b) :
    SemTele.app Δ γ ∅ = ∅ := by
  induction Δ with
  | nil => rfl
  | snoc Δ domain ih => simp [app, ih, Aczel.app_empty]

theorem lam_empty (Δ : SemTele a b) (γ : Slots a) :
    Δ.lam (fun _ => ∅) γ = ∅ := by
  induction Δ with
  | nil => rfl
  | snoc Δ domain ih =>
    have h (s) : Aczel.lam (domain s) (fun _ => ∅) = ∅ :=
      Aczel.lam_eq_empty fun _ _ => rfl
    simpa [lam, fold, h] using ih

theorem pi_mem_truth (Δ : SemTele a b) {cod : Dom b}
    (h : ∀ s, cod s ∈ truth) (γ : Slots a) : Δ.pi cod γ ∈ truth := by
  induction Δ with
  | nil => exact h γ
  | snoc Δ domain ih =>
    exact ih fun _ => Aczel.pi_mem_truth fun _ _ => h _

end SemTele
variable {a b level : Nat} {reach : Slots.{u} a → Prop}

abbrev SemTele.DomsIn (level : Nat) {a b : Nat} (Δ : SemTele a b) : Prop :=
  Tele.Forall (fun _ domain => ∀ γ, domain γ ∈ U_ level) Δ

theorem SemTele.DomsIn.mono {level level' : Nat} (hle : level ≤ level')
    {tele : SemTele a b} (h : tele.DomsIn level) : tele.DomsIn level' := by
  induction h <;> constructor <;> solve_by_elim [type_mono]

theorem SemTele.lam_mem_type {Δ : SemTele a b} (hdoms : Δ.DomsIn level)
    {leaf : Dom b} {γ : Slots a}
    (h : ∀ δ, Reachable (· = γ) Δ δ → leaf δ ∈ U_ level) :
    Δ.lam leaf γ ∈ U_ level := by
  induction hdoms with
  | nil => exact h γ (.nil rfl)
  | snoc _ hdomain ih =>
    refine ih fun δ hδ => Aczel.lam_mem_vonNeumann
      (Cardinal.inaccessible_isInaccessible level) (hdomain δ) fun x hx => ?_
    exact h _ (.snoc (by simpa using hδ) (by simpa using hx))

theorem Reachable.mem_type_of_domsIn {Δ : SemTele a b} {γ : Slots b} {level : Nat}
    (h : Reachable reach Δ γ) (hdoms : Δ.DomsIn level) (v : Fin b) (hv : a ≤ v.val) :
    γ v ∈ U_ level := by
  induction h with
  | nil =>
    omega
  | @snoc b Δ domain γ _ hlast ih =>
    have .snoc hdoms hdomain := hdoms
    cases v using Fin.lastCases with
    | last => exact mem_type_of_mem (hdomain (Fin.init γ)) hlast
    | cast v => exact ih hdoms v (by simpa using hv)

theorem Reachable.mono {reach₁ reach₂ : Slots a → Prop}
    {Δ : SemTele a b} {γ : Slots b}
    (h : Reachable reach₁ Δ γ) (hle : reach₁ ≤ reach₂) :
    Reachable reach₂ Δ γ := by
  induction h <;> solve_by_elim

end Metalean
