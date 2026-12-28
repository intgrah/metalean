/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Division
public import Metalean.Checker.Acceleration.Intrinsic.Reduce

import all Init.Data.Nat.Bitwise.Basic

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

open Decide (Branch)

variable {ζ : Sigs} {E : Env ζ} {m : Type → Type} [Monad m] [∀ α, OrElse (m α)]

structure Fix (ζ : Sigs) where
  nat : Head ζ (.inductive Nat.sig)
  bool : Head ζ (.inductive Bool.sig)
  eq : Head ζ (.inductive Eq.sig)
  sigma : Head ζ (.inductive PSigma.sig)
  le : Head ζ (.inductive Nat.le.sig)
  ite : Head ζ (.const .def 1)
  decBool : Head ζ (.const .def 0)
  eager : Head ζ (.const .def 0)
  bound : Head ζ (.const .opaque 0)
  trans : Head ζ (.const .opaque 0)
  lower : Head ζ (.const .opaque 0)
  loop : Expr ζ 0 0

namespace Fix

variable (C : Fix ζ) {n : Nat}

def extract (E : Env ζ) (go : Head ζ (.const .def 2)) (e : Expr ζ 0 0) :
    Nat → Option (Expr ζ 0 0)
  | 0 => none
  | k + 1 => do
    if let .app (.app (.app f _) _) _ := e then
      if let .app (.app (.app (.app (.const g _) _) _) _) _ := f then
        if g.position == go.position then return f
    extract E go (← Intrinsic.headStep E e).val k

local notation "ℕ" => Expr.nat C.nat
local notation "𝔹" => Expr.bool C.bool
local notation "N" => Expr.natLit C.nat
local notation "B" => Expr.boolLit C.bool
local notation "Z" => Expr.zero C.nat
local notation "S" => Expr.succ C.nat
local notation "L" => Branch.rel C.le
local notation "A" => Expr.op₁ C.eager

attribute [local simp↓] nat_subst succ_subst zero_subst bool_subst boolLit_subst Branch.rel_subst

def go (k x y h : Expr ζ 0 n) : Expr ζ 0 n :=
  .appList C.loop.wkClosed [k,
    .ctor C.sigma 0 0 ![.succ .zero, .succ .zero] ![ℕ] (fun _ => ℕ) ![x] ![y], h]

@[local simp↓] theorem go_subst {p : Nat} (σ : Subst ζ 0 n p) (k x y h : Expr ζ 0 n) :
    (C.go k x y h).subst σ = C.go (k.subst σ) (x.subst σ) (y.subst σ) (h.subst σ) := by
  simp [go, Expr.appList, funext_iff]

abbrev select (b x y : Expr ζ 0 n) : Expr ζ 0 n :=
  .appList (.const C.ite ![.succ .zero]) [ℕ, .eq C.eq (.succ .zero) 𝔹 b (B true),
    .op₂ C.decBool b (B true), x, y]

@[local simp↓] theorem select_subst {p : Nat} (σ : Subst ζ 0 n p) (b x y : Expr ζ 0 n) :
    (C.select b x y).subst σ = C.select (b.subst σ) (x.subst σ) (y.subst σ) := by
  simp [select, Expr.appList, Expr.eq, funext_iff, Fin.forall_fin_succ]

abbrev smaller (x k h y p : Expr ζ 0 n) : Expr ζ 0 n :=
  .appList (.const C.trans ![]) [y, x, k, p, .appList (.const C.lower ![]) [x, k, h]]

abbrev Loop (E : Env ζ) (f : Nat → Nat → Nat) :=
  ∀ k a b, a < k → ∀ h : Expr ζ 0 0, E[#t[]] ⊢ h : L (S (N a)) (N k) →
    E[#t[]] ⊢ C.go (N k) (N a) (N b) h ≡ N (f a b) : ℕ

abbrev Test (E : Env ζ) (beq : Head ζ (.const .def 0)) :=
  ∀ a b, E[(#t[] : Ctx ζ 0 0 0)] ⊢
    .op₂ beq (N a) (N b) ≡ B (Nat.beq a b) : 𝔹

def verifyEager (check : Rule.Check E m) (beq : Head ζ (.const .def 0)) (hb : C.Test E beq) :
    m (PLift (∀ a, E[(#t[] : Ctx ζ 0 0 0)] ⊢ A (N a) ≡ N a : ℕ)) := do
  let ⟨hu⟩ ← Rule.checkIn check #t[ℕ] (A (.var 0))
    (C.select (.op₂ beq (.var 0) (.var 0)) (.var 0) (.var 0)) ℕ
  let ⟨hc⟩ ← Rule.checkIn check #t[𝔹, ℕ] (C.select (.var 0) (.var 1) (.var 1))
    (C.select (.var 0) (.var 1) (.var 1)) ℕ
  let ⟨ht⟩ ← Rule.checkIn check #t[ℕ] (C.select (B true) (.var 0) (.var 0)) (.var 0) ℕ
  return ⟨by
    intro a
    have h := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat a
    have e := hb a a
    rw [show Nat.beq a a = true from by simp] at e
    rule_have u := hu using h
    rule_have c := hc using e, h
    rule_have t := ht using h
    exact u.trans (c.trans t)⟩

def verifyCongr (check : Rule.Check E m) :
    m (PLift (∀ k x y h k' x' y' : Expr ζ 0 0,
      E[#t[]] ⊢ k ≡ k' : ℕ → E[#t[]] ⊢ x ≡ x' : ℕ → E[#t[]] ⊢ y ≡ y' : ℕ →
      E[#t[]] ⊢ h : L (S x) k →
      E[#t[]] ⊢ h : L (S x') k' ∧ E[#t[]] ⊢ C.go k x y h ≡ C.go k' x' y' h : ℕ)) := do
  let ⟨hl⟩ ← Rule.checkIn check #t[ℕ, ℕ] (L (S (.var 0)) (.var 1)) (L (S (.var 0)) (.var 1)) .prop
  let t := C.go (n := 4) (.var 0) (.var 1) (.var 2) (.var 3)
  let ⟨hc⟩ ← Rule.checkIn check #t[ℕ, ℕ, ℕ, L (S (.var 1)) (.var 0)] t t ℕ
  return ⟨by
    intro k x y h k' x' y' hk hx hy hh
    dsimp only [t] at hc
    rule_have l := hl using hx, hk
    rule_have c := hc using hk, hx, hy, hh
    exact ⟨.defeqDF l hh, c⟩⟩

def verify (check : Rule.Check E m) (op beq : Head ζ (.const .def 0)) (hb : C.Test E beq)
    {f : Nat → Nat → Nat} (hr : C.Loop E f) :
    m (PLift (Division.Correct E C.nat op f)) := do
  let ⟨he⟩ ← C.verifyEager check beq hb
  let ⟨hc⟩ ← C.verifyCongr check
  let ⟨hu⟩ ← Rule.checkIn check #t[ℕ, ℕ, L (S (.var 0)) (A (S (.var 0)))]
    (.op₂ op (.var 0) (.var 1)) (C.go (A (S (.var 0))) (.var 0) (.var 1) (.var 2)) ℕ
  let ⟨hl⟩ ← Rule.checkIn check #t[ℕ, ℕ] (L (S (.var 0)) (.var 1)) (L (S (.var 0)) (.var 1)) .prop
  let ⟨hp⟩ ← Rule.checkIn check #t[ℕ] (.op₁ C.bound (.var 0)) (.op₁ C.bound (.var 0))
    (L (S (.var 0)) (S (.var 0)))
  return ⟨by
    intro a b
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat i
    rule_have p := hp using hN a
    rule_have l := hl using hN a, he (a + 1)
    have h := Defeq.defeqDF l.symm p
    rule_have u := hu using hN a, hN b, h
    have ⟨h', c⟩ := hc _ _ _ _ _ _ _ (he (a + 1)) (hN a) (hN b) h
    exact u.trans (c.trans (hr (a + 1) a b (Nat.lt_succ_self a) _ h'))⟩

def verifyGcd (check : Rule.Check E m) (rem : Head ζ (.const .def 0))
    (modLt pos : Head ζ (.const .opaque 0)) (hm : Division.Correct E C.nat rem Nat.mod) :
    m (PLift (C.Loop E Nat.gcd)) := do
  let ⟨hc⟩ ← C.verifyCongr check
  let ⟨hz⟩ ← Rule.checkIn check #t[ℕ, ℕ, L (S Z) (S (.var 0))]
    (C.go (S (.var 0)) Z (.var 1) (.var 2)) (.var 1) ℕ
  let Γ := (#t[ℕ, ℕ, ℕ, L (S (S (.var 1))) (S (.var 0))] : Ctx ζ 0 0 4)
  let x : Expr ζ 0 4 := S (.var 1)
  let y := Expr.op₂ rem (.var 2) x
  let p := C.smaller x (.var 0) (.var 3) y
    (.appList (.const modLt ![]) [.var 2, x, .op₁ pos (.var 1)])
  let ⟨hp⟩ ← Rule.checkIn check Γ p p (L (S y) (.var 0))
  let ⟨hs⟩ ← Rule.checkIn check Γ (C.go (S (.var 0)) x (.var 2) (.var 3))
    (C.go (.var 0) y x p) ℕ
  return ⟨by
    intro k a b ha h hh
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat i
    dsimp only [Γ, p, x, y, smaller] at hp hs
    induction k generalizing a b h with
    | zero => omega
    | succ k ih =>
      cases a with
      | zero =>
        rule_have z := hz using hN k, hN b, hh
        rw [Nat.gcd_zero_left]
        exact z
      | succ a =>
        rule_have r := hp using hN k, hN a, hN b, hh
        rule_have s := hs using hN k, hN a, hN b, hh
        have ⟨h', c⟩ := hc _ _ _ _ _ _ _ (hN k) (hm b (a + 1)) (hN (a + 1)) r
        rw [Nat.gcd_succ]
        exact s.trans (c.trans (ih _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos a))
          (Nat.le_of_lt_succ ha)) _ h'))⟩

structure Bits (ζ : Sigs) where
  fn : Expr ζ 0 0
  add : Head ζ (.const .def 0)
  rem : Head ζ (.const .def 0)
  div : Head ζ (.const .def 0)
  beq : Head ζ (.const .def 0)
  ne : Head ζ (.const .opaque 0)
  decrease : Head ζ (.const .opaque 0)

variable (D : Bits ζ) (f : Bool → Bool → Bool)

local notation "Add" => Expr.op₂ D.add
local notation "Rem" => Expr.op₂ D.rem
local notation "Div" => Expr.op₂ D.div
local notation "One" => S Z
local notation "Two" => S One

def combine (x y r : Expr ζ 0 n) :=
  C.select (.app (.app D.fn.wkClosed (.op₂ D.beq x One)) (.op₂ D.beq y One))
    (S (Add r r)) (Add r r)

@[local simp↓] theorem combine_subst {p : Nat} (σ : Subst ζ 0 n p) (x y r : Expr ζ 0 n) :
    (C.combine D x y r).subst σ = C.combine D (x.subst σ) (y.subst σ) (r.subst σ) := by
  simp [combine, Expr.op₂, Expr.appList, funext_iff, Fin.forall_fin_succ]

def verifyCase (check : Rule.Check E m) (ha : Division.Correct E C.nat D.add Nat.add)
    (a b : Nat) :
    m (PLift (∀ r, E[(#t[] : Ctx ζ 0 0 0)] ⊢ C.combine D (N a) (N b) (N r) ≡
      N (if f (decide (a = 1)) (decide (b = 1)) then r + r + 1 else r + r) : ℕ)) := do
  let v := f (decide (a = 1)) (decide (b = 1))
  let ⟨ht⟩ ← Rule.checkIn check #t[ℕ] (C.combine D (N a) (N b) (.var 0))
    (if v then S (Add (.var 0) (.var 0)) else Add (.var 0) (.var 0)) ℕ
  return ⟨by
    intro r
    have h := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat r
    dsimp only [v] at ht
    split at ht
    · rename_i hv
      rw [ite_eq_left hv]
      rule_have t := ht using h
      exact t.trans (succ_congr (ha r r))
    · rename_i hv
      rw [ite_eq_right hv]
      rule_have t := ht using h
      exact t.trans (ha r r)⟩

abbrev Joined (E : Env ζ) :=
  ∀ a b r (t : Expr ζ 0 0), E[#t[]] ⊢ t ≡ N r : ℕ →
    E[#t[]] ⊢ C.combine D (Rem (N a) Two) (Rem (N b) Two) t ≡
      N (if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) then r + r + 1 else r + r) : ℕ

def verifyCombine (check : Rule.Check E m) (ha : Division.Correct E C.nat D.add Nat.add)
    (hm : Division.Correct E C.nat D.rem Nat.mod) :
    m (PLift (C.Joined D f E)) := do
  let ⟨h₀₀⟩ ← C.verifyCase D f check ha 0 0
  let ⟨h₀₁⟩ ← C.verifyCase D f check ha 0 1
  let ⟨h₁₀⟩ ← C.verifyCase D f check ha 1 0
  let ⟨h₁₁⟩ ← C.verifyCase D f check ha 1 1
  let t := C.combine D (n := 3) (.var 0) (.var 1) (.var 2)
  let ⟨hc⟩ ← Rule.checkIn check #t[ℕ, ℕ, ℕ] t t ℕ
  return ⟨by
    intro a b r z hz
    dsimp only [t] at hc
    rule_have c := hc using hm a 2, hm b 2, hz
    apply c.trans
    change E[#t[]] ⊢ C.combine D (N (a % 2)) (N (b % 2)) (N r) ≡ _ : ℕ
    rcases Nat.mod_two_eq_zero_or_one a with h₁ | h₁ <;>
      rcases Nat.mod_two_eq_zero_or_one b with h₂ | h₂ <;> rw [h₁, h₂]
    · exact h₀₀ r
    · exact h₀₁ r
    · exact h₁₀ r
    · exact h₁₁ r⟩

def verifyBits (check : Rule.Check E m) (hd : Division.Correct E C.nat D.div Nat.div)
    (hj : C.Joined D f E) :
    m (PLift (C.Loop E (Nat.bitwise f))) := do
  let ⟨hc⟩ ← C.verifyCongr check
  let ⟨hz⟩ ← Rule.checkIn check #t[ℕ, ℕ, L (S Z) (S (.var 0))]
    (C.go (S (.var 0)) Z (.var 1) (.var 2)) (if f false true then .var 1 else Z) ℕ
  let ⟨hr⟩ ← Rule.checkIn check #t[ℕ, ℕ, L (S (S (.var 1))) (S (.var 0))]
    (C.go (S (.var 0)) (S (.var 1)) Z (.var 2)) (if f true false then S (.var 1) else Z) ℕ
  let Γ := (#t[ℕ, ℕ, ℕ, L (S (S (.var 1))) (S (.var 0))] : Ctx ζ 0 0 4)
  let x : Expr ζ 0 4 := S (.var 1)
  let y : Expr ζ 0 4 := S (.var 2)
  let p := C.smaller x (.var 0) (.var 3) (Div x Two) (.op₂ D.decrease x (.op₁ D.ne (.var 1)))
  let ⟨hp⟩ ← Rule.checkIn check Γ p p (L (S (Div x Two)) (.var 0))
  let ⟨hs⟩ ← Rule.checkIn check Γ (C.go (S (.var 0)) x y (.var 3))
    (C.combine D (Rem x Two) (Rem y Two) (C.go (.var 0) (Div x Two) (Div y Two) p)) ℕ
  return ⟨by
    intro k a b ha h hh
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat i
    dsimp only [Γ, p, x, y, smaller] at hp hs
    induction k generalizing a b h with
    | zero => omega
    | succ k ih =>
      cases a with
      | zero =>
        unfold Nat.bitwise
        cases hv : f false true <;>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at hz ⊢ <;>
          rule_have z := hz using hN k, hN b, hh <;> exact z
      | succ a =>
        cases b with
        | zero =>
          unfold Nat.bitwise
          cases hv : f true false <;>
            simp only [hv, Nat.succ_ne_zero, Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;>
            rule_have z := hr using hN k, hN a, hh <;> exact z
        | succ b =>
          rule_have r := hp using hN k, hN a, hN b, hh
          rule_have s := hs using hN k, hN a, hN b, hh
          have ⟨h', c⟩ := hc _ _ _ _ _ _ _ (hN k) (hd (a + 1) 2) (hd (b + 1) 2) r
          have u :=
            ih _ ((b + 1) / 2) (Nat.lt_of_lt_of_le (Nat.bitwise_rec_lemma (Nat.succ_ne_zero a))
            (Nat.le_of_lt_succ ha)) _ h'
          unfold Nat.bitwise
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact s.trans (hj (a + 1) (b + 1) _ _ (c.trans u))⟩

end Fix

end Metalean.Checker.Acceleration.Nat
