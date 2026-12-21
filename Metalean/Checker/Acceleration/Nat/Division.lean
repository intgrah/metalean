/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Decide.Branch

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

open Decide (Branch)

variable {ζ : Sigs} {E : Env ζ} {m : Type → Type} [Monad m] [∀ α, OrElse (m α)]

structure Division (ζ : Sigs) where
  branch : Branch ζ
  le : Head ζ (.inductive Nat.le.sig)
  dec : Head ζ (.const .def 0)
  sub : Head ζ (.const .def 0)
  bound : Head ζ (.const .opaque 0)
  decrease : Head ζ (.const .opaque 0)
  loop : Head ζ (.const .def 0)
  entry : Head ζ (.const .def 0)

namespace Division

variable (C : Division ζ) {n : Nat}

local notation "ℕ" => Expr.nat C.branch.nat
local notation "N" => Expr.natLit C.branch.nat
local notation "S" => Expr.succ C.branch.nat
local notation "Z" => Expr.zero C.branch.nat
local notation "L" => Branch.rel C.le
local notation "D" => Expr.op₂ C.dec
local notation "¬₀" => Expr.not C.branch.empty
local notation "If" => Expr.dite C.branch.dite ℕ
local notation "Sub" => Expr.op₂ C.sub
local notation "F" => Expr.op₂ C.entry

attribute [local simp↓] nat_subst succ_subst zero_subst Branch.rel_subst Branch.not_subst
  Branch.false_subst

abbrev go (y hy k x h : Expr ζ 0 n) : Expr ζ 0 n :=
  .appList (.const C.loop ![]) [y, hy, k, x, h]

abbrev smaller (y hy k x h p : Expr ζ 0 n) : Expr ζ 0 n :=
  .appList (.const C.decrease ![]) [x, y, k, hy, p, h]

structure Recursion (η : Head ζ (.inductive Nat.sig)) (f : Nat → Nat → Nat) where
  base {n : Nat} (x : Expr ζ 0 n) : Expr ζ 0 n
  step {n : Nat} (r : Expr ζ 0 n) : Expr ζ 0 n
  base_subst : ∀ {n k} (σ : Subst ζ 0 n k) x, (base x).subst σ = base (x.subst σ)
  step_subst : ∀ {n k} (σ : Subst ζ 0 n k) x, (step x).subst σ = step (x.subst σ)
  stop : ∀ a b, b = 0 ∨ a < b →
    base (.natLit η a) = (.natLit η (f a b) : Expr ζ 0 0)
  next : ∀ a b, 0 < b → b ≤ a →
    step (.natLit η (f (a - b) b)) = (.natLit η (f a b) : Expr ζ 0 0)

def quotient (η : Head ζ (.inductive Nat.sig)) : Recursion η Nat.div where
  base _ := .zero η
  step r := .succ η r
  base_subst := fun σ _ => zero_subst σ
  step_subst := fun σ x => succ_subst σ x
  stop := by
    intro a b h
    change _ = Expr.natLit η (a / b)
    rcases h with rfl | h
    · rw [Nat.div_zero]; rfl
    · rw [Nat.div_eq_of_lt h]; rfl
  next := by
    intro a b hb h
    change _ = Expr.natLit η (a / b)
    rw [Nat.div_eq_sub_div hb h]
    rfl

def remainder (η : Head ζ (.inductive Nat.sig)) : Recursion η Nat.mod where
  base x := x
  step r := r
  base_subst := fun _ _ => rfl
  step_subst := fun _ _ => rfl
  stop := by
    intro a b h
    change _ = Expr.natLit η (a % b)
    rcases h with rfl | h
    · rw [Nat.mod_zero]
    · rw [Nat.mod_eq_of_lt h]
  next := by
    intro a b _ h
    change _ = Expr.natLit η (a % b)
    rw [Nat.mod_eq_sub_mod h]
    rfl

variable {f : Nat → Nat → Nat} (R : Recursion C.branch.nat f)

attribute [local simp↓] Recursion.base_subst Recursion.step_subst

abbrev test (x y t e : Expr ζ 0 n) : Expr ζ 0 n := If (L x y) (D x y) t e

abbrev call (y hy k x h p : Expr ζ 0 n) :=
  R.step (C.go y hy k (Sub x y) (C.smaller y hy k x h p))

abbrev more : Expr ζ 0 5 :=
  .lam (L (.var 0) (.var 3)) (C.call R (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

abbrev done : Expr ζ 0 2 :=
  .lam (¬₀ (L (.var 0) (.var 1))) (R.base (.var 1))

abbrev context :=
  (#t[ℕ, L (S Z) (.var 0), ℕ, ℕ, L (S (.var 3)) (S (.var 2))] : Ctx ζ 0 0 5)

abbrev Loop (f : Nat → Nat → Nat) (E : Env ζ) :=
  ∀ (b : Nat), 0 < b → ∀ hy : Expr ζ 0 0, E[#t[]] ⊢ hy : L (N 1) (N b) →
  ∀ k a, a < k → ∀ h : Expr ζ 0 0, E[#t[]] ⊢ h : L (S (N a)) (N k) →
    E[#t[]] ⊢ C.go (N b) hy (N k) (N a) h ≡ N (f a b) : ℕ

abbrev Subtract (E : Env ζ) :=
  ∀ a b, E[(#t[] : Ctx ζ 0 0 0)] ⊢ Sub (N a) (N b) ≡ N (a - b) : ℕ

def recursiveStep (check : Rule.Check E m) (hs : C.Subtract E) :
    m (PLift (∀ b hy k a q p,
      E[(#t[] : Ctx ζ 0 0 0)] ⊢ hy : L (N 1) (N b) →
      E[#t[]] ⊢ q : L (S (N a)) (S (N k)) →
      E[#t[]] ⊢ p : L (N b) (N a) →
      (∀ r, E[#t[]] ⊢ r : L (S (N (a - b))) (N k) →
        E[#t[]] ⊢ C.go (N b) hy (N k) (N (a - b)) r ≡ N (f (a - b) b) : ℕ) →
      E[#t[]] ⊢ C.call R (N b) hy (N k) (N a) q p ≡ R.step (N (f (a - b) b)) : ℕ)) := do
  let ⟨hc⟩ ← Rule.checkIn check #t[ℕ, L (S Z) (.var 0), ℕ, ℕ, L (S (.var 3)) (.var 2)]
    (C.go (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
    (C.go (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) ℕ
  let ⟨hl⟩ ← Rule.checkIn check #t[ℕ, ℕ]
    (L (S (.var 0)) (.var 1)) (L (S (.var 0)) (.var 1)) .prop
  let ⟨hn⟩ ← Rule.checkIn check #t[ℕ] (R.step (.var 0)) (R.step (.var 0)) ℕ
  let ⟨hp⟩ ← Rule.checkIn check (C.context.snoc (L (.var 0) (.var 3)))
    (C.smaller (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
    (C.smaller (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
    (L (S (Sub (.var 3) (.var 0))) (.var 2))
  return ⟨by
    intro b hy k a q p hhy hq h ih
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.branch.nat i
    rule_have hπ := hp using hN b, hhy, hN k, hN a, hq, h
    rule_have l := hl using hs a b, hN k
    rule_have c := hc using hN b, hhy, hN k, hs a b, hπ
    have r := c.trans (ih _ (.defeqDF l hπ))
    rule_have s := hn using r
    exact s⟩

def verifyLoop (check : Rule.Check E m)
    (hd : C.branch.Le C.le C.dec E) (hs : C.Subtract E) :
    m (PLift (C.Loop f E)) := do
  let ⟨hr⟩ ← C.recursiveStep R check hs
  let ⟨hu⟩ ← Rule.checkIn check C.context
    (C.go (.var 0) (.var 1) (S (.var 2)) (.var 3) (.var 4))
    (C.test (.var 0) (.var 3) (C.more R)
      (.lam (¬₀ (L (.var 0) (.var 3))) (R.base (.var 3)))) ℕ
  let ⟨ht⟩ ← Rule.checkIn check C.context (C.more R) (C.more R) (.forallE (L (.var 0) (.var 3)) ℕ)
  let ⟨he⟩ ← Rule.checkIn check #t[ℕ, ℕ] (C.done R) (C.done R)
    (.forallE (¬₀ (L (.var 0) (.var 1))) ℕ)
  let ⟨hb⟩ ← Rule.checkIn check (C.context.snoc (L (.var 0) (.var 3)))
    (.app (.lam (L (.var 0) (.var 3))
      (C.call R (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6))) (.var 5))
    (C.call R (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) ℕ
  let ⟨hz⟩ ← Rule.checkIn check #t[ℕ, ℕ, ¬₀ (L (.var 0) (.var 1))]
    (.app (.lam (¬₀ (L (.var 0) (.var 1))) (R.base (.var 1))) (.var 2)) (R.base (.var 1)) ℕ
  return ⟨by
    intro b hpos hy hhy k a ha q hq
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.branch.nat i
    induction k generalizing a q with
    | zero => omega
    | succ k ih =>
      rule_have u := hu using hN b, hhy, hN k, hN a, hq
      rule_have t := ht using hN b, hhy, hN k, hN a, hq
      rule_have e := he using hN b, hN a
      have ⟨p, h, d⟩ := hd b a _ _ t e
      by_cases hba : b ≤ a
      · simp only [hba, decide_true, Bool.cond_true] at h d
        rule_have β := hb using hN b, hhy, hN k, hN a, hq, h
        have s := hr b hy k a q p hhy hq h (ih (a - b) (by omega))
        rw [R.next a b hpos hba] at s
        exact u.trans (d.trans (β.trans s))
      · simp only [hba, decide_false, Bool.cond_false] at h d
        rule_have β := hz using hN b, hN a, h
        rw [R.stop a b (.inr (Nat.lt_of_not_le hba))] at β
        exact u.trans (d.trans β)⟩

abbrev start (x y h : Expr ζ 0 n) :=
  C.go y h (S x) x (.op₁ C.bound x)

abbrev positive : Expr ζ 0 2 :=
  .lam (L (S Z) (.var 1)) (C.start (.var 0) (.var 1) (.var 2))

abbrev nonpositive : Expr ζ 0 2 :=
  .lam (¬₀ (L (S Z) (.var 1))) (R.base (.var 0))

abbrev Correct (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) (op : Head ζ (.const .def 0))
    (g : Nat → Nat → Nat) :=
  ∀ a b, E[(#t[] : Ctx ζ 0 0 0)] ⊢
    .op₂ op (.natLit η a) (.natLit η b) ≡ .natLit η (g a b) : .nat η

def verify (check : Rule.Check E m)
    (hd : C.branch.Le C.le C.dec E) (hs : C.Subtract E) :
    m (PLift (Correct E C.branch.nat C.entry f)) := do
  let ⟨hr⟩ ← C.verifyLoop R check hd hs
  let ⟨hu⟩ ← Rule.checkIn check #t[ℕ, ℕ] (F (.var 0) (.var 1))
    (C.test (S Z) (.var 1) C.positive (C.nonpositive R)) ℕ
  let ⟨ht⟩ ← Rule.checkIn check #t[ℕ, ℕ] C.positive C.positive (.forallE (L (S Z) (.var 1)) ℕ)
  let ⟨he⟩ ← Rule.checkIn check #t[ℕ, ℕ] (C.nonpositive R) (C.nonpositive R)
    (.forallE (¬₀ (L (S Z) (.var 1))) ℕ)
  let ⟨hb⟩ ← Rule.checkIn check #t[ℕ, ℕ, L (S Z) (.var 1)]
    (.app (.lam (L (S Z) (.var 1)) (C.start (.var 0) (.var 1) (.var 3))) (.var 2))
    (C.start (.var 0) (.var 1) (.var 2)) ℕ
  let ⟨hl⟩ ← Rule.checkIn check #t[ℕ] (.op₁ C.bound (.var 0)) (.op₁ C.bound (.var 0))
    (L (S (.var 0)) (S (.var 0)))
  let ⟨hz⟩ ← Rule.checkIn check #t[ℕ, ℕ, ¬₀ (L (S Z) (.var 1))]
    (.app (.lam (¬₀ (L (S Z) (.var 1))) (R.base (.var 0))) (.var 2)) (R.base (.var 0)) ℕ
  return ⟨by
    intro a b
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.branch.nat i
    rule_have u := hu using hN a, hN b
    rule_have t := ht using hN a, hN b
    rule_have e := he using hN a, hN b
    have ⟨p, h, d⟩ := hd 1 b _ _ t e
    by_cases hpos : 1 ≤ b
    · simp only [hpos, decide_true, Bool.cond_true] at h d
      rule_have β := hb using hN a, hN b, h
      rule_have q := hl using hN a
      exact u.trans (d.trans (β.trans (hr b hpos p h (a + 1) a (Nat.lt_succ_self a) _ q)))
    · simp only [hpos, decide_false, Bool.cond_false] at h d
      rule_have β := hz using hN a, hN b, h
      rw [R.stop a b (.inl (by omega))] at β
      exact u.trans (d.trans β)⟩

@[local simp↓] theorem succ_rename {η : Head ζ (.inductive Nat.sig)}
    {k : Nat} (ρ : Ren n k) (e : Expr ζ 0 n) :
    (Expr.succ η e).rename ρ = Expr.succ η (e.rename ρ) := by simp [funext_iff]

attribute [-simp] Expr.natLit in
def verifyMod (check : Rule.Check E m) (op : Head ζ (.const .def 0))
    (hd : C.branch.Le C.le C.dec E) (hs : C.Subtract E) :
    m (PLift (Correct E C.branch.nat op Nat.mod)) := do
  let ⟨hr⟩ ← C.verify (remainder C.branch.nat) check hd hs
  let ⟨hz⟩ ← Rule.checkIn check #t[ℕ] (.op₂ op Z (.var 0)) Z ℕ
  let ⟨hu⟩ ← Rule.checkIn check #t[ℕ, ℕ] (.op₂ op (S (.var 0)) (.var 1))
    (C.test (.var 1) (S (.var 0))
      (.lam (L (.var 1) (S (.var 0))) (F (S (.var 0)) (.var 1)))
      (.lam (¬₀ (L (.var 1) (S (.var 0)))) (S (.var 0)))) ℕ
  let ⟨ht⟩ ← Rule.checkIn check #t[ℕ, ℕ]
    (.lam (L (.var 1) (.var 0)) (F (.var 0) (.var 1)))
    (.lam (L (.var 1) (.var 0)) (F (.var 0) (.var 1))) (.forallE (L (.var 1) (.var 0)) ℕ)
  let ⟨he⟩ ← Rule.checkIn check #t[ℕ, ℕ]
    (.lam (¬₀ (L (.var 1) (.var 0))) (.var 0))
    (.lam (¬₀ (L (.var 1) (.var 0))) (.var 0)) (.forallE (¬₀ (L (.var 1) (.var 0))) ℕ)
  let ⟨hb⟩ ← Rule.checkIn check #t[ℕ, ℕ, L (.var 1) (.var 0)]
    (.app (.lam (L (.var 1) (.var 0)) (F (.var 0) (.var 1))) (.var 2)) (F (.var 0) (.var 1)) ℕ
  let ⟨hl⟩ ← Rule.checkIn check #t[ℕ, ℕ, ¬₀ (L (.var 1) (.var 0))]
    (.app (.lam (¬₀ (L (.var 1) (.var 0))) (.var 0)) (.var 2)) (.var 0) ℕ
  return ⟨by
    intro a b
    have hN (i : Nat) := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.branch.nat i
    cases a with
    | zero =>
      rule_have h := hz using hN b
      rw [show Nat.mod 0 b = 0 from Nat.zero_mod b]
      exact h
    | succ a =>
      rule_have u := hu using hN a, hN b
      rule_have t := ht using hN (a + 1), hN b
      rule_have e := he using hN (a + 1), hN b
      have ⟨p, h, d⟩ := hd b (a + 1) _ _ t e
      by_cases hle : b ≤ a + 1
      · simp only [hle, decide_true, Bool.cond_true] at h d
        rule_have β := hb using hN (a + 1), hN b, h
        exact u.trans (d.trans (β.trans (hr (a + 1) b)))
      · simp only [hle, decide_false, Bool.cond_false] at h d
        rule_have β := hl using hN (a + 1), hN b, h
        rw [show Nat.mod (a + 1) b = a + 1 from Nat.mod_eq_of_lt (Nat.lt_of_not_le hle)]
        exact u.trans (d.trans β)⟩

end Division

end Metalean.Checker.Acceleration.Nat
