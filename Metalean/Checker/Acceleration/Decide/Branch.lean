/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Decide.Nat
public import Metalean.Checker.Acceleration.Nat.Arithmetic

@[expose] public section

namespace Metalean.Checker.Acceleration

variable {ζ : Sigs} {E : Env ζ} {m : Type → Type} [Monad m] [∀ α, OrElse (m α)]

def Rule.checkContext (check : Rule.Check E m) {n : Nat} :
    (Γ : Ctx ζ 0 0 n) → m (PLift (E[Γ] ⊢ ok))
  | .nil => pure ⟨.nil⟩
  | .snoc Γ A => do
    let ⟨hΓ⟩ ← checkContext check Γ
    let atLevel (u : Level 0) : m (PLift (E[Γ.snoc A] ⊢ ok)) := do
      let ⟨h⟩ ← check hΓ A A (.sort u)
      return ⟨hΓ.snoc ⟨u, h.defeq⟩⟩
    atLevel (.succ .zero) <|> atLevel .zero

def Rule.checkIn (check : Rule.Check E m) {n : Nat} (Γ : Ctx ζ 0 0 n) (x y t : Expr ζ 0 n) :
    m (PLift (Rule E Γ x y t)) := do
  let ⟨hΓ⟩ ← checkContext check Γ
  check hΓ x y t

namespace Decide

protected abbrev decisionSig : IndSig where
  nlevels := 0
  nparams := 1
  nnestables := 0
  arity := ![]
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ⟨2, 0⟩
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _ _ := ![]

structure Branch (ζ : Sigs) where
  nat : Head ζ (.inductive Nat.sig)
  bool : Head ζ (.inductive Bool.sig)
  empty : Head ζ (.inductive False.sig)
  decision : Head ζ (.inductive Decide.decisionSig)
  dite : Head ζ (.const .def 1)
  reflects : Head ζ (.const .def 0)
  evidence : Head ζ (.const .opaque 0)

namespace Branch

variable (C : Branch ζ) {n : Nat}

abbrev intro (p b r : Expr ζ 0 n) : Expr ζ 0 n :=
  .ctor C.decision 0 0 ![] ![p] nofun ![b, r] ![]

abbrev select (p b r t e : Expr ζ 0 n) : Expr ζ 0 n :=
  .dite C.dite (.nat C.nat) p (C.intro p b r) t e

local notation "ℕ" => Expr.nat C.nat
local notation "𝔹" => Expr.bool C.bool
local notation "¬₀" => Expr.not C.empty
local notation "R" => Expr.op₂ C.reflects
local notation "P" => Expr.var 0

attribute [local simp↓] Nat.nat_subst Nat.bool_subst Nat.boolLit_subst

@[local simp↓] theorem false_subst {k : Nat} (σ : Subst ζ 0 n k) :
    (Expr.false C.empty).subst σ = Expr.false C.empty := by simp [Expr.false, funext_iff]

@[local simp↓] theorem not_subst {k : Nat} (σ : Subst ζ 0 n k) (p : Expr ζ 0 n) :
    (¬₀ p).subst σ = ¬₀ (p.subst σ) := by simp [Expr.not, Expr.false]

@[local simp↓] theorem select_subst {k : Nat} (σ : Subst ζ 0 n k) (p b r t e : Expr ζ 0 n) :
    (C.select p b r t e).subst σ =
      C.select (p.subst σ) (b.subst σ) (r.subst σ) (t.subst σ) (e.subst σ) := by
  simp [select, intro, Expr.dite, Expr.appList, funext_iff, Fin.forall_fin_succ]

abbrev branches (Γ : Ctx ζ 0 0 (n + 1)) :=
  (Γ.snoc (.forallE P ℕ)).snoc (.forallE (¬₀ P) ℕ)

def literal (check : Rule.Check E m) (v : Bool) :
    m (PLift (∀ p r t e : Expr ζ 0 0,
      E[#t[]] ⊢ p : .prop →
      E[#t[]] ⊢ r : R (.boolLit C.bool v) p →
      E[#t[]] ⊢ t : .forallE p ℕ →
      E[#t[]] ⊢ e : .forallE (¬₀ p) ℕ →
      E[#t[]] ⊢ r : cond v p (¬₀ p) ∧
      E[#t[]] ⊢ C.select p (.boolLit C.bool v) r t e ≡ .app (cond v t e) r : ℕ)) := do
  let ⟨hr⟩ ← Rule.checkIn check #t[.prop] (R (.boolLit C.bool v) P) (cond v P (¬₀ P)) .prop
  let ⟨hc⟩ ← Rule.checkIn check (C.branches #t[.prop, R (.boolLit C.bool v) P])
    (C.select P (.boolLit C.bool v) (.var 1) (.var 2) (.var 3))
    (.app (cond v (.var 2) (.var 3)) (.var 1)) ℕ
  return ⟨by
    intro p r t e hp hw ht he
    cases v <;>
      rule_have h := hr using hp <;>
      rule_have h' := hc using hp, hw, ht, he <;>
      exact ⟨.defeqDF h hw, h'⟩⟩

def verify (check : Rule.Check E m) :
    m (PLift (∀ (p d b r : Expr ζ 0 0) (v : Bool),
      E[#t[]] ⊢ p : .prop →
      E[#t[]] ⊢ b ≡ .boolLit C.bool v : 𝔹 →
      E[#t[]] ⊢ r : R b p →
      (∀ t e, E[#t[]] ⊢ t : .forallE p ℕ → E[#t[]] ⊢ e : .forallE (¬₀ p) ℕ →
        E[#t[]] ⊢ Expr.dite C.dite ℕ p d t e ≡ C.select p b r t e : ℕ) →
      Reduces E C.nat C.dite C.empty p d v)) := do
  let ⟨hl⟩ ← C.literal check false
  let ⟨hr⟩ ← C.literal check true
  let ⟨hf⟩ ← Rule.checkIn check #t[.prop, 𝔹] (R (.var 1) P) (R (.var 1) P) .prop
  let z := C.select (n := 5) P (.var 1) (.var 2) (.var 3) (.var 4)
  let ⟨hc⟩ ← Rule.checkIn check (C.branches #t[.prop, 𝔹, R (.var 1) P]) z z ℕ
  return ⟨by
    intro p d b r v hp hb hw hd t e ht he
    dsimp only [z] at hc
    rule_have h := hf using hp, hb
    rule_have h' := hc using hp, hb, hw, ht, he
    have hv := (hd t e ht he).trans h'
    have hw' := Defeq.defeqDF h hw
    cases v with
    | false =>
      have ⟨ha, hu⟩ := hl p r t e hp hw' ht he
      exact ⟨r, ha, hv.trans hu⟩
    | true =>
      have ⟨ha, hu⟩ := hr p r t e hp hw' ht he
      exact ⟨r, ha, hv.trans hu⟩⟩

variable (le : Head ζ (.inductive Nat.le.sig))

abbrev rel (x y : Expr ζ 0 n) : Expr ζ 0 n := .ind le 0 ![] ![x] nofun ![y]

@[local simp↓] theorem rel_subst {k : Nat} (σ : Subst ζ 0 n k) (x y : Expr ζ 0 n) :
    (rel le x y).subst σ = rel le (x.subst σ) (y.subst σ) := by
  simp [rel, funext_iff]

variable (dec test : Head ζ (.const .def 0))

abbrev Le (E : Env ζ) :=
  ∀ a b : Nat, Reduces E C.nat C.dite C.empty
    (rel le (.natLit C.nat a) (.natLit C.nat b))
    (.op₂ dec (.natLit C.nat a) (.natLit C.nat b)) (decide (a ≤ b))

def verifyLe (check : Rule.Check E m)
    (htest : ∀ a b : Nat, E[(#t[] : Ctx ζ 0 0 0)] ⊢
      .op₂ test (.natLit C.nat a) (.natLit C.nat b) ≡ .boolLit C.bool (Nat.ble a b) : 𝔹) :
    m (PLift (C.Le le dec E)) := do
  let ⟨hv⟩ ← C.verify check
  let p {k : Nat} := rel le (n := k + 2) (.var 0) (.var 1)
  let d {k : Nat} := Expr.op₂ dec (n := k + 2) (ℓ := 0) (.var 0) (.var 1)
  let b {k : Nat} := Expr.op₂ test (n := k + 2) (ℓ := 0) (.var 0) (.var 1)
  let r {k : Nat} := Expr.op₂ C.evidence (p (k := k)) (d (k := k))
  let ⟨hp⟩ ← Rule.checkIn check #t[ℕ, ℕ] p p .prop
  let ⟨hr⟩ ← Rule.checkIn check #t[ℕ, ℕ] r r (R b p)
  let ⟨hd⟩ ← Rule.checkIn check #t[ℕ, ℕ, .forallE p ℕ, .forallE (¬₀ p) ℕ]
    (.dite C.dite ℕ p d (.var 2) (.var 3)) (C.select p b r (.var 2) (.var 3)) ℕ
  return ⟨by
    intro a b'
    dsimp only [p, d, b, r] at hp hr hd
    have hx := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat a
    have hy := Expr.natLit_typed (E := E) (Γ := (#t[] : Ctx ζ 0 0 0)) C.nat b'
    rule_have h₁ := hp using hx, hy
    rule_have h₂ := hr using hx, hy
    have hb := htest a b'
    rw [show Nat.ble a b' = decide (a ≤ b') from Bool.eq_iff_iff.mpr (by simp)] at hb
    refine hv _ _ _ _ _ h₁ hb h₂ ?_
    intro t e ht he
    rule_have h₃ := hd using hx, hy, ht, he
    exact h₃⟩

end Branch

end Decide

end Metalean.Checker.Acceleration
