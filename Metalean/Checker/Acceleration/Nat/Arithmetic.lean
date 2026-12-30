/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Iteration
public import Metalean.Checker.Acceleration.Presentation
public import Metalean.Checker.Acceleration.Literal.Typing

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
  {η : Head ζ (.inductive Nat.sig)} {β : Head ζ (.inductive Bool.sig)}
  {op : Head ζ (.const .def 0)}

local notation "ℕ" => Expr.nat η
local notation "𝔹" => Expr.bool β
local notation "N" => Expr.natLit η
local notation "S" => Expr.succ η
local notation "Z" => Expr.zero η
local notation "F" => Expr.op₂ op

variable {m : Nat} (σ : Subst ζ ℓ m n)

@[local simp↓] theorem nat_map {ζ' : Sigs} (pre : ζ ≤ ζ') :
    (Expr.nat η : Expr ζ ℓ n).map pre = Expr.nat (η.map pre) := by simp [funext_iff]

@[local simp↓] theorem nat_subst : (Expr.nat η).subst σ = .nat η := by simp [funext_iff]
@[local simp↓] theorem bool_subst : (𝔹).subst σ = 𝔹 := by simp [funext_iff]
@[local simp↓] theorem boolLit_subst (b : Bool) :
    (Expr.boolLit β b).subst σ = .boolLit β b := by
  cases b <;> simp [Expr.boolLit, funext_iff]
@[local simp↓] theorem zero_subst : (Z).subst σ = Z := by simp [funext_iff]
@[local simp↓] theorem succ_subst (e : Expr ζ ℓ m) : (S e).subst σ = S (e.subst σ) := by
  simp [funext_iff]

@[local simp↓] theorem nat_inst (ls : Fin 0 → Level ℓ) :
    (Expr.nat η : Expr ζ 0 n){ls} = Expr.nat η := by simp [funext_iff]

@[local simp↓] theorem zero_inst (ls : Fin 0 → Level ℓ) :
    (Expr.zero η : Expr ζ 0 n){ls} = Expr.zero η := by simp [funext_iff]

@[local simp↓] theorem succ_inst (ls : Fin 0 → Level ℓ) (e : Expr ζ 0 n) :
    (Expr.succ η e){ls} = Expr.succ η e{ls} := by simp [funext_iff]

theorem succ_congr {Γ : Ctx ζ ℓ 0 n} {x y : Expr ζ ℓ n}
    (h : E[Γ] ⊢ x ≡ y : ℕ) : E[Γ] ⊢ S x ≡ S y : ℕ := by
  have hr : ((E.get η).block.ctors 0 1).positive 0 = .leaf ![] := by
    cases ((E.get η).block.ctors 0 1).positive 0 with
    | leaf is => rw [Matrix.empty_eq is]
  typing

structure Addition {ζ : Sigs} (E : Env ζ) (η : Head ζ (.inductive Nat.sig))
    (f : Head ζ (.const .def 0)) : Prop where
  zero : Rule E (#t[.nat η] : Ctx ζ 0 0 1)
    (Expr.op₂ f (.var 0) (.zero η)) (.var 0) (.nat η)
  succ : Rule E (#t[.nat η, .nat η] : Ctx ζ 0 0 2)
    (Expr.op₂ f (.var 0) (.succ η (.var 1)))
    (.succ η (Expr.op₂ f (.var 0) (.var 1))) (.nat η)

theorem Addition.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {η : Head ζ₁ (.inductive Nat.sig)} {f : Head ζ₁ (.const .def 0)}
    (h : Addition E₁ η f) (pre : Env.Prefix E₁ E₂) :
    Addition E₂ (η.map pre.sigs) (f.map pre.sigs) := by
  constructor
  · convert h.zero.map pre using 1 <;> simp [Expr.op₂, Expr.appList, funext_iff]
  convert h.succ.map pre using 1 <;> simp [Expr.op₂, Expr.appList, funext_iff]

section

variable {Γ : Ctx ζ ℓ 0 n} {x y : Expr ζ ℓ n}

theorem Addition.zero_eq (h : Addition E η op) (hx : E[Γ] ⊢ x : .nat η) :
    E[Γ] ⊢ Expr.op₂ op x (.zero η) ≡ x : .nat η := by
  have hz := h.zero.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at hz
  have he := hz.inst (Γ := Γ) (SubstEq.extend (e₁ := x) (e₂ := x)
    (by rw [nat_subst]; exact hx) (.nil (σ₁ := Fin.elim0) (σ₂ := Fin.elim0)))
  simpa [Expr.op₂, Expr.appList, Subst.extend, Fin.snoc] using he

theorem Addition.succ_eq (h : Addition E η op)
    (hx : E[Γ] ⊢ x : .nat η) (hy : E[Γ] ⊢ y : .nat η) :
    E[Γ] ⊢ Expr.op₂ op x (.succ η y) ≡ .succ η (Expr.op₂ op x y) : .nat η := by
  have hs := h.succ.instLevel (![] : Fin 0 → Level ℓ)
  simp [Expr.op₂, Expr.appList] at hs
  have he := hs.inst (Γ := Γ) (SubstEq.extend (e₁ := y) (e₂ := y)
    (by rw [nat_subst]; exact hy) (SubstEq.extend (e₁ := x) (e₂ := x)
      (by rw [nat_subst]; exact hx) (.nil (σ₁ := Fin.elim0) (σ₂ := Fin.elim0))))
  simpa [Expr.op₂, Expr.appList, Subst.extend, Fin.snoc] using he

theorem Addition.cancel (h : Addition E η op) (hx : E[Γ] ⊢ x : .nat η)
    (hy : E[Γ] ⊢ y : .nat η) {j : Nat}
    (he : E[Γ] ⊢ x ≡ Expr.op₂ op y (.natLit η j) : .nat η) (k : Nat) :
    E[Γ] ⊢ Expr.op₂ op x (.natLit η k) ≡ Expr.op₂ op y (.natLit η (j + k)) : .nat η := by
  induction k with
  | zero => exact (h.zero_eq hx).trans he
  | succ k ih =>
    exact (h.succ_eq hx (Expr.natLit_typed η k)).trans
      ((succ_congr ih).trans (h.succ_eq hy (Expr.natLit_typed η (j + k))).symm)

end

structure Arithmetic (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) where
  fn : Head ζ (.const .def 0)
  scope : Sigs
  pre : scope ≤ ζ
  base : Expr scope 0 1
  next : Expr scope 0 2
  zero : Rule E #t[.nat η] (Expr.op₂ fn (.var 0) (.zero η)) (base.map pre) (.nat η)
  succ : Rule E #t[.nat η, .nat η] (Expr.op₂ fn (.var 0) (.succ η (.var 1))) (next.map pre) (.nat η)

def Arithmetic.ofRules {base : Expr ζ 0 1} {next : Expr ζ 0 2}
    (hz : Rule E #t[ℕ] (F (.var 0) Z) base ℕ)
    (hs : Rule E #t[ℕ, ℕ] (F (.var 0) (S (.var 1))) next ℕ) :
    Arithmetic E η :=
  ⟨op, ζ, .refl, base, next, by simpa using hz, by simpa using hs⟩

theorem add_correct (hz : Rule E (#t[ℕ] : Ctx ζ 0 0 1) (F (.var 0) Z) (.var 0) ℕ)
    (hs : Rule E (#t[ℕ, ℕ] : Ctx ζ 0 0 2)
      (F (.var 0) (S (.var 1))) (S (F (.var 0) (.var 1))) ℕ) (a b : Nat) :
    E[(#t[] : Ctx ζ 0 0 0)] ⊢ F (N a) (N b) ≡ N (Nat.add a b) : ℕ := by
  have ha : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N a : ℕ := Expr.natLit_typed η a
  induction b with
  | zero =>
    rule_have h := hz using ha
    exact h
  | succ b ih =>
    have hb : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N b : ℕ := Expr.natLit_typed η b
    rule_have h := hs using ha, hb
    exact h.trans (succ_congr ih)

structure Language (P : Presentation 0) extends P.Syntax where
  head (w : P.Model) : Head (P.sigs w) (.inductive Nat.sig)
  nat {n : Nat} : P.Code (n := n) fun w => .nat (head w)
  zero {n : Nat} : P.Code (n := n) fun w => .zero (head w)
  succ {n : Nat} {x : (w : P.Model) → Expr (P.sigs w) 0 n} (a : P.Code x) :
    P.Code fun w => .succ (head w) (x w)
  lit {n : Nat} (k : Nat) : P.Code (n := n) fun w => .natLit (head w) k

structure Booleans (P : Presentation 0) where
  head (w : P.Model) : Head (P.sigs w) (.inductive Bool.sig)
  bool {n : Nat} : P.Code (n := n) fun w => .bool (head w)
  lit {n : Nat} (b : Bool) : P.Code (n := n) fun w => .boolLit (head w) b

variable {P : Presentation 0} (L : Language P) (B : Booleans P) (f : P.Definition)
  {m : Type → Type*} [Monad m] (check : P.Check m)

def Language.call {n : Nat} {x y : (w : P.Model) → Expr (P.sigs w) 0 n}
    (a : P.Code x) (b : P.Code y) : P.Code fun w => .op₂ (f.head w) (x w) (y w) :=
  L.app (L.app f.code a) b

def Language.one := L.snoc L.nil L.nat

def Language.two := L.snoc L.one L.nat

theorem Language.oneWF (w : P.Model) :
    (P.env w)[(#t[.nat (L.head w)] : Ctx _ 0 0 1)] ⊢ ok :=
  .snoc .nil (Expr.natLit_typed (L.head w) 0).regular

theorem Language.twoWF (w : P.Model) :
    (P.env w)[(#t[.nat (L.head w), .nat (L.head w)] : Ctx _ 0 0 2)] ⊢ ok :=
  .snoc (L.oneWF w) (Expr.natLit_typed (L.head w) 0).regular

abbrev Implements (g : Nat → Nat → Nat) :=
  ∀ (w : P.Model) (a b : Nat), (P.env w)[(#t[] : Ctx _ 0 0 0)] ⊢
    Expr.op₂ (f.head w) (.natLit (L.head w) a) (.natLit (L.head w) b) ≡
    .natLit (L.head w) (g a b) : .nat (L.head w)

structure Verified (g : Nat → Nat → Nat) where
  rules (w : P.Model) : Arithmetic (P.env w) (L.head w)
  head : ∀ w, (rules w).fn = f.head w
  correct : Implements L f g

abbrev VerifiedTest (g : Nat → Nat → Bool) :=
  PLift (∀ (w : P.Model) (a b : Nat), (P.env w)[(#t[] : Ctx _ 0 0 0)] ⊢
    Expr.op₂ (f.head w) (.natLit (L.head w) a) (.natLit (L.head w) b) ≡
    .boolLit (B.head w) (g a b) : .bool (B.head w))

def verifyAdd : m (Verified L f Nat.add) := do
  let ⟨hz⟩ ← check L.one L.oneWF (L.call f (L.var 0) L.zero) (L.var 0) L.nat
  let ⟨hs⟩ ← check L.two L.twoWF (L.call f (L.var 0) (L.succ (L.var 1)))
    (L.succ (L.call f (L.var 0) (L.var 1))) L.nat
  pure ⟨fun w => .ofRules (hz w) (hs w), fun _ => rfl, fun w => add_correct (hz w) (hs w)⟩

def verifyIter (d : P.Definition) {g : Nat → Nat → Nat} (hd : Implements L d g)
    (eval : Nat → Nat → Nat) (base : Nat) (hz : ∀ a, eval a 0 = base)
    (hs : ∀ a b, eval a (b + 1) = g (eval a b) a) :
    m (Verified L f eval) := do
  let ⟨h₀⟩ ← check L.one L.oneWF (L.call f (L.var 0) L.zero) (L.lit base) L.nat
  let z := L.call d (L.var (0 : Fin 2)) (L.var 1)
  let ⟨hc⟩ ← check L.two L.twoWF z z L.nat
  let ⟨h₁⟩ ← check L.two L.twoWF (L.call f (L.var 0) (L.succ (L.var 1)))
    (L.call d (L.call f (L.var 0) (L.var 1)) (L.var 0)) L.nat
  pure ⟨fun w => .ofRules (h₀ w) (h₁ w), fun _ => rfl, by
    intro w a b
    have hN (k : Nat) := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
    induction b with
    | zero =>
      rule_have h := h₀ w using hN a
      rw [hz]
      exact h
    | succ b ih =>
      rule_have h := h₁ w using hN a, hN b
      rule_have hc' := hc w using ih, hN a
      rw [hs]
      exact h.trans (hc'.trans (hd w _ _))⟩

def verifyMul (d : P.Definition) (h : Implements L d Nat.add) : m (Verified L f Nat.mul) :=
  verifyIter L f check d h Nat.mul 0 (fun _ => rfl) (fun _ _ => rfl)

def verifyPow (d : P.Definition) (h : Implements L d Nat.mul) : m (Verified L f Nat.pow) :=
  verifyIter L f check d h Nat.pow 1 (fun _ => rfl) (fun _ _ => rfl)

def verifyShiftLeft (d : P.Definition) (hd : Implements L d Nat.mul) :
    m (Verified L f Nat.shiftLeft) := do
  let ⟨hz⟩ ← check L.one L.oneWF (L.call f (L.var 0) L.zero) (L.var 0) L.nat
  let ⟨hs⟩ ← check L.two L.twoWF (L.call f (L.var 0) (L.succ (L.var 1)))
    (L.call f (L.call d (L.lit 2) (L.var 0)) (L.var 1)) L.nat
  let z := L.call f (L.var (0 : Fin 2)) (L.var 1)
  let ⟨hc⟩ ← check L.two L.twoWF z z L.nat
  pure ⟨fun w => .ofRules (hz w) (hs w), fun _ => rfl, by
    intro w a b
    have hN (k : Nat) := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
    induction b generalizing a with
    | zero =>
      rule_have h := hz w using hN a
      exact h
    | succ b ih =>
      rule_have h := hs w using hN a, hN b
      rule_have h' := hc w using hd w 2 a, hN b
      exact h.trans (h'.trans (ih (2 * a)))⟩

abbrev Computes (w : P.Model) (a b y : Nat) :=
  (P.env w)[(#t[] : Ctx _ 0 0 0)] ⊢
    Expr.op₂ (f.head w) (.natLit (L.head w) a) (.natLit (L.head w) b) ≡
    .natLit (L.head w) y : .nat (L.head w)

structure Iteration (R : Nat → Nat → Prop) where
  rules (w : P.Model) : Arithmetic (P.env w) (L.head w)
  head : ∀ w, (rules w).fn = f.head w
  correct : ∀ w a b y, Steps R b a y → Computes L f w a b y

def verifyIteration (d : P.Definition) (k : Nat) {R : Nat → Nat → Prop}
    (hd : ∀ w x y, R x y → Computes L d w x k y) :
    m (Iteration L f R) := do
  let ⟨hz⟩ ← check L.one L.oneWF (L.call f (L.var 0) L.zero) (L.var 0) L.nat
  let ⟨hs⟩ ← check L.two L.twoWF (L.call f (L.var 0) (L.succ (L.var 1)))
    (L.call d (L.call f (L.var 0) (L.var 1)) (L.lit k)) L.nat
  let z := L.call d (L.var (0 : Fin 2)) (L.var 1)
  let ⟨hc⟩ ← check L.two L.twoWF z z L.nat
  pure ⟨fun w => .ofRules (hz w) (hs w), fun _ => rfl, by
    intro w a b y hy
    have hN (k : Nat) := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
    rule_have h₀ := hz w using hN a
    have step (i x y : Nat) (ih : Computes L f w a i x) (hr : R x y) :
        Computes L f w a (i + 1) y := by
      rule_have h := hs w using hN a, hN i
      rule_have h' := hc w using ih, hN k
      exact h.trans (h'.trans (hd w x y hr))
    simpa using hy.advance step (i := 0) h₀⟩

def verifyShiftRight (d : P.Definition) (hd : Implements L d Nat.div) :
    m (Verified L f Nat.shiftRight) := do
  let h ← verifyIteration L f check d 2 (R := fun x y => x / 2 = y)
    fun w x _ he => he ▸ hd w x 2
  pure ⟨h.rules, h.head, fun w a b =>
    h.correct w a b _ (Steps.ofRec (Nat.shiftRight a) (fun _ => rfl) b)⟩

abbrev Unary (g : Nat → Nat) :=
  ∀ (w : P.Model) (a : Nat), (P.env w)[(#t[] : Ctx _ 0 0 0)] ⊢
    Expr.op₁ (f.head w) (.natLit (L.head w) a) ≡ .natLit (L.head w) (g a) : .nat (L.head w)

def verifyPred : m (PLift (Unary L f Nat.pred)) := do
  let ⟨h₀⟩ ← check L.nil (fun _ => .nil) (L.app f.code L.zero) L.zero L.nat
  let ⟨h₁⟩ ← check L.one L.oneWF (L.app f.code (L.succ (L.var 0))) (L.var 0) L.nat
  pure ⟨by
    intro w k
    cases k with
    | zero => exact (h₀ w).defeq
    | succ k =>
      have hk := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
      rule_have h := h₁ w using hk
      exact h⟩

def verifySub (d : P.Definition) (hp : Unary L d Nat.pred) : m (Verified L f Nat.sub) := do
  let ⟨hz⟩ ← check L.one L.oneWF (L.call f (L.var 0) L.zero) (L.var 0) L.nat
  let ⟨hs⟩ ← check L.two L.twoWF (L.call f (L.var 0) (L.succ (L.var 1)))
    (L.app d.code (L.call f (L.var 0) (L.var 1))) L.nat
  let z := L.app d.code (L.var (0 : Fin 1))
  let ⟨hc⟩ ← check L.one L.oneWF z z L.nat
  pure ⟨fun w => .ofRules (hz w) (hs w), fun _ => rfl, by
    intro w a b
    have hN (k : Nat) := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
    induction b with
    | zero =>
      rule_have h := hz w using hN a
      exact h
    | succ b ih =>
      rule_have h := hs w using hN a, hN b
      rule_have h' := hc w using ih
      exact h.trans (h'.trans (hp w _))⟩

def verifyBle : m (VerifiedTest L B f Nat.ble) := do
  let ⟨hz⟩ ← check L.one L.oneWF (L.call f L.zero (L.var 0)) (B.lit true) B.bool
  let ⟨hf⟩ ← check L.one L.oneWF (L.call f (L.succ (L.var 0)) L.zero) (B.lit false) B.bool
  let ⟨hs⟩ ← check L.two L.twoWF (L.call f (L.succ (L.var 0)) (L.succ (L.var 1)))
    (L.call f (L.var 0) (L.var 1)) B.bool
  pure ⟨by
    intro w a b
    have hN (k : Nat) := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
    induction a generalizing b with
    | zero =>
      rule_have h := hz w using hN b
      exact h
    | succ a ih =>
      cases b with
      | zero =>
        rule_have h := hf w using hN a
        exact h
      | succ b =>
        rule_have h := hs w using hN a, hN b
        exact h.trans (ih b)⟩

def verifyBeq : m (VerifiedTest L B f Nat.beq) := do
  let ⟨hz⟩ ← check L.nil (fun _ => .nil) (L.call f L.zero L.zero) (B.lit true) B.bool
  let ⟨hl⟩ ← check L.one L.oneWF (L.call f L.zero (L.succ (L.var 0))) (B.lit false) B.bool
  let ⟨hr⟩ ← check L.one L.oneWF (L.call f (L.succ (L.var 0)) L.zero) (B.lit false) B.bool
  let ⟨hs⟩ ← check L.two L.twoWF (L.call f (L.succ (L.var 0)) (L.succ (L.var 1)))
    (L.call f (L.var 0) (L.var 1)) B.bool
  pure ⟨by
    intro w a b
    have hN (k : Nat) := Expr.natLit_typed (E := P.env w) (Γ := (#t[] : Ctx _ 0 0 0)) (L.head w) k
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact (hz w).defeq
      | succ b =>
        rule_have h := hl w using hN b
        exact h
    | succ a ih =>
      cases b with
      | zero =>
        rule_have h := hr w using hN a
        exact h
      | succ b =>
        rule_have h := hs w using hN a, hN b
        exact h.trans (ih b)⟩

end Metalean.Checker.Acceleration.Nat
