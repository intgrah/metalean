/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Safe.Infer
public import Metalean.Typing.Map

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean.Checker.Safe

open Acceleration

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ n : Nat}
  {η : Head ζ (.inductive Nat.sig)} {β : Head ζ (.inductive Bool.sig)}
  {op : Head ζ (.const .def 0)}

local notation "ℕ" => Expr.nat η
local notation "𝔹" => Expr.bool β
local notation "N" => Expr.natLit η
local notation "S" => Expr.succ η
local notation "Z" => Expr.zero η
local notation "F" => Expr.op₂ op

variable {m : Nat} (σ : Subst ζ ℓ m n)

@[local simp↓] theorem nat_subst : (Expr.nat η).subst σ = .nat η := by simp [funext_iff]
@[local simp↓] theorem bool_subst : (𝔹).subst σ = 𝔹 := by simp [funext_iff]
@[local simp↓] theorem true_subst : (Expr.boolTrue β).subst σ = .boolTrue β := by simp [funext_iff]
@[local simp↓] theorem false_subst : (Expr.boolFalse β).subst σ = .boolFalse β := by simp [funext_iff]
@[local simp↓] theorem zero_subst : (Z).subst σ = Z := by simp [funext_iff]
@[local simp↓] theorem succ_subst (e : Expr ζ ℓ m) : (S e).subst σ = S (e.subst σ) := by
  simp [funext_iff]

structure Binary (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) {α : Type} (t : Expr ζ 0 0)
    (lit : α → Expr ζ 0 0) where
  fn : Head ζ (.const .def 0)
  eval : Nat → Nat → α
  correct : ∀ a b, E[#t[]] ⊢ Expr.op₂ fn (.natLit η a) (.natLit η b) ≡ lit (eval a b) : t

def checkRule {k : Nat} (hE : EnvWF E) {Γ : Ctx ζ 0 0 k} (hΓ : E[Γ] ⊢ ok)
    (x y t : Expr ζ 0 k) : Option (PLift (Rule E Γ x y t)) := do
  let .isTrue h := decideDefeq hE hΓ x y t | none
  pure ⟨⟨hΓ, h⟩⟩

theorem succ_congr {Γ : Ctx ζ ℓ 0 n} {x y : Expr ζ ℓ n}
    (h : E[Γ] ⊢ x ≡ y : ℕ) : E[Γ] ⊢ S x ≡ S y : ℕ := by
  have hr : ((E.get η).block.ctors 0 1).recursive 0 = .leaf ![] := by
    cases ((E.get η).block.ctors 0 1).recursive 0 with
    | leaf is => rw [Matrix.empty_eq is]
  typing

inductive Operation where
  | add
  | sub
  | mul
  | pow
deriving DecidableEq

def Operation.eval : Operation → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .pow => Nat.pow

structure Arithmetic (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) extends
    Binary E η (Expr.nat η) (Expr.natLit η) where
  kind : Operation
  spec : eval = kind.eval
  scope : Sigs
  pre : Sigs.Prefix scope ζ
  base : Expr scope 0 1
  next : Expr scope 0 2
  zero : E[#t[.nat η]] ⊢ Expr.op₂ fn (.var 0) (.zero η) ≡ base.map pre : .nat η
  succ : E[#t[.nat η, .nat η]] ⊢ Expr.op₂ fn (.var 0) (.succ η (.var 1)) ≡ next.map pre : .nat η

def Arithmetic.ofRules (o : Binary E η ℕ N) (kind : Operation) (spec : o.eval = kind.eval)
    {base : Expr ζ 0 1} {next : Expr ζ 0 2}
    (hz : E[#t[ℕ]] ⊢ Expr.op₂ o.fn (.var 0) Z ≡ base : ℕ)
    (hs : E[#t[ℕ, ℕ]] ⊢ Expr.op₂ o.fn (.var 0) (S (.var 1)) ≡ next : ℕ) :
    Arithmetic E η :=
  ⟨o, kind, spec, ζ, .refl, base, next, by simpa using hz, by simpa using hs⟩

variable (η β op)

def verifyAdd (hE : EnvWF E) : Option (Arithmetic E η) := do
  have hn : ∀ {n} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ℕ typ :=
    fun {_ _} => (Expr.natLit_typed η 0).regular
  let ⟨hz⟩ ← checkRule hE (.snoc .nil hn) (F (.var 0) Z) (.var 0) ℕ
  let ⟨hs⟩ ← checkRule hE (.snoc (.snoc .nil hn) hn)
    (F (.var 0) (S (.var 1))) (S (F (.var 0) (.var 1))) ℕ
  pure (.ofRules ⟨op, Nat.add, by
    intro a b
    have ha : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N a : ℕ := Expr.natLit_typed η a
    induction b with
    | zero =>
      rule_have h := hz using ha
      exact h
    | succ b ih =>
      have hb : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N b : ℕ := Expr.natLit_typed η b
      rule_have h := hs using ha, hb
      exact h.trans (succ_congr ih)⟩ .add rfl hz.defeq hs.defeq)

def verifyIter (hE : EnvWF E) (o : Arithmetic E η) (kind : Operation) (base : Nat)
    (hz : ∀ a, kind.eval a 0 = base)
    (hs : ∀ a b, kind.eval a (b + 1) = o.eval (kind.eval a b) a) :
    Option (Arithmetic E η) := do
  have hn : ∀ {n} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ℕ typ :=
    fun {_ _} => (Expr.natLit_typed η 0).regular
  let ⟨h₀⟩ ← checkRule hE (.snoc .nil hn) (F (.var 0) Z) (N base) ℕ
  let ctx : E[#t[ℕ, ℕ]] ⊢ ok := .snoc (.snoc .nil hn) hn
  let g := Expr.op₂ o.fn (.var 0) (.var 1) (ℓ := 0) (n := 2)
  let ⟨hc⟩ ← checkRule hE ctx g g ℕ
  let ⟨h₁⟩ ← checkRule hE ctx (F (.var 0) (S (.var 1)))
    (.op₂ o.fn (F (.var 0) (.var 1)) (.var 0)) ℕ
  pure (.ofRules ⟨op, kind.eval, by
    intro a b
    have hN (k : Nat) : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N k : ℕ := Expr.natLit_typed η k
    induction b with
    | zero =>
      rule_have h := h₀ using hN a
      rw [hz]
      exact h
    | succ b ih =>
      rule_have h := h₁ using hN a, hN b
      unfold g at hc
      rule_have hc' := hc using ih, hN a
      rw [hs]
      exact h.trans (hc'.trans (o.correct _ _))⟩ kind rfl h₀.defeq h₁.defeq)

def verifyMul (hE : EnvWF E) (o : Arithmetic E η) : Option (Arithmetic E η) := do
  let ⟨h⟩ ← guardProof (o.kind = .add)
  verifyIter η op hE o .mul 0 (fun _ => rfl) (fun _ _ => by rw [o.spec, h]; rfl)

def verifyPow (hE : EnvWF E) (o : Arithmetic E η) : Option (Arithmetic E η) := do
  let ⟨h⟩ ← guardProof (o.kind = .mul)
  verifyIter η op hE o .pow 1 (fun _ => rfl) (fun _ _ => by rw [o.spec, h]; rfl)

def verifySub (hE : EnvWF E) (pred : Head ζ (.const .def 0)) :
    Option (Arithmetic E η) := do
  have hn : ∀ {n} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ℕ typ :=
    fun {_ _} => (Expr.natLit_typed η 0).regular
  let ⟨hz⟩ ← checkRule hE (.snoc .nil hn) (F (.var 0) Z) (.var 0) ℕ
  let ⟨hs⟩ ← checkRule hE (.snoc (.snoc .nil hn) hn)
    (F (.var 0) (S (.var 1))) (.op₁ pred (F (.var 0) (.var 1))) ℕ
  let ⟨hc⟩ ← checkRule hE (.snoc .nil hn) (.op₁ pred (.var 0)) (.op₁ pred (.var 0)) ℕ
  let ⟨h₀⟩ ← checkRule hE .nil (.op₁ pred Z) Z ℕ
  let ⟨h₁⟩ ← checkRule hE (.snoc .nil hn) (.op₁ pred (S (.var 0))) (.var 0) ℕ
  pure (.ofRules ⟨op, Nat.sub, by
    intro a b
    have hN (k : Nat) : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N k : ℕ := Expr.natLit_typed η k
    have hp (k : Nat) : E[(#t[] : Ctx ζ 0 0 0)] ⊢ Expr.op₁ pred (N k) ≡ N k.pred : ℕ := by
      cases k with
      | zero => exact h₀.defeq
      | succ k =>
        rule_have h := h₁ using hN k
        exact h
    induction b with
    | zero =>
      rule_have h := hz using hN a
      exact h
    | succ b ih =>
      rule_have h := hs using hN a, hN b
      rule_have h' := hc using ih
      exact h.trans (h'.trans (hp _))⟩ .sub rfl hz.defeq hs.defeq)

def verifyBle (hE : EnvWF E) : Option (Binary E η 𝔹 (Expr.boolLit β)) := do
  have hn : ∀ {n} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ℕ typ :=
    fun {_ _} => (Expr.natLit_typed η 0).regular
  let ⟨hz⟩ ← checkRule hE (.snoc .nil hn) (F Z (.var 0)) (.boolTrue β) 𝔹
  let ⟨hf⟩ ← checkRule hE (.snoc .nil hn) (F (S (.var 0)) Z) (.boolFalse β) 𝔹
  let ⟨hs⟩ ← checkRule hE (.snoc (.snoc .nil hn) hn)
    (F (S (.var 0)) (S (.var 1))) (F (.var 0) (.var 1)) 𝔹
  pure ⟨op, Nat.ble, by
    intro a b
    have hN (k : Nat) : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N k : ℕ := Expr.natLit_typed η k
    induction a generalizing b with
    | zero =>
      rule_have h := hz using hN b
      exact h
    | succ a ih =>
      cases b with
      | zero =>
        rule_have h := hf using hN a
        exact h
      | succ b =>
        rule_have h := hs using hN a, hN b
        exact h.trans (ih b)⟩

def verifyBeq (hE : EnvWF E) : Option (Binary E η 𝔹 (Expr.boolLit β)) := do
  have hn : ∀ {n} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ℕ typ :=
    fun {_ _} => (Expr.natLit_typed η 0).regular
  let ⟨hz⟩ ← checkRule hE .nil (F Z Z) (.boolTrue β) 𝔹
  let ⟨hl⟩ ← checkRule hE (.snoc .nil hn) (F Z (S (.var 0))) (.boolFalse β) 𝔹
  let ⟨hr⟩ ← checkRule hE (.snoc .nil hn) (F (S (.var 0)) Z) (.boolFalse β) 𝔹
  let ⟨hs⟩ ← checkRule hE (.snoc (.snoc .nil hn) hn)
    (F (S (.var 0)) (S (.var 1))) (F (.var 0) (.var 1)) 𝔹
  pure ⟨op, Nat.beq, by
    intro a b
    have hN (k : Nat) : E[(#t[] : Ctx ζ 0 0 0)] ⊢ N k : ℕ := Expr.natLit_typed η k
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact hz.defeq
      | succ b =>
        rule_have h := hl using hN b
        exact h
    | succ a ih =>
      cases b with
      | zero =>
        rule_have h := hr using hN a
        exact h
      | succ b =>
        rule_have h := hs using hN a, hN b
        exact h.trans (ih b)⟩

end Metalean.Checker.Safe
