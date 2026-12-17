/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Mathlib.Logic.Equiv.Defs

@[expose] public section

universe u v

inductive Tele (T : Nat → Type u) : Nat → Nat → Type u
  | nil {a} : Tele T a a
  | snoc {a b} : Tele T a b → T b → Tele T a (b + 1)

syntax "#t[" term,* "]" : term

macro_rules
  | `(#t[$elements,*]) => do
    let mut result ← `(Tele.nil)
    for element in elements.getElems do
      result ← `(($result).snoc $element)
    pure result

namespace Tele

variable {T : Nat → Type u} {S : Nat → Type v}

instance instDecidableEq [∀ i, DecidableEq (T i)] {a b : Nat} : DecidableEq (Tele T a b) := by
  intro Δ₁ Δ₂
  cases Δ₁ <;> cases Δ₂
  case nil.nil => exact isTrue rfl
  case nil.snoc | snoc.nil => exact isFalse nofun
  case snoc.snoc Δ₁ t₁ Δ₂ t₂ =>
    letI := instDecidableEq Δ₁ Δ₂
    exact decidable_of_iff (Δ₁ = Δ₂ ∧ t₁ = t₂) (by simp)

def map {a b} (f : {d : Nat} → Tele T a d → T d → S d) : Tele T a b → Tele S a b
  | nil => nil
  | snoc Δ A => snoc (map f Δ) (f Δ A)

@[simp] theorem map_nil {a} (f : {d : Nat} → Tele T a d → T d → S d) :
    map f nil = nil :=
  rfl

@[simp] theorem map_snoc {a b} (f : {d : Nat} → Tele T a d → T d → S d)
    (Δ : Tele T a b) (A : T b) : map f (Δ.snoc A) = (map f Δ).snoc (f Δ A) :=
  rfl

def foldr {a b} (f : {d : Nat} → T d → S (d + 1) → S d) (s : S b) : Tele T a b → S a
  | nil => s
  | snoc Δ A => foldr f (f A s) Δ

@[simp] theorem foldr_nil {a} (f : {d : Nat} → T d → S (d + 1) → S d)
    (s : S a) : foldr f s nil = s :=
  rfl

@[simp] theorem foldr_snoc {a b} (f : {d : Nat} → T d → S (d + 1) → S d)
    (s : S (b + 1)) (Δ : Tele T a b) (A : T b) :
    foldr f s (Δ.snoc A) = foldr f (f A s) Δ :=
  rfl

def append {a b c} (Γ : Tele T a b) : Tele T b c → Tele T a c
  | nil => Γ
  | snoc Δ A => snoc (append Γ Δ) A

@[reducible] instance {a b c} : HAppend (Tele T a b) (Tele T b c) (Tele T a c) :=
  ⟨append⟩

@[simp] theorem append_nil {a b} (Γ : Tele T a b) : Γ ++ (nil : Tele T b b) = Γ :=
  rfl

@[simp] theorem append_snoc {a b c} (Γ : Tele T a b) (Δ : Tele T b c) (A : T c) :
    Γ ++ Δ.snoc A = (Γ ++ Δ).snoc A :=
  rfl

theorem foldr_append {a b c} (f : {d : Nat} → T d → S (d + 1) → S d) (s : S c)
    (Γ : Tele T a b) (Δ : Tele T b c) :
    foldr f s (Γ ++ Δ) = foldr f (foldr f s Δ) Γ := by
  induction Δ with
  | nil => rfl
  | snoc Δ A ih => exact ih (f A s)

theorem append_assoc {a b c d} (Γ : Tele T a b)
    (Δ : Tele T b c) (Ε : Tele T c d) :
    Γ ++ Δ ++ Ε = Γ ++ (Δ ++ Ε) := by
  induction Ε with
  | nil => rfl
  | snoc Ε A ih => simp [ih]

@[simp] theorem nil_append {a b} (Δ : Tele T a b) : (nil : Tele T a a) ++ Δ = Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ A ih => simp [ih]

@[simp] theorem map_id {a b} (Δ : Tele T a b) :
    Δ.map (fun _ t => t) = Δ := by
  induction Δ <;> simp [*]

theorem map_map {R : Nat → Type u} {a b}
    (f : {d : Nat} → Tele T a d → T d → S d)
    (g : {d : Nat} → Tele S a d → S d → R d) (Δ : Tele T a b) :
    (Δ.map f).map g = Δ.map fun Γ t => g (Γ.map f) (f Γ t) := by
  induction Δ <;> simp [*]

theorem map_append {a b c} (f : {d : Nat} → T d → S d)
    (Γ : Tele T a b) (Δ : Tele T b c) :
    map (fun _ => f) (Γ ++ Δ) = Γ.map (fun _ => f) ++ Δ.map (fun _ => f) := by
  induction Δ <;> simp [*]

theorem map_foldr {T' : Nat → Type u} {S' : Nat → Type v} {a b}
    (f : {d : Nat} → T d → T' d) (g : {d : Nat} → S d → S' d)
    (step : {d : Nat} → T d → S (d + 1) → S d)
    (step' : {d : Nat} → T' d → S' (d + 1) → S' d)
    (h : ∀ {d} (t : T d) (s : S (d + 1)), g (step t s) = step' (f t) (g s))
    (s : S b) (Δ : Tele T a b) :
    g (foldr step s Δ) = foldr step' (g s) (Δ.map fun _ => f) := by
  induction Δ <;> simp [*]

theorem le {a b} : Tele T a b → a ≤ b
  | nil => Nat.le_refl a
  | snoc ts _ => Nat.le_trans ts.le (Nat.le_succ _)

theorem heq_nil {a b} (Δ : Tele T a b) (h : b ≤ a) :
    Δ ≍ (nil : Tele T a a) := by
  cases Δ with
  | nil => rfl
  | snoc Δ _ => have := Δ.le; omega

@[elab_as_elim] def addInduction {a}
    {motive : {k : Nat} → Tele T a (a + k) → Sort v}
    (nil : @motive 0 nil)
    (snoc : ∀ k (Δ : Tele T a (a + k)) (A : T (a + k)),
      motive Δ → @motive (k + 1) (Δ.snoc A))
    {k : Nat} (Δ : Tele T a (a + k)) :
    motive Δ := by
  induction k with
  | zero =>
    cases Δ with
    | nil => exact nil
    | snoc Γ _ => exact absurd Γ.le (Nat.not_succ_le_self _)
  | succ k ih =>
    have .snoc Γ A := Δ
    exact snoc k Γ A (ih Γ)

@[elab_as_elim] def suffixInduction {a b} (h : a ≤ b)
    {motive : {k : Nat} → Tele T a (b + k) → Sort v}
    (zero : (Δ : Tele T a b) → @motive 0 Δ)
    (snoc : ∀ k (Δ : Tele T a (b + k)) (A : T (b + k)),
      motive Δ → @motive (k + 1) (Δ.snoc A))
    {k} (Δ : Tele T a (b + k)) :
    motive Δ := by
  induction k with
  | zero => exact zero Δ
  | succ k ih =>
    cases Δ with
    | nil => omega
    | snoc Γ A => exact snoc k Γ A (ih Γ)

def split {a b} (h : a ≤ b) : (k : Nat) → Tele T a (b + k) → Tele T a b × Tele T b (b + k)
  | 0, Γ => ⟨Γ, .nil⟩
  | k + 1, Δ => by
    cases Δ with
    | nil => omega
    | snoc Δ t => exact (split h k Δ).map id (snoc · t)

theorem split_append {a b} (h : a ≤ b) (Γ : Tele T a b) {k} (Δ : Tele T b (b + k)) :
    split h k (Γ ++ Δ) = (Γ, Δ) := by
  induction Δ using addInduction with
  | nil => rfl
  | snoc k Δ t ih => exact congrArg (Prod.map id (snoc · t)) ih

theorem append_split {a b} (h : a ≤ b) {k} (Δ : Tele T a (b + k)) :
    Function.uncurry append (split h k Δ) = Δ := by
  induction Δ using suffixInduction h with
  | zero Δ => rfl
  | snoc k Δ t ih => exact congrArg (snoc · t) ih

def appendEquiv {a b} (h : a ≤ b) (k : Nat) :
    Tele T a b × Tele T b (b + k) ≃ Tele T a (b + k) where
  toFun := Function.uncurry append
  invFun := split h k
  left_inv := fun ⟨Γ, Δ⟩ => split_append h Γ Δ
  right_inv := append_split h

inductive Initial {a b : Nat} (Ξ : Tele T a b) : {c : Nat} → Tele T a c → Prop where
  | refl : Initial Ξ Ξ
  | snoc {c : Nat} {Δ : Tele T a c} {A : T c} :
    Initial Ξ Δ → Initial Ξ (Δ.snoc A)

theorem Initial.append {a b c d : Nat} {Ξ : Tele T b c} {Δ : Tele T b d}
    (Γ : Tele T a b) (h : Initial Ξ Δ) : Initial (Γ ++ Ξ) (Γ ++ Δ) := by
  induction h with
  | refl => exact .refl
  | snoc _ ih => exact .snoc ih

variable {a} (P : {b : Nat} → Tele T a b → T b → Prop) in
inductive Forall : {b : Nat} → Tele T a b → Prop
  | nil : Forall nil
  | snoc {b} {Δ : Tele T a b} {A : T b} : Forall Δ → P Δ A → Forall (snoc Δ A)

namespace Forall

variable {a b : Nat} {P : {b : Nat} → Tele T a b → T b → Prop}
  {Δ : Tele T a b} {A : T b}

theorem init (h : Forall P (Δ.snoc A)) : Forall P Δ := by
  cases h with
  | snoc h _ => exact h

theorem last (h : Forall P (Δ.snoc A)) : P Δ A := by
  cases h with
  | snoc _ h => exact h

theorem of_append {c : Nat} {Θ : Tele T b c} (h : Forall P (Δ ++ Θ)) : Forall P Δ := by
  induction Θ with
  | nil => exact h
  | snoc _ _ ih => exact ih h.init

theorem mono {Q : {b : Nat} → Tele T a b → T b → Prop}
    (f : ∀ {b} {Γ : Tele T a b} {A}, Forall P Γ → P Γ A → Q Γ A)
    (h : Forall P Δ) : Forall Q Δ := by
  induction h with
  | nil => exact .nil
  | snoc h hA ih => exact .snoc ih (f h hA)

theorem map {Q : {b : Nat} → Tele S a b → S b → Prop}
    (f : {b : Nat} → Tele T a b → T b → S b)
    (g : ∀ {b} {Γ : Tele T a b} {A}, Forall P Γ → Forall Q (Γ.map f) →
      P Γ A → Q (Γ.map f) (f Γ A))
    (h : Forall P Δ) : Forall Q (Δ.map f) := by
  induction h with
  | nil => exact .nil
  | snoc h hA ih => exact .snoc ih (g h ih hA)

end Forall

theorem Initial.restrict {a b c : Nat} {Ξ : Tele T a b} {Δ : Tele T a c}
    {P : {b : Nat} → Tele T a b → T b → Prop} (h : Initial Ξ Δ) (hΔ : Δ.Forall P) :
    Ξ.Forall P := by
  induction h with
  | refl => exact hΔ
  | snoc _ ih => exact ih hΔ.init

variable {a} (R : {b : Nat} → Tele T a b → Tele S a b → T b → S b → Prop) in
inductive Forall₂ : {b : Nat} → Tele T a b → Tele S a b → Prop
  | nil : Forall₂ nil nil
  | snoc {b} {Δ : Tele T a b} {Θ : Tele S a b} {A : T b} {B : S b} :
    Forall₂ Δ Θ → R Δ Θ A B → Forall₂ (snoc Δ A) (snoc Θ B)

end Tele
