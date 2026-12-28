/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Arithmetic
public import Metalean.Checker.Acceleration.Signature

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

class inductive Kind : Type → Type where
  | nat : Kind Nat
  | bool : Kind Bool

instance : Kind Nat := .nat
instance : Kind Bool := .bool
instance {α : Type} [c : Kind α] : Signature Kind α := .result c
instance {α β : Type} [c : Kind α] [s : Signature Kind β] : Signature Kind (α → β) := .arg c s

def native {α : Type} [s : Signature Kind α] (g : α) : Native Kind := ⟨s, g⟩

abbrev Library := Lean.Name → Option (Native Kind)

structure Ref (lib : Library) (d : Native Kind) where
  key : Native.Key lib
  eq : key.decl = d

def ref {lib : Library} {d : Native Kind} (name : Lean.Name) (h : (lib name).isSome := by rfl)
    (he : Native.Key.decl ⟨name, h⟩ = d := by rfl) : Ref lib d :=
  ⟨⟨name, h⟩, he⟩

abbrev Value := Nat ⊕ Bool

def encoding : Encoding Kind Unit Value where
  encode
    | .nat => fun _ => .inl
    | .bool => fun _ => .inr
  decode
    | .nat => fun _ v => match v with
      | .inl k => some ⟨k, rfl⟩
      | .inr _ => none
    | .bool => fun _ v => match v with
      | .inl _ => none
      | .inr b => some ⟨b, rfl⟩

def layout {α : Type} : (s : Signature Kind α) → s.Layout Unit
  | .result _ => ()
  | .arg _ s => ((), layout s)

variable {ζ : Sigs}

def applyValue (η : Head ζ (.inductive Nat.sig)) (β : Option (Head ζ (.inductive Bool.sig)))
    (e : Option (Expr ζ 0 0)) : Value → Option (Expr ζ 0 0)
  | .inl k => e.map fun t => .app t (.natLit η k)
  | .inr b => do pure (.app (← e) (.boolLit (← β) b))

def Result (E : Env ζ) (η : Head ζ (.inductive Nat.sig))
    (β : Option (Head ζ (.inductive Bool.sig))) : Option (Expr ζ 0 0) → Value → Prop
  | some t, .inl k => E[#t[]] ⊢ t ≡ .natLit η k : .nat η
  | some t, .inr b => ∃ q, β = some q ∧ E[#t[]] ⊢ t ≡ .boolLit q b : .bool q
  | none, _ => False

abbrev Realizes (E : Env ζ) (η : Head ζ (.inductive Nat.sig))
    (β : Option (Head ζ (.inductive Bool.sig))) (f : Head ζ (.const .def 0)) (d : Native Kind) :=
  d.signature.Simulates encoding (applyValue η β) (fun _ _ => Result E η β)
    (layout d.signature) (some (.const f ![])) d.eval

def Meaning (E : Env ζ) (η : Head ζ (.inductive Nat.sig))
    (f : Head ζ (.const .def 0)) (d : Native Kind) : Prop :=
  ∃ β, Realizes E η β f d

end Metalean.Checker.Acceleration.Nat
