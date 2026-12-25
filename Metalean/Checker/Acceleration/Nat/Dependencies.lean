/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Arithmetic
public import Metalean.Checker.Acceleration.Literal.Primitive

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
    (he : Native.Key.decl (library := lib) ⟨name, h⟩ = d := by rfl) : Ref lib d :=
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

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'}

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

variable {lib : Library}

def Provides (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) (k : Native.Key lib) (pos : Nat) :
    Prop :=
  ∃ f : Head ζ (.const .def 0), f.position = pos ∧
    Meaning E η f k.decl

theorem Provides.map {η : Head ζ (.inductive Nat.sig)} {k : Native.Key lib} {pos : Nat}
    (pre : Env.Prefix E E') (h : Provides E η k pos) :
    Provides E' (η.map pre.sigs) k pos := by
  have ⟨f, hp, β, hf⟩ := h
  refine ⟨f.map pre.sigs, hp, β.map (Head.map pre.sigs), ?_⟩
  unfold Realizes at *
  have he : (some (.const f ![] : Expr ζ 0 0)).map (Expr.map pre.sigs) =
      some (.const (f.map pre.sigs) ![] : Expr ζ' 0 0) := by simp
  rw [← he]
  refine hf.map (Option.map (Expr.map pre.sigs)) ?_ ?_
  · intro e v
    cases v <;> cases e <;> cases β <;> simp [applyValue]
  intro α c p e v h
  cases e with
  | none => exact False.elim h
  | some e =>
    cases v with
    | inl k =>
      have ht : (Expr.nat η : Expr ζ 0 0).map pre.sigs = .nat (η.map pre.sigs) := by
        simp [Expr.nat, funext_iff]
      simpa [Result, ↓ht] using h.map pre
    | inr b =>
      have ⟨q, hq, hd⟩ := h
      have ht : (Expr.bool q : Expr ζ 0 0).map pre.sigs = .bool (q.map pre.sigs) := by
        simp [Expr.bool, funext_iff]
      exact ⟨q.map pre.sigs, by rw [hq]; rfl, by simpa [↓ht] using hd.map pre⟩

end Metalean.Checker.Acceleration.Nat
