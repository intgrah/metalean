/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

namespace Metalean.Checker.Acceleration

class inductive Signature (C : Type → Type) : Type → Type 1 where
  | result {α : Type} (c : C α) : Signature C α
  | arg {α β : Type} (c : C α) (s : Signature C β) : Signature C (α → β)

structure Encoding (C : Type → Type) (P V : Type) where
  encode {α : Type} (c : C α) (p : P) (x : α) : V
  decode {α : Type} (c : C α) (p : P) (v : V) : Option {x // v = encode c p x}

namespace Signature

variable {C : Type → Type} {P V T α : Type}

def Layout (P : Type) {α : Type} : Signature C α → Type
  | .result _ => P
  | .arg _ s => P × s.Layout P

def layoutDecEq (P : Type) [DecidableEq P] {α : Type} :
    (s : Signature C α) → DecidableEq (s.Layout P)
  | .result _ => inferInstanceAs (DecidableEq P)
  | .arg _ s =>
    letI := s.layoutDecEq P
    inferInstanceAs (DecidableEq (P × s.Layout P))

def Guard {α : Type} : Signature C α → Type
  | .result _ => Option Unit
  | .arg (α := δ) _ s => δ → s.Guard

def unrestricted {α : Type} : (s : Signature C α) → s.Guard
  | .result _ => pure ()
  | .arg _ s => fun _ => s.unrestricted

def inputs {I : Type} (accept : ∀ {α}, C α → P → I) {α : Type} :
    (s : Signature C α) → s.Layout P → List I
  | .result _ => fun _ => []
  | .arg c s => fun ps => accept c ps.1 :: s.inputs accept ps.2

variable (enc : Encoding C P V) (app : T → V → T)
  (R : ∀ {α}, C α → P → T → V → Prop)

def Simulates {α : Type} : (s : Signature C α) → s.Layout P → T → α → Prop
  | .result c => fun p e x => R c p e (enc.encode c p x)
  | .arg c s => fun ps e f => ∀ x, s.Simulates ps.2 (app e (enc.encode c ps.1 x)) (f x)

def run {α : Type} : (s : Signature C α) → s.Layout P → s.Guard → (Unit → α) →
    List V → Option (Option V)
  | .result c => fun p check f args => do
    if !args.isEmpty then return none
    check
    return some (enc.encode c p (f ()))
  | .arg c s => fun ps check f args => do
    let a :: rest := args | return none
    let some ⟨x, _⟩ := enc.decode c ps.1 a | return none
    s.run ps.2 (check x) (fun _ => f () x) rest

variable {enc app R} {s : Signature C α} {ps : s.Layout P} {e : T}

theorem run_sound {f : Unit → α} {check : s.Guard} {args : List V} {r : V}
    {Q : T → V → Prop} (result : ∀ {α} (c : C α) p t v, R c p t v → Q t v)
    (h : s.Simulates enc app R ps e (f ())) (hr : s.run enc ps check f args = some (some r)) :
    Q (args.foldl app e) r := by
  induction s generalizing e args with
  | result c =>
    cases args with
    | nil =>
      cases check with
      | none => contradiction
      | some u =>
        obtain rfl : enc.encode c ps (f ()) = r := Option.some.inj (Option.some.inj hr)
        exact result c ps _ _ h
    | cons => cases (show (none : Option V) = some r from Option.some.inj hr)
  | arg c s ih =>
    cases args with
    | nil => cases (show (none : Option V) = some r from Option.some.inj hr)
    | cons a args =>
      simp only [run] at hr
      cases ha : enc.decode c ps.1 a with
      | none => simp [ha] at hr
      | some v =>
        rw [ha] at hr
        have ⟨x, hx⟩ := v
        subst a
        exact ih (args := args) (h x) hr

theorem Simulates.map {U : Type} {apply : U → V → U} {S : ∀ {α}, C α → P → U → V → Prop}
    {f : α} (h : s.Simulates enc app R ps e f) (g : T → U)
    (ha : ∀ t v, g (app t v) = apply (g t) v)
    (hr : ∀ {α} (c : C α) p t v, R c p t v → S c p (g t) v) :
    s.Simulates enc apply S ps (g e) f := by
  induction s generalizing e with
  | result c => exact hr c ps e _ h
  | arg c s ih =>
    intro x
    rw [← ha]
    exact ih (h x)

end Signature

structure Native (C : Type → Type) where
  {α : Type}
  signature : Signature C α
  eval : α

universe u

abbrev Native.Key {κ : Type u} {C : Type → Type} (library : κ → Option (Native C)) :=
  {k : κ // (library k).isSome}

def Native.Key.decl {κ : Type u} {C : Type → Type} {library : κ → Option (Native C)}
    (k : Native.Key library) : Native C :=
  (library k.val).get k.property

end Metalean.Checker.Acceleration
