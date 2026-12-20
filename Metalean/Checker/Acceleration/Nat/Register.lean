/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Catalogue
public import Metalean.Checker.Acceleration.Nat.Numbers

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

variable {ζ : Sigs} {E : Env ζ}

open Presentation

def language (E : Env ζ) (η : Head ζ (.inductive Nat.sig)) : Language (intrinsic E 0) where
  toSyntax := intrinsicSyntax E
  head _ := η
  nat := ⟨Expr.nat η, fun _ => rfl⟩
  zero := ⟨Expr.zero η, fun _ => rfl⟩
  succ a := ⟨Expr.succ η a.val, fun w => congrArg (Expr.succ η) (a.property w)⟩
  lit k := ⟨Literal.numeral η k, fun _ => Literal.numeral_eq η k⟩

def booleans (E : Env ζ) (β : Head ζ (.inductive Bool.sig)) : Booleans (intrinsic E 0) where
  head _ := β
  bool := ⟨Expr.bool β, fun _ => rfl⟩
  lit b := ⟨Expr.boolLit β b, fun _ => rfl⟩

open Literal

namespace Numbers

variable (r : Numbers E) (f : (intrinsic E 0).Definition)

def addOp (o : Primitive E (Expr.natLit r.nat) (Expr.natLit r.nat)) : Numbers E :=
  { r with
    ops := r.ops.add o.fn.position fun _ h =>
      o.map h.sigs h.env (by simp [h.head]) (by simp [h.head]) }

def addOffset (o : Arithmetic E r.nat) : Numbers E :=
  { r with offsets := r.offsets.add o.fn.position fun s h => o.map s.out h }

def provide {d : Native Kind} (k : Ref required d) (h : Meaning E r.nat (f.head ()) d) : Numbers E :=
  { r with
    proofs := r.proofs.insert k.key (f.head ()).position
      ⟨f.head (), rfl, by rw [k.eq]; exact h⟩ }

def require {d : Native Kind} (k : Ref required d) :
    Option {f : (intrinsic E 0).Definition // Meaning E r.nat (f.head ()) d} := do
  let ⟨p, hp⟩ ← r.proofs.lookup k.key
  have valid : Sigs.At (.const .def 0) ζ p := by
    have ⟨op, he, _⟩ := hp
    exact he ▸ op.valid
  pure ⟨intrinsicDef E ⟨p, valid⟩, by
    have ⟨op, he, h⟩ := hp
    subst p
    rw [k.eq] at h
    exact h⟩

def returnsBool {α : Type} : Signature Kind α → Bool
  | .result .nat => false
  | .result .bool => true
  | .arg _ s => returnsBool s

def execute (β : Option (Head ζ (.inductive Bool.sig))) (d : Native Kind)
    (guard : d.signature.Guard) (h : Realizes E r.nat β (f.head ()) d) (xs : List Nat) :
    Option {v // Result E r.nat β
      (some (Expr.appList (.const (f.head ()) ![]) (xs.map (Expr.natLit r.nat)))) v} := do
  let some ⟨some v, hv⟩ := (d.signature.run encoding (layout d.signature) guard
    (fun _ => d.eval) (xs.map .inl)).attach | none
  pure ⟨v, by
    have he := Signature.run_sound (f := fun _ => d.eval) (check := guard)
      (Q := Result E r.nat β) (fun _ _ _ _ h => h) h hv
    have fold (e : Expr ζ 0 0) (as : List Nat) :
        (as.map Sum.inl).foldl (applyValue r.nat β) (some e) =
        some (e.appList (as.map (Expr.natLit r.nat))) := by
      induction as generalizing e with
      | nil => rfl
      | cons a as ih => exact ih (.app e (.natLit r.nat a))
    rw [fold] at he
    exact he⟩

def install (β : Option (Head ζ (.inductive Bool.sig))) {d : Native Kind}
    (key : Ref required d) (guard : d.signature.Guard) (h : Realizes E r.nat β (f.head ()) d) :
    Option (Numbers E) := do
  let run := r.execute f β d guard h
  let s := r.provide f key ⟨β, h⟩
  if returnsBool d.signature then
    let some ⟨b, hb⟩ := β.attach | none
    let op : Primitive E (Expr.natLit r.nat) (Expr.boolLit b) := {
      fn := f.head ()
      eval xs := (run xs).bind fun v => v.val.getRight?
      correct := by
        intro xs y he
        have ⟨⟨v, hv⟩, _, hy⟩ := Option.bind_eq_some_iff.mp he
        cases v with
        | inl => contradiction
        | inr y' =>
          obtain rfl := Option.some.inj hy
          have ⟨q, hq, h⟩ := hv
          obtain rfl := Option.some.inj (hb.symm.trans hq)
          exact ⟨_, h⟩
    }
    return { s with
      predicates := r.predicates.add op.fn.position fun _ he =>
        ⟨⟨b.position, b.valid.map he.sigs.valid⟩,
          op.map he.sigs he.env (by simp [he.head]) (by intro b; rw [Expr.boolLit_map]; rfl)⟩ }
  return s.addOp {
    fn := f.head ()
    eval xs := (run xs).bind fun v => v.val.getLeft?
    correct := by
      intro xs y he
      have ⟨⟨v, hv⟩, _, hy⟩ := Option.bind_eq_some_iff.mp he
      cases v with
      | inr => contradiction
      | inl k =>
        obtain rfl := Option.some.inj hy
        exact ⟨_, hv⟩
  }

def iteration {R : Nat → Nat → Prop} (step : Rewrite R)
    (h : Iteration (language E r.nat) f R) : Numbers E :=
  let op : Primitive E (Expr.natLit r.nat) (Expr.natLit r.nat) := {
    fn := f.head ()
    eval
      | [a, b] => (step.iterate a b).map Subtype.val
      | _ => none
    correct := by
      intro args y he
      match args with
      | [a, b] =>
        have ⟨⟨_, hs⟩, _, he⟩ := Option.map_eq_some_iff.mp he
        subst y
        exact ⟨_, h.correct () a b _ hs⟩
      | [] | [_] | _ :: _ :: _ :: _ => contradiction
  }
  (r.addOp op).addOffset (h.rules ())

def verifyAt (check : (intrinsic E 0).Check Option) (k : Nat) (g : Nat → Nat) :
    Rewrite (fun x y => Computes (language E r.nat) f () x k y) := fun x => do
  let L := language E r.nat
  let y := g x
  let ⟨h⟩ ← check L.nil (fun _ => .nil) (L.call f (L.lit x) (L.lit k)) (L.lit y) L.nat
  pure ⟨y, (h ()).defeq⟩

def register (check : Rule.Check E Option)
    (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig))
    (name : Lean.Name) : Option (Numbers E) := do
  let some install := catalogue (m := Option) (α := Numbers E) name | none
  let f : (intrinsic E 0).Definition := intrinsicDef E (← resolve (.const .def 0) name)
  let L := language E r.nat
  let check : (intrinsic E 0).Check Option := intrinsicCheck check
  install (L := L) (f := f) {
    check
    limit := .growth 1048576
    bool := (resolve (.inductive Bool.sig) ``Bool).map (booleans E)
    install k guard h offsets :=
      match offsets with
      | none => r.install f _ k guard (h ())
      | some rules => (r.addOffset (rules ())).install f _ k guard (h ())
    require k := do
      let ⟨d, hd⟩ ← r.require k
      pure ⟨d, fun _ => hd⟩
    iteration {g} key k := do
      let d := intrinsicDef E (ℓ := 0) (← resolve (.const .def 0) key.key.val)
      let step := r.verifyAt d check k (g · k)
      pure (r.iteration f step (← verifyIteration L f check d k fun _ _ _ h => h))
  }

end Numbers

end Metalean.Checker.Acceleration.Nat
