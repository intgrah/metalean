/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Catalogue
public import Metalean.Checker.Acceleration.Nat.Fix
public import Metalean.Checker.Acceleration.Nat.Numbers

import all Init.Data.Nat.Bitwise.Basic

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

def certifyDivision (check : Rule.Check E Option)
    (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig))
    (β : Option (Head ζ (.inductive Bool.sig))) (k : Key) :
    Option (PLift (Realizes E r.nat β (f.head ()) k.decl)) := do
  let b ← β
  let C : Decide.Branch ζ := ⟨r.nat, b, ← resolve _ ``False, ← resolve _ ``Decidable,
    ← resolve _ ``dite, ← resolve _ ``Bool.Reflects, ← resolve _ ``Decidable.reflects_decide⟩
  let le ← resolve (.inductive Nat.le.sig) ``Nat.le
  let dec ← resolve (.const .def 0) ``Nat.decLe
  let ble ← resolve (.const .def 0) ``Nat.ble
  let ⟨hb⟩ ← verifyBle (language E r.nat) (booleans E b) (intrinsicDef E ble)
    (intrinsicCheck check)
  let ⟨hd⟩ ← C.verifyLe le dec ble check (hb ())
  let ⟨sub, hs⟩ ← r.require (ref (d := native Nat.sub) ``Nat.sub)
  let bound ← resolve (.const .opaque 0) ``Nat.lt_succ_self
  let decrease ← resolve (.const .opaque 0) ``Nat.div_rec_fuel_lemma
  let division (loop entry : Head ζ (.const .def 0)) : Division ζ :=
    ⟨C, le, dec, sub.head (), bound, decrease, loop, entry⟩
  match hk : k with
  | ⟨``Nat.div, _⟩ =>
    let d := division (← resolve _ ``Nat.div.go) (f.head ())
    let ⟨h⟩ ← d.verify (Division.quotient r.nat) check hd hs.choose_spec
    pure ⟨by rw [hk]; exact h⟩
  | ⟨``Nat.mod, _⟩ =>
    let d := division (← resolve _ ``Nat.modCore.go) (← resolve _ ``Nat.modCore)
    let ⟨h⟩ ← d.verifyMod check (f.head ()) hd hs.choose_spec
    pure ⟨by rw [hk]; exact h⟩
  | _ => none

def certifyFix (check : Rule.Check E Option)
    (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig))
    (β : Option (Head ζ (.inductive Bool.sig))) (k : Key) :
    Option (PLift (Realizes E r.nat β (f.head ()) k.decl)) := do
  let b ← β
  let op := f.head ()
  let loop ← Fix.extract E (← resolve _ ``WellFounded.Nat.fix.go)
    (.op₂ op (.zero r.nat) (.zero r.nat)) 8
  let C : Fix ζ := ⟨r.nat, b, ← resolve _ ``Eq, ← resolve _ ``PSigma, ← resolve _ ``Nat.le,
    ← resolve _ ``ite, ← resolve _ ``instDecidableEqBool, ← resolve _ ``WellFounded.Nat.eager,
    ← resolve _ ``Nat.lt_succ_self, ← resolve _ ``Nat.lt_of_lt_of_le,
    ← resolve _ ``Nat.le_of_lt_succ, loop⟩
  let beq ← resolve (.const .def 0) ``Nat.beq
  let ⟨hb⟩ ← verifyBeq (language E r.nat) (booleans E b) (intrinsicDef E beq)
    (intrinsicCheck check)
  let ⟨rem, hm⟩ ← r.require (ref (d := native Nat.mod) ``Nat.mod)
  if hk : k = ⟨``Nat.gcd, rfl⟩ then
    let ⟨hl⟩ ← C.verifyGcd check (rem.head ()) (← resolve _ ``Nat.mod_lt)
      (← resolve _ ``Nat.zero_lt_succ) hm.choose_spec
    let ⟨h⟩ ← C.verify check op beq (hb ()) hl
    return ⟨by rw [hk]; exact h⟩
  let ⟨div, hd⟩ ← r.require (ref (d := native Nat.div) ``Nat.div)
  let ⟨add, ha⟩ ← r.require (ref (d := native Nat.add) ``Nat.add)
  let .app _ fn := (E.get op).defValue | none
  let D : Fix.Bits ζ := ⟨fn, add.head (), rem.head (), div.head (), beq,
    ← resolve _ ``Nat.succ_ne_zero, ← resolve _ ``Nat.bitwise_rec_lemma⟩
  let bits (g : Bool → Bool → Bool) :
      Option (PLift (Division.Correct E C.nat op (Nat.bitwise g))) := do
    let ⟨hj⟩ ← C.verifyCombine D g check ha.choose_spec hm.choose_spec
    let ⟨hl⟩ ← C.verifyBits D g check hd.choose_spec hj
    C.verify check op beq (hb ()) hl
  match hk : k with
  | ⟨``Nat.land, _⟩ =>
    let ⟨h⟩ ← bits Bool.and
    pure ⟨by rw [hk]; exact h⟩
  | ⟨``Nat.lor, _⟩ =>
    let ⟨h⟩ ← bits Bool.or
    pure ⟨by rw [hk]; exact h⟩
  | ⟨``Nat.xor, _⟩ =>
    let ⟨h⟩ ← bits bne
    pure ⟨by rw [hk]; exact h⟩
  | _ => none

def arrayTable (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig)) :
    Option (ByteArray.Table E r.nat) :=
  r.arrays <|> do
    let code ← ByteArray.Code.resolve r.nat resolve
    let ⟨h⟩ ← guardProof (code.nat = r.nat)
    pure { code, head := h }

def registerArrays (check : Rule.Check E Option)
    (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig)) : Option (Numbers E) := do
  let a ← r.arrayTable resolve
  let size := a.size <|> do
    let op ← resolve (.const .def 0) ``ByteArray.size
    let ⟨h⟩ ← a.code.verifySize check op
    pure ⟨op, h⟩
  let get := a.get <|> do
    let op ← resolve (.const .def 0) ``ByteArray.getAsNat!
    let ⟨rem, hm⟩ ← r.require (ref (d := native Nat.mod) ``Nat.mod)
    let ⟨pow, hp⟩ ← r.require (ref (d := native Nat.pow) ``Nat.pow)
    let ⟨h⟩ ← a.code.verifyGet check op (rem.head ()) (pow.head ())
      (by rw [a.head]; exact hm.choose_spec) (by rw [a.head]; exact hp.choose_spec)
    pure ⟨op, h⟩
  return { r with arrays := some { a with size, get } }

def register (check : Rule.Check E Option)
    (resolve : (sig : Sig) → Lean.Name → Option (Head ζ sig))
    (name : Lean.Name) : Option (Numbers E) := do
  if name == ``ByteArray.size || name == ``ByteArray.getAsNat! || name == ``UInt8.ofNat then
    return ← r.registerArrays check resolve
  let some install := catalogue (m := Option) (α := Numbers E) name | none
  let f : (intrinsic E 0).Definition := intrinsicDef E (← resolve (.const .def 0) name)
  let L := language E r.nat
  let test : (intrinsic E 0).Check Option := intrinsicCheck check
  let β := resolve (.inductive Bool.sig) ``Bool
  install (L := L) (f := f) {
    check := test
    limit := .growth 1048576
    bool := β.map (booleans E)
    certify k := do
      let ⟨h⟩ ← match k.key.val with
        | ``Nat.div | ``Nat.mod => r.certifyDivision f check resolve β k.key
        | _ => r.certifyFix f check resolve β k.key
      pure ⟨fun w => by
        have hb : (β.map (booleans E)).map (·.head w) = β := by cases β <;> rfl
        rw [← k.eq, hb]
        exact h⟩
    install k guard h offsets :=
      match offsets with
      | none => r.install f _ k guard (h ())
      | some rules => (r.addOffset (rules ())).install f _ k guard (h ())
    require k := do
      let ⟨d, hd⟩ ← r.require k
      pure ⟨d, fun _ => hd⟩
  }

end Numbers

end Metalean.Checker.Acceleration.Nat
