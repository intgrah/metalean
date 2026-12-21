/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Arithmetic
public import Metalean.Checker.Acceleration.Nat.Dependencies
public import Metalean.Checker.Acceleration.Nat.Limit

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

variable {P : Presentation 0} {m : Type → Type} {α : Type} {lib : Library}

structure Target (lib : Library) (L : Language P) (f : P.Definition) (m : Type → Type) (α : Type) where
  check : P.Check m
  limit : Limit
  bool : Option (Booleans P)
  install {d : Native Kind} (k : Ref lib d) (guard : d.signature.Guard)
    (h : ∀ w, Realizes (P.env w) (L.head w) (bool.map (·.head w)) (f.head w) d)
    (offset : Option (∀ w, Arithmetic (P.env w) (L.head w))) : m α
  require {d : Native Kind} (k : Ref lib d) :
    m {g : P.Definition // ∀ w, Meaning (P.env w) (L.head w) (g.head w) d}
  certify {d : Native Kind} (key : Ref lib d) :
    m (PLift (∀ w, Realizes (P.env w) (L.head w) (bool.map (·.head w)) (f.head w) d))

namespace Target

variable {L : Language P} {f : P.Definition} (t : Target lib L f m α) [Monad m]

def certified {d : Native Kind} (key : Ref lib d) : m α := do
  let ⟨h⟩ ← t.certify key
  t.install key d.signature.unrestricted h none

def arithmetic {g : Nat → Nat → Nat} (key : Ref lib (native g))
    (h : Verified L f g) (guard : Nat → Nat → Option Unit := fun _ _ => some ()) : m α :=
  t.install key guard h.correct (some h.rules)

def derive {g : Nat → Nat → Nat} (key : Ref lib (native g)) {d : Native Kind}
    (dep : Ref lib d) {S : P.Definition → Prop}
    (verify : (a : P.Definition) → S a → m (Verified L f g))
    (guard : Nat → Nat → Option Unit := fun _ _ => some ())
    (sound : ∀ a : P.Definition, (∀ w, Meaning (P.env w) (L.head w) (a.head w) d) → S a :=
      by intro a h w; exact (h w).choose_spec) : m α := do
  let ⟨a, ha⟩ ← t.require dep
  t.arithmetic key (← verify a (sound a ha)) guard

def predicate [MonadLiftT Option m] {g : Nat → Nat → Bool} (key : Ref lib (native g))
    (verify : ∀ B, m (VerifiedTest L B f g)) : m α := do
  let ⟨B, hb⟩ ← t.bool.attach
  let h ← verify B
  t.install key (fun _ _ => some ()) (fun w a b => ⟨B.head w, by rw [hb]; rfl, h.down w a b⟩) none

end Target

abbrev Registration (lib : Library) (m : Type → Type) (α : Type) :=
  ∀ {P : Presentation 0} {L : Language P} {f : P.Definition}, Target lib L f m α → m α

local macro "dependency% " op:ident : term => `(ref (d := native $op) ``$op)

local syntax "operations " ident ident ident ident ("|" ident ident ident " => " term)+ : command

local macro_rules
  | `(operations $lib $cat $m $α $[| $op $t $key => $body]*) => do
    let names ← op.mapM fun f => `(``$f)
    let refs ← op.mapM fun f => `(ref (lib := $lib) (d := native $f:ident) ``$f)
    let library ← `(def $lib : Library
      $[| $names => some (native $op)]*
      | _ => none)
    let dispatch ← `(def $cat : Lean.Name → Option (Registration $lib $m $α)
      $[| $names => some fun $t =>
        let $key := $refs
        $body]*
      | _ => none)
    `($library:command $dispatch:command)

variable [Monad m] [MonadLiftT Option m]

operations required catalogue m α
  | Nat.add t key => do
    t.arithmetic key (← verifyAdd _ _ t.check) (t.limit.result Nat.add)
  | Nat.pred t key => do
    let ⟨h⟩ ← verifyPred _ _ t.check
    t.install key (fun _ => some ()) h none
  | Nat.sub t key =>
    t.derive key (dependency% Nat.pred) (verifySub _ _ t.check)
  | Nat.mul t key =>
    t.derive key (dependency% Nat.add) (verifyMul _ _ t.check) (t.limit.result Nat.mul)
  | Nat.pow t key =>
    t.derive key (dependency% Nat.mul) (verifyPow _ _ t.check) t.limit.pow
  | Nat.div t key => t.certified key
  | Nat.mod t key => t.certified key
  | Nat.gcd t key => t.certified key
  | Nat.land t key => t.certified key
  | Nat.lor t key => t.certified key
  | Nat.xor t key => t.certified key
  | Nat.shiftLeft t key =>
    t.derive key (dependency% Nat.mul) (verifyShiftLeft _ _ t.check) t.limit.shiftLeft
  | Nat.shiftRight t key =>
    t.derive key (dependency% Nat.div) (verifyShiftRight _ _ t.check)
  | Nat.ble t key => t.predicate key fun B => verifyBle _ B _ t.check
  | Nat.beq t key => t.predicate key fun B => verifyBeq _ B _ t.check

abbrev Key := Native.Key required

end Metalean.Checker.Acceleration.Nat
