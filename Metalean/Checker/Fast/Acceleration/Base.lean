/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Schema
public import Mathlib.Tactic.FailIfNoProgress

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration
open Acceleration.Nat

structure Registered (F : FEnv) (d : Native Kind) where
  pos : Nat
  defAt : F.DefAt pos
  meaning : ∀ w : Model F, Meaning w.env w.nat (w.head pos defAt) d

def registered (F : FEnv) {d : Native Kind} (k : Ref required d) :
    Option (Registered F d) := do
  let ⟨p, hp⟩ ← (F.lookup k.key.val).attach
  let ⟨hd⟩ ← constDef F p
  if h : F.accel.contains p then
    return ⟨p, hd, fun w => by rw [← k.eq]; exact w.registered k.key p hd hp h⟩
  none

structure Requirements (α : Type) where
  needs : Prop
  sound : needs → Nonempty α

namespace Requirements

instance : Monad Requirements where
  pure a := ⟨True, fun _ => ⟨a⟩⟩
  bind x f := ⟨x.needs ∧ ∀ a, (f a).needs, fun h =>
    (x.sound h.1).elim fun a => (f a).sound (h.2 a)⟩

instance {α : Type} : OrElse (Requirements α) where
  orElse x y := ⟨x.needs ∨ (y ()).needs, fun h => h.elim x.sound (y ()).sound⟩

def check {ζ : Sigs} {E : Env ζ} : Rule.Check E Requirements :=
  fun {_ _ Γ} _ x y t => ⟨Rule E Γ x y t, fun h => ⟨⟨h⟩⟩⟩

theorem realize {P : Prop} (r : Requirements (PLift P)) (hr : r.needs) : P :=
  (r.sound hr).elim fun p => p.down

end Requirements

structure Certifies (test : Bool) (P : Prop) : Prop where
  sound : test → P

namespace Certifies

theorem pure : Certifies true True := ⟨fun _ => trivial⟩

theorem bind {α : Type} {x y : Bool} {P : Prop} {Q : α → Prop} (hx : Certifies x P)
    (hy : ∀ a, Certifies y (Q a)) : Certifies (x && y) (P ∧ ∀ a, Q a) :=
  ⟨fun h => have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            ⟨hx.sound h₁, fun a => (hy a).sound h₂⟩⟩

theorem orElse {x y : Bool} {P Q : Prop} (hx : Certifies x P) (hy : Certifies y Q) :
    Certifies (x || y) (P ∨ Q) :=
  ⟨fun h => (Bool.or_eq_true_iff.mp h).imp hx.sound hy.sound⟩

theorem realizes {W : Type} {P : W → Prop} {x : Bool}
    (r : ∀ w, Requirements (PLift (P w)))
    (h : ∀ w, Certifies x (r w).needs) : Certifies x (∀ w, P w) :=
  ⟨fun hx w => (r w).realize ((h w).sound hx)⟩

def run {P : Prop} {x : Bool} (h : Certifies x P) : Option (PLift P) := do
  if hx : x then return ⟨h.sound hx⟩
  none

theorem rule {F : FEnv} {w : Model F} {G : CheckM FCtx} {x y t : Schema}
    {n : Nat} {Γ : Ctx w.ζ 0 0 n} {a b u : Expr w.ζ 0 n} (hΓ : PLift (w.env[Γ] ⊢ ok))
    (hG : Schema.Interprets w G Γ) (hx : Schema.Denotes w x a)
    (hy : Schema.Denotes w y b) (ht : Schema.Denotes w t u) :
    Certifies (Schema.check F G x y t).eval.isSome (Rule w.env Γ a b u) := by
  constructor
  intro h
  have ⟨(), he⟩ := Option.isSome_iff_exists.mp h
  exact Schema.sound w hG hΓ.down hx hy ht he

end Certifies

open Schema in
macro "check_rules" : tactic =>
  `(tactic| (
    intro w
    repeat' (fail_if_no_progress
      apply_rules (maxDepth := 100) only [Certifies.bind, Certifies.pure, Certifies.orElse,
        Certifies.rule, Interprets.nil, Interprets.snoc, Denotes.app, Denotes.var, Denotes.lam,
        Denotes.forallE, Denotes.prop, Denotes.type, Denotes.nat, Denotes.zero, Denotes.succ,
        Denotes.bool, Denotes.boolLit, Denotes.op, Denotes.opOne, Denotes.const, Denotes.empty,
        Denotes.le, Denotes.intro, Denotes.closed, Denotes.eq, Denotes.pair, Denotes.ite] <;>
          try (intro; change Certifies _ _))
    all_goals assumption))

end Metalean.Checker.Fast
