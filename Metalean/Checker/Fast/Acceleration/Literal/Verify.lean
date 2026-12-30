/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Nat.NatFix

import Metalean.Checker.Fast.Declaration.Environment
import all Init.Data.Nat.Bitwise.Basic

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP
open Acceleration
open Acceleration.Nat

set_option experimental.vcgen true

attribute [local spec low] option_spec

variable (F : FEnv)

def dependency {d : Native Kind} (k : Ref required d) :
    Option {f : (presentation F).Definition //
      ∀ w : Model F, Meaning w.env w.nat (f.head w) d} := do
  let g ← registered F k
  return ⟨modelDef F g.pos g.defAt, g.meaning⟩

def certify (p : Nat) (h : F.DefAt p)
    (b : Option (Booleans (presentation F))) (k : Key) :
    Option (PLift (∀ w : Model F, Realizes w.env w.nat (b.map (·.head w))
      (w.head p h) k.decl)) := do
  match hk : k with
  | ⟨``Nat.div, _⟩ =>
    let ⟨hd⟩ ← (← DivisionRules.resolve F).quotient p h
    pure ⟨by rw [hk]; exact hd⟩
  | ⟨``Nat.mod, _⟩ =>
    let ⟨hm⟩ ← (← DivisionRules.resolve F).remainder p h
    pure ⟨by rw [hk]; exact hm⟩
  | ⟨``Nat.gcd, _⟩ =>
    let ⟨hg⟩ ← NatFix.gcd p h
    pure ⟨by rw [hk]; exact hg⟩
  | ⟨``Nat.land, _⟩ =>
    let ⟨ha⟩ ← NatFix.bitwise Bool.and p h
    pure ⟨by rw [hk]; exact ha⟩
  | ⟨``Nat.lor, _⟩ =>
    let ⟨ho⟩ ← NatFix.bitwise Bool.or p h
    pure ⟨by rw [hk]; exact ho⟩
  | ⟨``Nat.xor, _⟩ =>
    let ⟨hx⟩ ← NatFix.bitwise bne p h
    pure ⟨by rw [hk]; exact hx⟩
  | _ => none

def install (pos : Nat) (f : (presentation F).Definition)
    (b : Option (Booleans (presentation F))) {d : Native Kind}
    (_ : Ref required d) (guard : d.signature.Guard)
    (_ : ∀ w : Model F, Realizes w.env w.nat (b.map (·.head w)) (f.head w) d) :
    Option FEnv :=
  some { F with accel := F.accel.insert pos (execute d guard) }

def FEnv.Installed (F : FEnv) (pos : Nat) (name : Lean.Name) (G : FEnv) : Prop :=
  ∃ (d : Native Kind) (k : Ref required d) (check : d.signature.Guard) (h : F.DefAt pos),
    k.key.val = name ∧ G = { F with accel := F.accel.insert pos (execute d check) } ∧
      ∀ w : Model F, Realizes w.env w.nat
        (if hb : F.bool.isSome then some (w.bool hb) else none) (w.head pos h) d

def verifyOp (pos : Nat) (name : Lean.Name) : Option FEnv := do
  let some run := catalogue (α := {G // F.Installed pos name G}) name | none
  let ⟨h⟩ ← constDef F pos
  guard F.nat.isSome
  let f := modelDef F pos h
  let b := if hb : F.bool.isSome then some (booleans F hb) else none
  let ⟨next, _⟩ ← run (L := language F) (f := f) {
    check := modelCheck F
    bool := b
    install k guard hs _ := do
      if hk : k.key.val = name then
        let ⟨G, hG⟩ ← (install F pos f b k guard hs).attach
        return ⟨G, _, k, guard, h, hk, (Option.some.inj hG).symm, fun w => by
          simpa [b, apply_dite] using! hs w⟩
      none
    require := dependency F
    certify k := do
      let ⟨hc⟩ ← certify F pos h b k.key
      pure ⟨fun w => by rw [← k.eq]; exact hc w⟩
  }
  if name == ``Nat.add then return { next with add := some pos }
  return next

theorem verifyOp_spec (pos : Nat) (name : Lean.Name) (post : FEnv → Prop) :
    ⦃ ∀ G, F.nat.isSome → F.Installed pos name G →
      post (if name == ``Nat.add then { G with add := some pos } else G) ⦄
    verifyOp F pos name
    ⦃ post; fun _ => True ⦄ := by
  unfold verifyOp
  vcgen
  case vc3 => contradiction
  all_goals
    rename_i hp _ _ _ _ hg r _ hn
    simpa [hn] using hp _ (by simpa using hg) r.property

private theorem verifyOp_getD (p : Nat) (name : Lean.Name) (P : FEnv → Prop) (h : P F)
    (step : ∀ G, F.nat.isSome → F.Installed p name G →
      let H := { G with add := if name == ``Nat.add then some p else G.add }
      verifyOp F p name = some H → P H) :
    P ((verifyOp F p name).getD F) := by
  have hs := (verifyOp_spec F p name fun G => verifyOp F p name = some G → P G).le_wp (by
    intro G hn hi
    rw [show (if name == ``Nat.add then { G with add := some p } else G) =
      { G with add := if name == ``Nat.add then some p else G.add } by split <;> rfl]
    exact step G hn hi)
  rw [Option.wp_apply_eq] at hs
  cases he : verifyOp F p name with
  | none => exact h
  | some G =>
    rw [he] at hs
    exact hs rfl

theorem verifyOp_extends (pos : Nat) (name : Lean.Name) :
    let G := (verifyOp F pos name).getD F
    G.Extends F ∧ G.decls = F.decls ∧ F.Extends G ∧ G.table = F.table := by
  have unchanged (add : Option Nat) (accel : Std.HashMap Nat (Array Nat → Option (Nat ⊕ Bool))) :
      let G := { F with add, accel }
      G.Extends F ∧ G.decls = F.decls ∧ F.Extends G ∧ G.table = F.table :=
    ⟨⟨.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩, rfl,
      ⟨.refl _, fun _ _ => id, fun _ _ => id, fun _ _ => id, fun _ _ => id⟩, rfl⟩
  refine verifyOp_getD F pos name (fun G =>
    G.Extends F ∧ G.decls = F.decls ∧ F.Extends G ∧ G.table = F.table)
    (unchanged F.add F.accel) ?_
  rintro G _ ⟨_, _, _, _, _, rfl, _⟩ _ _
  exact unchanged _ _

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F}

noncomputable def FEnv.Valid.model (h : F.Valid D E) (hnat : F.nat.isSome) :
    Model F where
  env := E
  D := D
  valid := h
  hasNat := hnat
  nat := (h.wf.valid.nat h.naturals hnat).choose
  natHead := (h.wf.valid.nat h.naturals hnat).choose_spec
  bool hb := (h.wf.valid.bool hb).choose
  boolHead hb := (h.wf.valid.bool hb).choose_spec
  head p hd := ⟨D.position p, hd.resolve.atPosition h.wf.valid⟩
  defHead _ _ := rfl

theorem FEnv.Accelerates.verifyOp {name : Lean.Name} {p : Nat}
    (h : F.Valid D E) (hp : F.lookup name = some p) :
    ((verifyOp F p name).getD F).Accelerates D E := by
  refine verifyOp_getD F p name (·.Accelerates D E) h.accelerates ?_
  rintro G hnat ⟨_, ⟨k, rfl⟩, guard, hdef, rfl, rfl, hr⟩ _ _ i op hi
  change (F.accel.insert p (execute k.decl guard))[i]? = some op at hi
  rw [Std.HashMap.getElem?_insert] at hi
  split at hi
  · next he =>
    cases eq_of_beq he
    cases hi
    let w := h.model hnat
    refine ⟨k, guard, w.nat, _, w.head p hdef, hdef, hp, w.natHead, ?_, w.defHead p hdef,
      hr w, rfl⟩
    intro q he
    split at he
    · next h =>
      cases he
      exact ⟨h, w.boolHead h⟩
    cases he
  exact h.accelerates i op hi

variable {G : FEnv} {p : Nat}

theorem verifyOp_add (h : verifyOp F p ``Nat.add = some G) :
    ∃ hd : F.DefAt p, ∀ w : Model F, Addition w.env w.nat (w.head p hd) := by
  unfold verifyOp at h
  simp only [catalogue, Option.bind_eq_bind, Option.bind_eq_some_iff, verifyAdd] at h
  have ⟨⟨hd⟩, _, _, _, _, ⟨_, ⟨⟨hz⟩, _, ⟨hs⟩, _⟩, _⟩, _⟩ := h
  exact ⟨hd, fun w => ⟨hz w, hs w⟩⟩

theorem FEnv.Offsets.verifyOp {name : Lean.Name}
    (h : F.Valid D E) (hp : F.lookup name = some p) :
    ((verifyOp F p name).getD F).Offsets D E := by
  refine verifyOp_getD F p name (·.Offsets D E) h.offsets ?_
  rintro G hnat ⟨_, _, _, _, _, rfl, _⟩ _ hop i hadd
  change (if name == ``Nat.add then some p else F.add) = some i at hadd
  split at hadd
  · next he =>
    cases eq_of_beq he
    cases hadd
    have ⟨hd, hs⟩ := verifyOp_add hop
    let w := h.model hnat
    exact ⟨w.nat, w.head p hd, hd, hp, w.natHead, w.defHead _ _, hs w⟩
  exact h.offsets i hadd

theorem FEnv.Valid.verifyOp {name : Lean.Name} (h : F.Valid D E) (hp : F.lookup name = some p) :
    ((verifyOp F p name).getD F).Valid D E := by
  refine verifyOp_getD F p name (·.Valid D E) h ?_
  rintro G _ ⟨_, _, _, _, _, rfl, _⟩ _ hop
  have ha := FEnv.Accelerates.verifyOp h hp
  have ho := FEnv.Offsets.verifyOp h hp
  have hf := (verifyOp_extends F p name).1
  rw [hop] at ha ho hf
  exact h.mono hf rfl rfl (fun _ _ _ _ _ => rfl) (h.naturals.mono hf rfl rfl) ha ho

end Metalean.Checker.Fast
