/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Nat.Arithmetic
public import Metalean.Checker.Acceleration.Nat.Dependencies
public import Metalean.Checker.UnsafeFast.Acceleration.ByteArray
public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Select
public import Metalean.Checker.UnsafeFast.Acceleration.String
public import Metalean.Checker.UnsafeFast.Translate

import all Init.Data.Nat.Bitwise.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open Frontend (Table)

variable (F : FEnv) (hints : PArray Export.Hints) (table : Table)

open Acceleration.Nat (Key Ref Kind Meaning Realizes required)
open Arithmetic (signature)

abbrev Positions (k : Key) := (signature k.decl.signature).Layout Nat × Nat

def ValidEntry (F : FEnv) (k : Key) (e : Positions k) : Prop :=
  @OpSpec _ F (signature k.decl.signature) k.decl.eval e.1 e.2

structure Registry where
  toAccel : Accel F := {}
  proofs : Acceleration.Registry (ValidEntry F) := {}

instance : CoeOut (Registry F) (Accel F) := ⟨Registry.toAccel⟩

namespace Registry

variable {F : FEnv} (r : Registry F)

def push (fe : FEntry) : Registry (F.push fe) where
  toAccel := r.toAccel.push fe
  proofs := r.proofs.imp fun k e h =>
    letI := signature k.decl.signature
    (Op.push (f := k.decl.eval) ⟨e.1, e.2, h⟩ fe).spec

def lookup (k : Key) : Option (@Op _ F (signature k.decl.signature) k.decl.eval) := do
  let _ := signature k.decl.signature
  let ⟨e, he⟩ ← r.proofs.lookup k
  pure ⟨e.1, e.2, he⟩

def provide (k : Key) (op : @Op _ F (signature k.decl.signature) k.decl.eval)
    (guard : (signature k.decl.signature).Guard := (signature k.decl.signature).unrestricted) :
    Registry F :=
  letI := signature k.decl.signature
  ⟨r.toAccel.register op guard, r.proofs.insert k (op.layout, op.pos) op.spec⟩

variable {p pos : Nat} (hn : NatSpec F p) (b : Option (Arithmetic.Boolean F))

def install (hop : ∃ t v, F[pos]? = some (.def 0 t v)) {d : Acceleration.Native Kind}
    (key : Ref required d) (guard : d.signature.Guard)
    (h : ∀ w : Model F, Realizes w.env (hn.language.head w)
      ((Arithmetic.boolean b).map (·.head w)) ((modelDef hop).head w) d) :
    Option (Registry F) := by
  have ⟨k, he⟩ := key
  subst d
  exact do
    let t ← Arithmetic.compile hn b k.decl.signature
    let _ := signature k.decl.signature
    pure (r.provide k ⟨t.positions, pos, t.valid, hop, by
      intro ζ E hF hE
      let w : Model F := ⟨E, hF, hE⟩
      exact (t.spec w _ _ ((modelDef hop).code.property w) _).mpr (h w)⟩
      (Arithmetic.guard _ guard))

def dependency {d : Acceleration.Native Kind} (key : Ref required d) :
    Option {f : (presentation F).Definition //
      ∀ w : Model F, Meaning w.env (hn.language.head w) (f.head w) d} := by
  have ⟨k, he⟩ := key
  subst d
  exact do
    let _ := signature k.decl.signature
    let op ← r.lookup k
    let t ← Arithmetic.compile hn b k.decl.signature
    let ⟨h⟩ ← op.at F t.positions
    let f := modelDef h.opDef
    pure ⟨f, fun w => ⟨_, (t.spec w _ _ (f.code.property w) _).mp (h.eq w.denotes w.wf)⟩⟩

end Registry

def verifyNative (r : Registry F) (pos : Nat) :
    (k : Key) → OptionT BaseIO (@Op _ F (signature k.decl.signature) k.decl.eval)
  | ⟨``Nat.div, _⟩ => do
    let C ← Fuel.Consts.resolve table
    let ⟨hd⟩ ← Decide.verifyDecLe F hints C table (← r.lookup ⟨``Nat.ble, rfl⟩)
    Div.verify F ⟨C, ← table.const ``Nat.div.go⟩ hints hd pos (← r.lookup ⟨``Nat.sub, rfl⟩)
  | ⟨``Nat.mod, _⟩ => do
    let C ← Fuel.Consts.resolve table
    let ⟨hd⟩ ← Decide.verifyDecLe F hints C table (← r.lookup ⟨``Nat.ble, rfl⟩)
    Mod.verify F ⟨C, ← table.const ``Nat.modCore, ← table.const ``Nat.modCore.go⟩ hints hd pos
      (← r.lookup ⟨``Nat.sub, rfl⟩)
  | k => do
    let C ← NatFix.Consts.resolve table
    let beq ← r.lookup ⟨``Nat.beq, rfl⟩
    let ⟨hd⟩ ← Decide.verifyDecEqNat F hints C table beq
    let ⟨hb⟩ ← Decide.verifyDecEqBool F hints C table
    let mod ← r.lookup ⟨``Nat.mod, rfl⟩
    if hk : k = ⟨``Nat.gcd, rfl⟩ then
      let G : Gcd.Consts := ⟨C, ← table.const ``Nat.gcd._unary, ← table.const ``Nat.mod_lt,
        ← table.const ``Nat.zero_lt_of_ne_zero⟩
      let op ← Gcd.verify F G hints hd hb pos beq mod
      return by rw [hk]; exact op
    let B : Bitwise.Consts := ⟨C, ← table.const ``Decidable.decide, ← table.const ``Nat.bitwise._unary,
      ← table.const ``Nat.bitwise_rec_lemma⟩
    let ⟨he⟩ ← Decide.verifyDecideEqNat F hints B table beq
    let div ← r.lookup ⟨``Nat.div, rfl⟩
    let add ← r.lookup ⟨``Nat.add, rfl⟩
    match hk : k with
    | ⟨``Nat.land, _⟩ =>
      let op ← Bitwise.verifyLand F ⟨B, ← table.const ``Bool.and⟩ hints hd hb he pos beq mod div add
      return by rw [hk]; exact op
    | ⟨``Nat.lor, _⟩ =>
      let op ← Bitwise.verifyLor F ⟨B, ← table.const ``Bool.or⟩ hints hd hb he pos beq mod div add
      return by rw [hk]; exact op
    | ⟨``Nat.xor, _⟩ =>
      let X : Bitwise.XorConsts := ⟨B, ← table.const ``bne, ← table.const ``instBEqOfDecidableEq⟩
      let op ← Bitwise.verifyXor F X hints hd hb he pos beq mod div add
      return by rw [hk]; exact op
    | _ => failure

def verifyOp (r : Registry F) (pos : Nat) (name : Lean.Name) : OptionT BaseIO (Registry F) := do
  if name == ``String.ofList || name == ``Char.ofNat || name == ``ByteArray ||
      name == ``UInt8.ofNat || name == ``ByteArray.size || name == ``ByteArray.getAsNat! then
    let some P := byteArrayPos table | return r
    let mut a := r.toAccel
    if let some S := strPos table then
      let p ← table.ind ``String
      if !a.rules.entries.contains p then
        a ← StringLit.verify S P p F hints a
    if let some p := table.const ``ByteArray.size then
      if !a.rules.entries.contains p then
        a := (← ByteArrayLit.verifySize P F hints p) a
    if let some p := table.const ``ByteArray.getAsNat! then
      if !a.rules.entries.contains p then
        a := (← ByteArrayLit.verifyGet P F hints p (← r.lookup ⟨``Nat.mod, rfl⟩)) a
    return { r with toAccel := a }
  if let some run := Acceleration.Nat.catalogue (m := OptionT BaseIO) (α := Registry F) name then
    let p ← table.ind ``Nat
    let ⟨hn⟩ ← natAt F p
    let ⟨hop⟩ ← constDef F pos
    let b : Option (Arithmetic.Boolean F) := do
      let q ← table.ind ``Bool
      pure ⟨q, (← inductiveSig F Bool.sig q).down⟩
    return ← run (L := hn.language) (f := modelDef hop) {
      check := modelCheck F hints
      bool := Arithmetic.boolean b
      install k guard h _ := r.install hn b hop k guard h
      certify k := do
        let op ← verifyNative F hints table r pos k.key
        let _ := signature k.key.decl.signature
        let t ← Arithmetic.compile hn b k.key.decl.signature
        let ⟨hs⟩ ← op.at F t.positions
        if he : op.pos = pos then
          pure ⟨fun (w : Model F) => by
            rw [← k.eq]
            apply (t.spec w _ _ ((modelDef hop).code.property w) _).mp
            have h := hs.eq w.denotes w.wf
            rw [he] at h
            exact h⟩
        else failure
      require k := r.dependency hn b k
    }
  return r

end Metalean.Checker.UnsafeFast
