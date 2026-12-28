/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.ByteArray.Observe
public import Metalean.Checker.Acceleration.Nat.Register
public import Metalean.Checker.Driver
public import Metalean.Checker.Safe.Inductive
public import Metalean.Checker.Safe.Projection
public import Metalean.Checker.Safe.Translate

@[expose] public section

namespace Metalean.Checker.Safe

open Frontend
open Acceleration.Intrinsic (Shortcuts headStep)
open Acceleration.Nat
open Acceleration.Literal

structure State where
  {ζ : Sigs}
  env : Env ζ
  wf : env ⊢ ok
  numbers : Option (Numbers env) := none
  table : Table := {}
  literals : Std.HashMap Literal Nat := ∅
  payloads : Std.HashMap Nat (String ⊕ ByteArray) := ∅
  definitions : Export.Definitions := {}

def State.initial : State where
  env := .nil
  wf := .nil

def extend (st : State) {sig : Sig} (entry : Entry st.ζ sig)
    (hwf : st.env ⊢ entry entry)
    (numbers : Option (Numbers (st.env.snoc entry)) := st.numbers.map (Numbers.snoc entry)) :
    State :=
  { ζ := st.ζ.snoc sig
    env := st.env.snoc entry
    wf := st.wf.snoc hwf
    numbers
    table := st.table
    literals := st.literals
    payloads := st.payloads
    definitions := st.definitions }

def headAt (st : State) (sig : Sig) (p : Nat) : Option (Head st.ζ sig) := do
  let ⟨s, η⟩ ← st.env.lookup p
  let ⟨hs⟩ ← guardProof (s = sig)
  pure (hs ▸ η)

def State.resolve (st : State) (sig : Sig) (name : Lean.Name) : Option (Head st.ζ sig) := do
  let pos ← match st.table.find? name with
    | some (.ind p 0 _) | some (.const p) => some p
    | _ => none
  headAt st sig pos

section

variable {ζ : Sigs} {E : Env ζ} (hE : E ⊢ ok)

def checkRule [Shortcuts E] : Acceleration.Rule.Check E Option := fun hΓ x y t => do
  let .isTrue h := decideDefeq hE hΓ x y t | none
  pure ⟨⟨hΓ, h⟩⟩

def checkTerm : Acceleration.Check E Option := fun hΓ x t => do
  let .isTrue _ h := checkValue hE hΓ x t | none
  pure ⟨h.2⟩

def inferTerm : Acceleration.Infer E Option := fun hΓ x => do
  let .isTrue t h := infer hE hΓ x | none
  pure ⟨t, h⟩

end

@[instance_reducible] def State.shortcuts (st : State) : Shortcuts st.env :=
  match st.numbers with
  | none => {}
  | some r => r.shortcuts st.wf (fun k => do
    headAt st (.const .def 0) (← st.literals.get? (.nat k)))
      (Acceleration.ByteArray.observe r.nat st.resolve st.payloads.get?) (checkTerm st.wf)

def translateClosed (st : State) (lps : List Lean.Name) (e : EExpr) :
    Option (Expr st.ζ lps.length 0) :=
  translate st.env ⟨st.table, st.literals⟩ st.definitions lps
    (project (headStep st.env) st.table) .nil Scope.empty e

def intern (st : State) (lit : Literal) : Option State := do
  if st.literals.contains lit then return st
  let r ← st.numbers
  let literals := st.literals.insert lit st.env.size
  match lit with
  | .nat k =>
    let entry := natEntry r.nat k
    pure (extend { st with literals } entry.val entry.property (some (r.push k)))
  | .str s =>
    let payloads := st.payloads.insert st.env.size (.inl s)
    let ⟨e, h⟩ ← stringEntry r.nat (← st.resolve (.inductive List.sig) ``List)
      (← st.resolve (.const .def 0) ``Char.ofNat)
      (checkTerm st.wf) (inferTerm st.wf)
      (← st.resolve (.inductive Char.sig) ``Char)
      (← st.resolve (.const .def 0) ``String.ofList)
      (← translateClosed st [] (.const ``String [])) s
    let next := r.snoc e
    let _ := next.literalReductions (st.wf.snoc h)
    let arrays := next.arrays.map fun a => a.pushString (checkRule (st.wf.snoc h)) .here s
    pure (extend { st with literals, payloads } e h (some { next with arrays }))
  | .bytes bs =>
    let payloads := st.payloads.insert st.env.size (.inr bs)
    let a ← r.arrayTable st.resolve
    let C := a.code
    let ⟨⟨e, h⟩, hv⟩ ← byteArrayEntry C.nat C.list C.ofNat (checkTerm st.wf) (inferTerm st.wf)
      C.byte C.array C.bytes bs
    let next := r.snoc e
    let bytes := a.map (.step .refl)
    let arrays := some (bytes.push .here bs (st.wf.snoc h) (by
      change _ = (C.map (.step .refl)).lit bs
      rw [Env.get_here, Entry.defValue_map, hv]
      simp [Acceleration.ByteArray.Code.map, Acceleration.ByteArray.Code.lit, Expr.byteArrayLit]))
    pure (extend { st with literals, payloads } e h (some { next with arrays }))

def prepare (st : State) : EExpr → Option State
  | .natLit k => intern st (.nat k)
  | .stringLit s => intern st (.str s)
  | .byteArrayLit bs => intern st (.bytes bs)
  | .app f a | .lam f a | .forallE f a => do prepare (← prepare st f) a
  | .letE t v b => do prepare (← prepare (← prepare st t) v) b
  | .proj _ _ e => prepare st e
  | .bvar _ | .sort _ | .const .. => pure st

def checkAxiom (st : State) (c : EConst) :
    Option {next : State // Nonempty (Env.Prefix st.env next.env)} := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let _ := st.shortcuts
  let .isTrue u ht := checkIsType st.wf .nil t | none
  let table ← bindName st.table c.name (.const st.env.size)
  return ⟨extend { st with table } (.axiom t) (.axiom ⟨u, ht⟩), ⟨.step .refl⟩⟩

def checkBody (st : State) (c : EConst) (value : EExpr) (opaqueBody requireProp : Bool) :
    Option {next : State // Nonempty (Env.Prefix st.env next.env)} := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let e ← translateClosed st c.levelParams value
  let _ := st.shortcuts
  let .isTrue u h := checkValue st.wf .nil e t | none
  if requireProp ∧ u ≠ .zero then none
  let table ← bindName st.table c.name (.const st.env.size)
  if opaqueBody then
    return ⟨extend { st with table } (.opaque t) (.opaque h.2 ⟨u, h.1⟩), ⟨.step .refl⟩⟩
  let next := extend { st with table } (.def t e) (.def ⟨u, h.1⟩ h.2)
  let numbers := next.numbers.bind fun r =>
    let _ := r.reductions next.wf
    r.register (checkRule next.wf) next.resolve c.name
  return ⟨{ next with
    numbers := numbers <|> next.numbers
    definitions := next.definitions.insert c.name (c.levelParams, value) }, ⟨.step .refl⟩⟩

def stepQuot (st : State) (name : Lean.Name) : Export.QuotKind → Option State
  | .type => do
    let pos ← st.table.eqInd
    let eqHead ← headAt st (.inductive Eq.sig) pos
    let ⟨hblock⟩ ← guardProof ((st.env.get eqHead).block = Eq.block)
    let table ← bindName st.table name (.quot st.env.size .type)
    pure (extend { st with table } (.init_quot eqHead) (.quot hblock))
  | kind => do
    let pos ← st.table.quotPrerequisite kind
    let table ← bindName st.table name (.quot pos kind)
    pure { st with table }

def stepInductive (st : State) (I : EInductive) :
    Option {next : State // Nonempty (Env.Prefix st.env next.env)} := do
  let _ := st.shortcuts
  let result ← analyzeBlock st.env ⟨st.table, st.literals⟩
    (project (headStep st.env) st.table) I st.definitions
  let .isTrue levels hwf := checkPreInductive st.wf result.pre | none
  let table ← bindBlock st.table result.bindings
  let next := extend { st with table } (.inductive (result.pre.withLevels levels)) hwf
  let _ := next.shortcuts
  checkBlockTypes next.env ⟨table, st.literals⟩ st.definitions
    (project (headStep next.env) st.table) next.wf st.table I
  if I.types.any (·.name == ``Nat) then
    let numbers := do
      let η ← headAt next (.inductive Nat.sig) (← table.nat)
      pure (Numbers.empty next.env η)
    return ⟨{ next with numbers }, ⟨.step .refl⟩⟩
  pure ⟨next, ⟨.step .refl⟩⟩

def step (st : State) (entry : EEntry) : Option State :=
  dispatch stepAxiom (fun c value _ => stepBody c value false false)
    (fun c value => stepBody c value true) (stepQuot st) checkBlockEntry entry
where
  stepAxiom (c : EConst) : Option State := do
    return (← checkAxiom (← prepare st c.type) c).val
  stepBody (c : EConst) (value : EExpr) (opaqueBody requireProp : Bool) : Option State := do
    let st ← prepare (← prepare st c.type) value
    return (← checkBody st c value opaqueBody requireProp).val
  checkBlockEntry (I : EInductive) : Option State := do
    let st ← I.types.foldlM (fun s t => prepare s t.type) st
    let st ← I.ctors.foldlM (fun s c => prepare s c.type) st
    return (← stepInductive st I).val

def check := Driver.checkSequential State.initial step

end Metalean.Checker.Safe
