/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.ByteArray.Observe
public import Metalean.Checker.Acceleration.Nat.Register
public import Metalean.Checker.Shared.Inductive
public import Metalean.Checker.Shared.Infer
public import Metalean.Checker.Shared.Reduce
public import Metalean.Checker.Frontend.Intrinsic.Projection
public import Metalean.Checker.Frontend.Intrinsic.Translate

@[expose] public section

namespace Metalean.Checker.Frontend.Safe

open Checker.Shared
open Checker.Acceleration.Nat
open Checker.Acceleration.Literal
open Intrinsic

structure State where
  {ζ : Sigs}
  env : Env ζ
  wf : EnvWF env
  numbers : Option (Numbers env) := none
  table : Table := {}
  literals : Std.HashMap Literal Nat := ∅
  payloads : Std.HashMap Nat (String ⊕ ByteArray) := ∅
  definitions : Export.Definitions := {}

def State.initial : State where
  env := .nil
  wf := .nil

def extend (st : State) {sig : Sig} (entry : Entry st.ζ sig)
    (hwf : EntryWF st.env entry)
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

abbrev Method := ∀ {ζ : Sigs} {E : Env ζ}, [Shortcuts E] → Engine E

section

variable {ζ : Sigs} {E : Env ζ} [Shortcuts E] [k : Engine E] (hE : EnvWF E)

def checkRule : Acceleration.Rule.Check E Option := fun hΓ x y t => do
  let .isTrue h := decideDefeq hE hΓ x y t | none
  pure ⟨⟨hΓ, h⟩⟩

def checkTerm : Acceleration.Check E Option := fun hΓ x t => do
  let .isTrue u ht := checkIsType hE hΓ t | none
  let .isTrue hx := checkAgainst hE hΓ x t ⟨u, ht⟩ | none
  pure ⟨hx⟩

def inferTerm : Acceleration.Infer E Option := fun hΓ x => do
  let .isTrue v h := inferValue hE hΓ x | none
  let ⟨t, ht⟩ := k.realize v
  pure ⟨t, ht.symm ▸ h⟩

end

@[instance_reducible] def State.shortcuts (st : State) (method : Method) : Shortcuts st.env :=
  letI : Engine st.env := method
  match st.numbers with
  | none => {}
  | some r => r.shortcuts st.wf (fun k => do
    headAt st (.const .def 0) (← st.literals.get? (.nat k)))
      (Acceleration.ByteArray.observe r.nat st.resolve st.payloads.get?)
      (checkTerm st.wf)

@[instance_reducible] def State.engine (st : State) (method : Method) : Engine st.env :=
  @method _ _ (st.shortcuts method)

def intern (method : Method) (st : State) (lit : Literal) : Option State := do
  let _ : Engine st.env := method
  if st.literals.contains lit then return st
  let r ← st.numbers
  let literals := st.literals.insert lit st.env.size
  match lit with
  | .nat k =>
    let entry := natEntry (E := st.env) r.nat k
    pure (extend { st with literals } entry.val entry.property (some (r.push k)))
  | .str s =>
    let payloads := st.payloads.insert st.env.size (.inl s)
    let ⟨e, h⟩ ← stringEntry r.nat (← st.resolve (.inductive List.sig) ``List)
      (← st.resolve (.const .def 0) ``Char.ofNat)
      (checkTerm st.wf) (inferTerm st.wf)
      (← st.resolve (.inductive Char.sig) ``Char)
      (← st.resolve (.const .def 0) ``String.ofList) s
    pure (extend { st with literals, payloads } e h)
  | .bytes bs =>
    let payloads := st.payloads.insert st.env.size (.inr bs)
    let ⟨e, h⟩ ← byteArrayEntry r.nat (← st.resolve (.inductive List.sig) ``List)
      (← st.resolve (.const .def 0) ``UInt8.ofNat)
      (checkTerm st.wf) (inferTerm st.wf)
      (← st.resolve (.inductive .singleField) ``UInt8)
      (← st.resolve (.inductive Array.sig) ``Array)
      (← st.resolve (.inductive .singleField) ``ByteArray) bs
    pure (extend { st with literals, payloads } e h)

def prepare (method : Method) (st : State) : EExpr → Option State
  | .natLit k => intern method st (.nat k)
  | .stringLit s => intern method st (.str s)
  | .byteArrayLit bs => intern method st (.bytes bs)
  | .app f a | .lam f a | .forallE f a => do prepare method (← prepare method st f) a
  | .letE t v b => do prepare method (← prepare method (← prepare method st t) v) b
  | .proj _ _ e => prepare method st e
  | .bvar _ | .sort _ | .const .. => pure st

def translateClosed (st : State) (lps : List Lean.Name) (e : EExpr) :
    Option (Expr st.ζ lps.length 0) :=
  translate st.env ⟨st.table, st.literals⟩ st.definitions lps
    (Intrinsic.project (headStep st.env) st.table) .nil Scope.empty e

def stepConst (method : Method) (st : State) (c : EConst) {kind : ConstKind}
    (check : (t : Expr st.ζ c.levelParams.length 0) → (u : Level c.levelParams.length) →
      st.env[.nil] ⊢ t : .sort u →
      Option {entry : Entry st.ζ (.const kind c.levelParams.length) // EntryWF st.env entry}) :
    Option State := do
  checkLevelParams c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let .isTrue u ht := (letI := st.engine method; checkIsType st.wf .nil t) | none
  let ⟨entry, hwf⟩ ← check t u ht
  let table ← bindName st.table c.name (.const st.env.size)
  pure (extend { st with table } entry hwf)

def stepOpaque (method : Method) (st : State) (c : EConst) (value : EExpr)
    (requireProp : Bool) : Option State :=
  stepConst method st c fun t u ht => do
    let e ← translateClosed st c.levelParams value
    if requireProp ∧ u ≠ .zero then none
    let .isTrue he := (letI := st.engine method; checkAgainst st.wf .nil e t ⟨u, ht⟩) | none
    pure ⟨.opaque t, .opaque he ⟨u, ht⟩⟩

def stepQuot (st : State) (name : Lean.Name) : Export.QuotKind → Option State
  | .type => do
    let some (.ind pos 0 _) := st.table.find? `Eq | none
    let eqHead ← headAt st (.inductive Eq.sig) pos
    let ⟨hblock⟩ ← guardProof ((st.env.get eqHead).block = Eq.block)
    let table ← bindName st.table name (.quot st.env.size .type)
    pure (extend { st with table } (.quot eqHead) (.quot hblock))
  | kind => do
    let some (.quot pos .type) := st.table.find? `Quot | none
    let table ← bindName st.table name (.quot pos kind)
    pure { st with table }

def stepInductive (method : Method) (st : State) (I : EInductive) : Option State := do
  let st ← I.types.foldlM (fun s t => prepare method s t.type) st
  let st ← I.ctors.foldlM (fun s c => prepare method s c.type) st
  let result ← analyzeBlock st.env ⟨st.table, st.literals⟩
    (Intrinsic.project (headStep st.env) st.table) I st.definitions
  let _ : Engine st.env := st.engine method
  let _ : TermChecker st.env := ⟨checkIsType, checkAgainst⟩
  let .isTrue levels hwf := checkPreInductive st.wf result.pre | none
  let table ← bindBlock st.table result.bindings
  let next := extend { st with table } (.inductive (result.pre.withLevels levels)) hwf
  if I.types.any (·.name == ``Nat) then
    let numbers := do
      let η ← headAt next (.inductive Nat.sig) (← table.ind ``Nat)
      pure (Numbers.empty next.env η)
    return { next with numbers }
  pure next

def step (method : Method) (st : State) : EEntry → Option State
  | .axiom c false => do
    stepConst method (← prepare method st c.type) c fun t u ht => pure ⟨.axiom t, .axiom ⟨u, ht⟩⟩
  | .def c value .safe _ => do
    let st ← prepare method (← prepare method st c.type) value
    let next ← stepConst method st c fun t u ht => do
      let e ← translateClosed st c.levelParams value
      let .isTrue he := (letI := st.engine method; checkAgainst st.wf .nil e t ⟨u, ht⟩) | none
      pure ⟨.def t e, .def ⟨u, ht⟩ he⟩
    let numbers := next.numbers.bind fun r =>
      letI : Engine next.env := method
      r.register (checkRule next.wf) next.resolve c.name
    pure { next with
      numbers := numbers <|> next.numbers
      definitions := next.definitions.insert c.name (c.levelParams, value) }
  | .theorem c value => do stepOpaque method (← prepare method (← prepare method st c.type) value) c value true
  | .opaque c value false => do stepOpaque method (← prepare method (← prepare method st c.type) value) c value false
  | .quot name => do stepQuot st name (← quotKind name)
  | .inductive I => stepInductive method st I
  | .axiom .. | .def .. | .opaque .. => none

end Metalean.Checker.Frontend.Safe
