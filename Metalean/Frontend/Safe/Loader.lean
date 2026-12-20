/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Safe.Inductive
public import Metalean.Checker.Safe.Numbers
public import Metalean.Frontend.Safe.Projection
public import Metalean.Frontend.Safe.Translate

@[expose] public section

namespace Metalean.Frontend.Safe

open Lean (Name)
open Checker.Safe

structure State where
  {ζ : Sigs}
  env : Env ζ
  wf : EnvWF env
  numbers : Option (Numbers env) := none
  table : Table := ∅
  literals : Std.HashMap Literal Nat := ∅
  payloads : Std.HashMap Nat Literal := ∅
  definitions : Export.Definitions := ∅

def State.initial : State where
  env := .nil
  wf := .nil

def checkLevelParams (lps : List Name) : Option Unit := do
  if lps.eraseDups.length != lps.length then
    none

def bind (st : State) (name : Name) (b : Binding) : Option Table := do
  if st.table.contains name then
    none
  else
    pure (st.table.insert name b)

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

def byteAt {ζ : Sigs} (η : Head ζ (.inductive Nat.sig)) (list : Head ζ (.inductive List.sig))
    (byte : Head ζ (.inductive .singleField)) (cases : Head ζ (.const .def 2))
    (lengthOnly : Bool) {n : Nat} (xs : Expr ζ 0 n) : Nat → Expr ζ 0 n
  | 0 =>
    let value : Expr ζ 0 (n + 2) := if lengthOnly then .succ η (.zero η)
      else .proj 0 (.proj 0 (.proj 0 (.var (Fin.last n).castSucc)))
    .appList (.const cases ![.succ .zero, .zero])
      [.uint8 byte, .lam (.list list .zero (.uint8 byte)) (.nat η), xs, .zero η,
        .lam (.uint8 byte) (.lam (.list list .zero (.uint8 byte)) value)]
  | k + 1 =>
    .appList (.const cases ![.succ .zero, .zero])
      [.uint8 byte, .lam (.list list .zero (.uint8 byte)) (.nat η), xs, .zero η,
        .lam (.uint8 byte) (.lam (.list list .zero (.uint8 byte))
          (byteAt η list byte cases lengthOnly (.var (Fin.last (n + 1))) k))]

def byteDifference (a b : ByteArray) : Option (Nat × Bool) := do
  let len := min a.size b.size
  let mut i := 0
  for j in [:len] do
    if a[j]? != b[j]? then break
    i := i + 1
  guard (i < len ∨ a.size ≠ b.size)
  pure (i, i == len)

def observe (st : State) (r : Numbers st.env) (p : Nat) (q : Option Nat) :
    Option (Expr st.ζ 0 1) := do
  let x ← st.payloads[p]?
  let y : Option Literal ← q.mapM fun j => st.payloads[j]?
  let data : Expr st.ζ 0 1 := .proj 0 (.proj 0 (.var 0))
  let ((i, lengthOnly), xs) ← match x, y with
    | .str s, some (.str t) => do pure (← byteDifference s.toUTF8 t.toUTF8, Expr.proj 0 data)
    | .bytes a, some (.bytes b) => do pure (← byteDifference a b, data)
    | .str s, none => some ((s.utf8ByteSize, true), Expr.proj 0 data)
    | .bytes a, none => some ((a.size, true), data)
    | _, _ => none
  let list ← headAt st (.inductive List.sig) (← st.table.ind ``List)
  let byte ← headAt st (.inductive .singleField) (← st.table.ind ``UInt8)
  let cases ← headAt st (.const .def 2) (← st.table.const ``List.casesOn)
  pure (byteAt r.nat list byte cases lengthOnly xs i)

@[instance_reducible] def State.shortcuts (st : State) : Shortcuts st.env :=
  match st.numbers with
  | none => {}
  | some r => r.shortcuts st.wf (fun k => do
    headAt st (.const .def 0) (← st.literals.get? (.nat k))) (observe st r)

def register (st : State) (name : Name) : Option (Numbers st.env) := do
  let r ← st.numbers
  let op ← headAt st (.const .def 0) (← st.table.const name)
  match name with
  | ``Nat.add => pure { r with ops := (← verifyAdd r.nat op st.wf) :: r.ops }
  | ``Nat.sub =>
    let pred ← headAt st (.const .def 0) (← st.table.const ``Nat.pred)
    pure { r with ops := (← verifySub r.nat op st.wf pred) :: r.ops }
  | ``Nat.mul =>
    let add ← r.ops.find? (·.kind == .add)
    pure { r with ops := (← verifyMul r.nat op st.wf add) :: r.ops }
  | ``Nat.pow =>
    let mul ← r.ops.find? (·.kind == .mul)
    pure { r with ops := (← verifyPow r.nat op st.wf mul) :: r.ops }
  | ``Nat.ble =>
    let β ← headAt st (.inductive Bool.sig) (← st.table.ind ``Bool)
    pure { r with tests := ⟨β, ← verifyBle r.nat β op st.wf⟩ :: r.tests }
  | ``Nat.beq =>
    let β ← headAt st (.inductive Bool.sig) (← st.table.ind ``Bool)
    pure { r with tests := ⟨β, ← verifyBeq r.nat β op st.wf⟩ :: r.tests }
  | _ => none

def intern (st : State) (lit : Literal) : Option State := do
  if st.literals.contains lit then return st
  let r ← st.numbers
  let literals := st.literals.insert lit st.env.size
  match lit with
  | .nat k =>
    let entry := natEntry (E := st.env) r.nat k
    pure (extend { st with literals } entry.val entry.property (some (r.push k)))
  | .str s =>
    let payloads := st.payloads.insert st.env.size lit
    let ⟨e, h⟩ ← stringEntry r.nat (← headAt st (.inductive List.sig) (← st.table.ind ``List))
      (← headAt st (.const .def 0) (← st.table.const ``Char.ofNat)) st.wf
      (← headAt st (.inductive Char.sig) (← st.table.ind ``Char))
      (← headAt st (.const .def 0) (← st.table.const ``String.ofList)) s
    pure (extend { st with literals, payloads } e h)
  | .bytes bs =>
    let payloads := st.payloads.insert st.env.size lit
    let ⟨e, h⟩ ← byteArrayEntry r.nat (← headAt st (.inductive List.sig) (← st.table.ind ``List))
      (← headAt st (.const .def 0) (← st.table.const ``UInt8.ofNat)) st.wf
      (← headAt st (.inductive .singleField) (← st.table.ind ``UInt8))
      (← headAt st (.inductive Array.sig) (← st.table.ind ``Array))
      (← headAt st (.inductive .singleField) (← st.table.ind ``ByteArray)) bs
    pure (extend { st with literals, payloads } e h)

def prepare (st : State) : Export.Expr → Option State
  | .natLit k => intern st (.nat k)
  | .stringLit s => intern st (.str s)
  | .byteArrayLit bs => intern st (.bytes bs)
  | .app f a | .lam f a | .forallE f a => do prepare (← prepare st f) a
  | .letE t v b => do prepare (← prepare (← prepare st t) v) b
  | .proj _ _ e => prepare st e
  | .bvar _ | .sort _ | .const .. => pure st

def translateClosed (st : State) (lps : List Name) (e : Export.Expr) :
    Option (Expr st.ζ lps.length 0) :=
  translate st.env ⟨st.table, st.literals⟩ st.definitions lps
    (project st.env st.table) .nil Scope.empty e

def stepConst (st : State) (c : Export.ConstantDecl) {kind : ConstKind}
    (check : (t : Expr st.ζ c.levelParams.length 0) → (u : Level c.levelParams.length) →
      st.env[.nil] ⊢ t : .sort u →
      Option {entry : Entry st.ζ (.const kind c.levelParams.length) // EntryWF st.env entry}) :
    Option State := do
  checkLevelParams c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let .isTrue u ht := (letI := st.shortcuts; checkIsType st.wf .nil t) | none
  let ⟨entry, hwf⟩ ← check t u ht
  let table ← bind st c.name (.const st.env.size)
  pure (extend { st with table } entry hwf)

def stepOpaque (st : State) (c : Export.ConstantDecl) (value : Export.Expr)
    (requireProp : Bool) : Option State :=
  stepConst st c fun t u ht => do
    let e ← translateClosed st c.levelParams value
    if requireProp ∧ u ≠ .zero then none
    let .isTrue he := (letI := st.shortcuts; checkAgainst st.wf .nil e t ⟨u, ht⟩) | none
    pure ⟨.opaque t, .opaque he ⟨u, ht⟩⟩

def stepQuot (st : State) (name : Name) : Export.QuotKind → Option State
  | .type => do
    let some (.ind pos 0 _) := st.table.get? `Eq | none
    let eqHead ← headAt st (.inductive Eq.sig) pos
    let ⟨hblock⟩ ← guardProof ((st.env.get eqHead).block = Eq.block)
    let table ← bind st name (.quot st.env.size .type)
    pure (extend { st with table } (.quot eqHead) (.quot hblock))
  | kind => do
    let some (.quot pos .type) := st.table.get? `Quot | none
    let table ← bind st name (.quot pos kind)
    pure { st with table }

def stepInductive (st : State) (types : List Export.InductiveType)
    (ctors : List Export.Constructor) : Option State := do
  let st ← types.foldlM (fun s t => prepare s t.type) st
  let st ← ctors.foldlM (fun s c => prepare s c.type) st
  let result ← analyzeBlock st.env ⟨st.table, st.literals⟩ (project st.env st.table)
    types ctors st.definitions
  let .isTrue levels hwf := (letI := st.shortcuts; checkPreInductive st.wf result.pre) | none
  let mut table := st.table
  for (name, binding) in result.bindings do
    if table.contains name then none
    table := table.insert name binding
  let next := extend { st with table } (.inductive (result.pre.withLevels levels)) hwf
  if types.any (·.name == ``Nat) then
    let numbers := do
      let η ← headAt next (.inductive Nat.sig) (← table.ind ``Nat)
      pure (Numbers.empty next.env η)
    return { next with numbers }
  pure next

def step (st : State) : Export.Decl → Option State
  | .axiom c false => do
    stepConst (← prepare st c.type) c fun t u ht => pure ⟨.axiom t, .axiom ⟨u, ht⟩⟩
  | .def c value .safe _ => do
    let st ← prepare (← prepare st c.type) value
    let next ← stepConst st c fun t u ht => do
      let e ← translateClosed st c.levelParams value
      let .isTrue he := (letI := st.shortcuts; checkAgainst st.wf .nil e t ⟨u, ht⟩) | none
      pure ⟨.def t e, .def ⟨u, ht⟩ he⟩
    let numbers := if [``Nat.add, ``Nat.ble, ``Nat.beq, ``Nat.mul, ``Nat.pow, ``Nat.sub].contains c.name then
        register next c.name <|> next.numbers
      else next.numbers
    pure { next with numbers, definitions := next.definitions.insert c.name (c.levelParams, value) }
  | .theorem c value => do stepOpaque (← prepare (← prepare st c.type) value) c value true
  | .opaque c value false => do stepOpaque (← prepare (← prepare st c.type) value) c value false
  | .quot name => do stepQuot st name (← quotKind name)
  | .inductive types ctors => stepInductive st types ctors
  | .axiom .. | .def .. | .opaque .. => none

end Metalean.Frontend.Safe
