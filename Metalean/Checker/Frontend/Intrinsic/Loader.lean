/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Init.Data.Erased
public import Metalean.Checker.Acceleration.ByteArray.Observe
public import Metalean.Checker.Acceleration.Nat.Register
public import Metalean.Checker.Shared.Inductive
public import Metalean.Checker.Shared.Reduce
public import Metalean.Checker.Frontend.Intrinsic.Projection
public import Metalean.Checker.Frontend.Intrinsic.Translate

@[expose] public section

namespace Metalean.Checker.Frontend.Intrinsic

open Checker.Shared
open Checker.Acceleration.Nat
open Checker.Acceleration.Literal

structure State where
  {ζ : Sigs}
  env : Env ζ
  wf : env ⊢ ok
  numbers : Option (Numbers env) := none
  table : Table := {}
  literals : Std.HashMap Literal Nat := ∅
  payloads : Std.HashMap Nat (String ⊕ ByteArray) := ∅
  definitions : Export.Definitions := {}
  hints : PArray Export.Hints := ∅

def State.initial : State where
  env := .nil
  wf := .nil

def extend (st : State) {sig : Sig} (entry : Entry st.ζ sig)
    (hwf : st.env ⊢ entry entry)
    (numbers : Option (Numbers (st.env.snoc entry)) := st.numbers.map (Numbers.snoc entry))
    (hint : Export.Hints := .opaque) :
    State :=
  { ζ := st.ζ.snoc sig
    env := st.env.snoc entry
    wf := st.wf.snoc hwf
    numbers
    table := st.table
    literals := st.literals
    payloads := st.payloads
    definitions := st.definitions
    hints := st.hints.push hint false }

def headAt (st : State) (sig : Sig) (p : Nat) : Option (Head st.ζ sig) := do
  let ⟨s, η⟩ ← st.env.lookup p
  let ⟨hs⟩ ← guardProof (s = sig)
  pure (hs ▸ η)

def State.resolve (st : State) (sig : Sig) (name : Lean.Name) : Option (Head st.ζ sig) := do
  let pos ← match st.table.find? name with
    | some (.ind p 0 _) | some (.const p) => some p
    | _ => none
  headAt st sig pos

@[instance_reducible] def State.shortcuts (st : State) (check : Acceleration.Check st.env Option) :
    Shortcuts st.env :=
  match st.numbers with
  | none => {}
  | some r => r.shortcuts st.wf (fun k => do
    headAt st (.const .def 0) (← st.literals.get? (.nat k)))
      (Acceleration.ByteArray.observe r.nat st.resolve st.payloads.get?) check

def translateClosed (st : State) (lps : List Lean.Name) (e : EExpr) :
    Option (Expr st.ζ lps.length 0) :=
  translate st.env ⟨st.table, st.literals⟩ st.definitions lps
    (Intrinsic.project (headStep st.env) st.table) .nil Scope.empty e

def intern (st : State) (check : Acceleration.Check st.env Option)
    (infer : Acceleration.Infer st.env Option)
    (rule : ∀ {ζ} {E : Env ζ}, E ⊢ ok → [Shortcuts E] → Acceleration.Rule.Check E Option)
    (lit : Literal) : Option State := do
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
      check infer
      (← st.resolve (.inductive Char.sig) ``Char)
      (← st.resolve (.const .def 0) ``String.ofList)
      (← translateClosed st [] (.const ``String [])) s
    let next := r.snoc e
    let _ := next.literalReductions (st.wf.snoc h)
    let arrays := next.arrays.map fun a => a.pushString (rule (st.wf.snoc h)) .here s
    pure (extend { st with literals, payloads } e h (some { next with arrays }))
  | .bytes bs =>
    let payloads := st.payloads.insert st.env.size (.inr bs)
    let a ← r.arrayTable st.resolve
    let C := a.code
    let ⟨⟨e, h⟩, hv⟩ ← byteArrayEntry C.nat C.list C.ofNat check infer C.byte C.array C.bytes bs
    let next := r.snoc e
    let bytes := a.map (.step .refl)
    let arrays := some (bytes.push .here bs (st.wf.snoc h) (by
      change _ = (C.map (.step .refl)).lit bs
      rw [Env.get_here, Entry.defValue_map, hv]
      simp [Acceleration.ByteArray.Code.map, Acceleration.ByteArray.Code.lit, Expr.byteArrayLit]))
    pure (extend { st with literals, payloads } e h (some { next with arrays }))

def prepare (add : State → Literal → Option State) (st : State) : EExpr → Option State
  | .natLit k => add st (.nat k)
  | .stringLit s => add st (.str s)
  | .byteArrayLit bs => add st (.bytes bs)
  | .app f a | .lam f a | .forallE f a => do prepare add (← prepare add st f) a
  | .letE t v b => do prepare add (← prepare add (← prepare add st t) v) b
  | .proj _ _ e => prepare add st e
  | .bvar _ | .sort _ | .const .. => pure st

structure Addition {ζ : Sigs} (E : Env ζ) where
  {sig : Sig}
  entry : Entry ζ sig
  wf : E ⊢ entry entry
  name : Lean.Name
  definition : Option (List Lean.Name × EExpr) := none

def Addition.mapExpr {ζ₁ ζ₂ : Sigs} {ℓ : Nat} (p : ζ₁ ≤ ζ₂)
    (t : Expr ζ₁ ℓ 0) : {r // r = t.map p} :=
  ⟨Source.apply (.rebase p) Subst.id t, Expr.subst_id (t.map p)⟩

def Addition.mapEntry {ζ₁ ζ₂ : Sigs} {sig : Sig} (p : ζ₁ ≤ ζ₂) :
    (e : Entry ζ₁ sig) → {r // r = e.map p}
  | .axiom t => ⟨.axiom (mapExpr p t).val, congrArg Entry.axiom (mapExpr p t).property⟩
  | .opaque t => ⟨.opaque (mapExpr p t).val, congrArg Entry.opaque (mapExpr p t).property⟩
  | .def t v => ⟨.def (mapExpr p t).val (mapExpr p v).val,
    congr(Entry.def $((mapExpr p t).property) $((mapExpr p v).property))⟩
  | e => ⟨e.map p, rfl⟩

def Addition.map {ζ₁ ζ₂ : Sigs} {E₁ : Erased (Env ζ₁)} {E₂ : Env ζ₂}
    (pre : Nonempty (Env.Prefix E₁.out E₂)) (a : Addition E₁.out) : Addition E₂ :=
  have p : ζ₁ ≤ ζ₂ := pre.elim fun h => h.sigs
  let ⟨entry, he⟩ := mapEntry p a.entry
  ⟨entry, he.symm ▸ pre.elim fun h => a.wf.map h, a.name, a.definition⟩

def install (st : State) (a : Addition st.env)
    (rule : ∀ {ζ} {E : Env ζ}, E ⊢ ok → [Shortcuts E] → Acceleration.Rule.Check E Option)
    (hint : Export.Hints := .opaque) :
    Option {next : State // Nonempty (Env.Prefix st.env next.env)} := do
  let table ← bindName st.table a.name (.const st.env.size)
  let next := extend { st with table } a.entry a.wf (hint := hint)
  let some value := a.definition | return ⟨next, ⟨.step .refl⟩⟩
  let numbers := next.numbers.bind fun r =>
    let _ := r.reductions next.wf
    r.register (rule next.wf) next.resolve a.name
  return ⟨{ next with
    numbers := numbers <|> next.numbers
    definitions := next.definitions.insert a.name value }, ⟨.step .refl⟩⟩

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

def stepInductive (st : State) (I : EInductive) (checker : (s : State) → TermChecker s.env) :
    Option {next : State // Nonempty (Env.Prefix st.env next.env)} := do
  let _ := checker st
  let result ← analyzeBlock st.env ⟨st.table, st.literals⟩
    (Intrinsic.project (headStep st.env) st.table) I st.definitions
  let .isTrue levels hwf := checkPreInductive st.wf result.pre | none
  let table ← bindBlock st.table result.bindings
  let next := extend { st with table } (.inductive (result.pre.withLevels levels)) hwf
  let _ := checker next
  checkBlockTypes next.env ⟨table, st.literals⟩ st.definitions
    (Intrinsic.project (headStep next.env) st.table) next.wf st.table I
  if I.types.any (·.name == ``Nat) then
    let numbers := do
      let η ← headAt next (.inductive Nat.sig) (← table.nat)
      pure (Numbers.empty next.env η)
    return ⟨{ next with numbers }, ⟨.step .refl⟩⟩
  pure ⟨next, ⟨.step .refl⟩⟩

end Metalean.Checker.Frontend.Intrinsic
