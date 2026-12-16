/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Inductive
public import Metalean.Frontend.Slow.Projection
public import Metalean.Frontend.Slow.Translate

@[expose] public section

namespace Metalean.Frontend.Slow

open Lean (Name)
open Checker.Slow

structure State where
  {ζ : Sigs}
  env : Env ζ
  wf : EnvWF env
  table : Table := ∅
  definitions : Export.Definitions := ∅

def State.initial : State where
  env := .nil
  wf := .nil

def checkLevelParams (lps : List Name) : Except Failure Unit := do
  if lps.eraseDups.length != lps.length then
    throw (.reject .duplicateLevelParam)

def bind (st : State) (name : Name) (b : Binding) : Except Failure Table := do
  if st.table.contains name then
    throw (.reject .duplicateName)
  else
    pure (st.table.insert name b)

def extend (st : State) {sig : Sig} (entry : Entry st.ζ sig)
    (hwf : EntryWF st.env entry) : State where
  ζ := st.ζ.snoc sig
  env := st.env.snoc entry
  wf := st.wf.snoc hwf
  table := st.table
  definitions := st.definitions

def translateClosed (st : State) (lps : List Name) (e : Export.Expr) :
    Except Failure (Expr st.ζ lps.length 0) :=
  translate st.env st.table lps (project st.env st.table) .nil Scope.empty e

def stepConst (st : State) (c : Export.ConstantDecl) {kind : ConstKind}
    (check : (t : Expr st.ζ c.levelParams.length 0) → (u : Level c.levelParams.length) →
      st.env[.nil] ⊢ t : .sort u →
      Except Failure {entry : Entry st.ζ (.const kind c.levelParams.length) // EntryWF st.env entry}) :
    Except Failure State := do
  checkLevelParams c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let table ← bind st c.name (.const st.ζ.length)
  let .isTrue u ht := checkIsType st.wf .nil t | throw (.reject .notSort)
  let ⟨entry, hwf⟩ ← check t u ht
  pure (extend { st with table } entry hwf)

def stepOpaque (st : State) (c : Export.ConstantDecl) (value : Export.Expr)
    (requireProp : Bool) : Except Failure State :=
  stepConst st c fun t u ht => do
    let e ← translateClosed st c.levelParams value
    if requireProp ∧ u ≠ .zero then throw (.reject .nonPropTheorem)
    let .isTrue he := checkAgainst st.wf .nil e t ⟨u, ht⟩ | throw (.reject .illTyped)
    pure ⟨.opaque t, .opaque he ⟨u, ht⟩⟩

def stepQuot (st : State) (c : Export.ConstantDecl) : Export.QuotKind → Except Failure State
  | .type => do
    let some (.ind pos 0) := st.table.get? `Eq | throw (.reject .eqShape)
    let some ⟨.inductive ι, η⟩ := st.ζ.lookup pos | throw (.reject .eqShape)
    if hsig : ι = Eq.sig then
      let eqHead : Head st.ζ (.inductive Eq.sig) := hsig ▸ η
      let ⟨hblock⟩ ← guardProofOr ((st.env.get eqHead).block = Eq.block) (.reject .eqShape)
      let table ← bind st c.name (.quot st.ζ.length .type)
      pure (extend { st with table } (.quot eqHead) (.quot hblock))
    else throw (.reject .eqShape)
  | kind => do
    let some (.quot pos .type) := st.table.get? `Quot | throw (.reject .shape)
    let table ← bind st c.name (.quot pos kind)
    pure { st with table }

def stepInductive (st : State) (types : List Export.InductiveType)
    (ctors : List Export.Constructor) (recNames : List Name) : Except Failure State := do
  let result ← tryCatch (analyzeBlock st.env st.table (project st.env st.table)
    types ctors recNames st.definitions) (throw ∘ blockFailure types)
  let mut table := st.table
  for (name, binding) in result.bindings do
    if table.contains name then throw (.reject .duplicateName)
    table := table.insert name binding
  let .isTrue levels hwf := checkPreInductive st.wf result.pre | throw (.reject .invalidInductive)
  pure (extend { st with table } (.inductive (result.pre.withLevels levels)) hwf)

def step (st : State) : Export.Decl → Except Failure State
  | .axiom c false => stepConst st c fun t u ht => pure ⟨.axiom t, .axiom ⟨u, ht⟩⟩
  | .def c value .safe _ => do
    let next ← stepConst st c fun t u ht => do
      let e ← translateClosed st c.levelParams value
      let .isTrue he := checkAgainst st.wf .nil e t ⟨u, ht⟩ | throw (.reject .illTyped)
      pure ⟨.def t e, .def ⟨u, ht⟩ he⟩
    pure { next with definitions := st.definitions.insert c.name (c.levelParams, value) }
  | .theorem c value => stepOpaque st c value true
  | .opaque c value false => stepOpaque st c value false
  | .quot c kind => stepQuot st c kind
  | .inductive types ctors recNames => stepInductive st types ctors recNames
  | .axiom .. | .def .. | .opaque .. => throw (.decline .unsafe)

end Metalean.Frontend.Slow
