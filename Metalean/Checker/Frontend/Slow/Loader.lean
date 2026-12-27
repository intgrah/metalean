/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Driver
public import Metalean.Checker.Shared.Inductive
public import Metalean.Checker.Slow.Infer
public import Metalean.Checker.Frontend.Intrinsic.Projection
public import Metalean.Checker.Frontend.Intrinsic.Translate
public import Metalean.Checker.Frontend.Slow.Whnf

@[expose] public section

namespace Metalean.Checker.Frontend.Slow

open Checker.Slow
open Intrinsic

structure State where
  {ζ : Sigs}
  env : Env ζ
  wf : env ⊢ ok
  table : Table := {}
  definitions : Export.Definitions := {}

def State.initial : State where
  env := .nil
  wf := .nil

def extend (st : State) {sig : Sig} (entry : Entry st.ζ sig)
    (hwf : st.env ⊢ entry entry) : State where
  ζ := st.ζ.snoc sig
  env := st.env.snoc entry
  wf := st.wf.snoc hwf
  table := st.table
  definitions := st.definitions

def translateClosed (st : State) (lps : List Lean.Name) (e : EExpr) :
    Option (Expr st.ζ lps.length 0) :=
  translate st.env ⟨st.table, ∅⟩ st.definitions lps
    (Intrinsic.project (projectionStep st.env) st.table) .nil Scope.empty e

def stepConst (st : State) (c : EConst) {kind : ConstKind}
    (check : (t : Expr st.ζ c.levelParams.length 0) → (u : Level c.levelParams.length) →
      st.env[.nil] ⊢ t : .sort u →
      Option {entry : Entry st.ζ (.const kind c.levelParams.length) // st.env ⊢ entry entry}) :
    Option State := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let table ← bindName st.table c.name (.const st.env.size)
  let .isTrue u ht := checkIsType st.wf .nil t | none
  let ⟨entry, hwf⟩ ← check t u ht
  pure (extend { st with table } entry hwf)

def stepOpaque (st : State) (c : EConst) (value : EExpr)
    (requireProp : Bool) : Option State :=
  stepConst st c fun t u ht => do
    let e ← translateClosed st c.levelParams value
    if requireProp ∧ u ≠ .zero then none
    let .isTrue he := checkAgainst st.wf .nil e t ⟨u, ht⟩ | none
    pure ⟨.opaque t, .opaque he ⟨u, ht⟩⟩

def stepQuot (st : State) (name : Lean.Name) : Export.QuotKind → Option State
  | .type => do
    let pos ← st.table.eqInd
    let some ⟨.inductive ι, η⟩ := st.env.lookup pos | none
    if hsig : ι = Eq.sig then
      let eqHead : Head st.ζ (.inductive Eq.sig) := hsig ▸ η
      let ⟨hblock⟩ ← guardProof ((st.env.get eqHead).block = Eq.block)
      let table ← bindName st.table name (.quot st.env.size .type)
      pure (extend { st with table } (.init_quot eqHead) (.quot hblock))
    else none
  | kind => do
    let pos ← st.table.quotPrerequisite kind
    let table ← bindName st.table name (.quot pos kind)
    pure { st with table }

def stepInductive (st : State) (I : EInductive) : Option State := do
  let result ← analyzeBlock st.env ⟨st.table, ∅⟩
    (Intrinsic.project (projectionStep st.env) st.table) I st.definitions
  let table ← bindBlock st.table result.bindings
  let _ : Shared.TermChecker st.env := ⟨checkIsType, checkAgainst⟩
  let .isTrue levels hwf := Shared.checkPreInductive st.wf result.pre | none
  let next := extend { st with table } (.inductive (result.pre.withLevels levels)) hwf
  let _ : Shared.TermChecker next.env := ⟨checkIsType, checkAgainst⟩
  checkBlockTypes next.env ⟨table, ∅⟩ st.definitions
    (Intrinsic.project (projectionStep next.env) st.table) next.wf st.table I
  pure next

def step (st : State) (entry : EEntry) : Option State :=
  dispatch stepAxiom stepDef (stepOpaque st) (stepQuot st) (stepInductive st) entry
where
  stepAxiom (c : EConst) : Option State :=
    stepConst st c fun t u ht => pure ⟨.axiom t, .axiom ⟨u, ht⟩⟩
  stepDef (c : EConst) (value : EExpr) (_ : Export.Hints) : Option State := do
    let next ← stepConst st c fun t u ht => do
      let e ← translateClosed st c.levelParams value
      let .isTrue he := checkAgainst st.wf .nil e t ⟨u, ht⟩ | none
      pure ⟨.def t e, .def ⟨u, ht⟩ he⟩
    pure { next with definitions := st.definitions.insert c.name (c.levelParams, value) }

def check := Driver.checkSequential State.initial step (supportsLiterals := false)

end Metalean.Checker.Frontend.Slow
