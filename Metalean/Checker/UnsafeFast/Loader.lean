/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Driver
public import Metalean.Checker.UnsafeFast.Acceleration.Literal.Verify
public import Metalean.Checker.UnsafeFast.Check

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open Frontend (Table Binding checkDistinctNames)
open Driver (Declaration Declarations DriverM)

abbrev Outcome (P : Prop) := Option (Except IO.Error (Except Driver.Diagnostic (PLift P)))

structure Pending where
  line : Nat
  P : Prop
  task : Task (Outcome P)

def Pending.Satisfied (q : Std.Queue Pending) : Prop :=
  (∀ p ∈ q.dList, p.P) ∧ ∀ p ∈ q.eList, p.P

inductive Justification (F : FEnv) (fe : FEntry) where
  | now (h : EntryWFSpec F fe)
  | later (line : Nat) (task : Task (Outcome (EntryWFSpec F fe)))

def Justification.enqueue {F : FEnv} {fe : FEntry} (pending : Std.Queue Pending) :
    Justification F fe → Std.Queue Pending
  | .now _ => pending
  | .later line task => ⟨⟨line, _, task⟩ :: pending.eList, pending.dList⟩

theorem Justification.split {F : FEnv} {fe : FEntry} {pending : Std.Queue Pending}
    (j : Justification F fe)
    (hs : Pending.Satisfied (j.enqueue pending)) :
    Pending.Satisfied pending ∧ EntryWFSpec F fe := by
  cases j with
  | now h => exact ⟨hs, h⟩
  | later _ _ =>
    have ⟨h, ht⟩ := List.forall_mem_cons.mp hs.2
    exact ⟨⟨hs.1, ht⟩, h⟩

structure Addition (F : FEnv) where
  bindings : List (Lean.Name × Binding)
  definition : Option (Lean.Name × List Lean.Name × EExpr)
  entry : FEntry
  hint : Export.Hints
  hex : EntryWF F entry
  wf : Justification F entry

inductive Change (F : FEnv) where
  | bind (name : Lean.Name) (b : Binding)
  | add (a : Addition F)

structure FState where
  F : FEnv
  hints : PArray Export.Hints
  accel : Registry F
  table : Table
  definitions : Export.Definitions
  pending : Std.Queue Pending
  /-- Soundness of the typechecker -/
  denotes : Pending.Satisfied pending → ∃ (ζ : Sigs) (E : Env ζ), E ⊢ ok ∧ FEnv.Denotes F E

def FState.initial : FState where
  F := ∅
  hints := ∅
  accel := {}
  table := {}
  definitions := {}
  pending := ∅
  denotes _ := ⟨.nil, .nil, .nil, .nil⟩

theorem FEnv.denotes_push {F : FEnv} {fe : FEntry}
    (hex : EntryWF F fe) (hwf : EntryWFSpec F fe) :
    (∃ (ζ : Sigs) (E : Env ζ), E ⊢ ok ∧ FEnv.Denotes F E) →
    ∃ (ζ : Sigs) (E : Env ζ), E ⊢ ok ∧ FEnv.Denotes (F.push fe) E
  | ⟨_, E, hE, hF⟩ =>
    have ⟨entry, hden⟩ := hex hF
    ⟨_, E.snoc entry, hE.snoc (hwf hF hE hden), .snoc hF hden⟩

def FState.apply : (st : FState) → Change st.F → FState
  | ⟨F, hints, accel, table, definitions, pending, denotes⟩, .bind name b =>
    ⟨F, hints, accel, table.insert name b, definitions, pending, denotes⟩
  | ⟨F, hints, accel, table, definitions, pending, denotes⟩,
    .add ⟨bindings, definition, fe, hint, hex, wf⟩ =>
    {
      F := F.push fe
      hints := hints.push hint false
      accel := accel.push fe
      table := bindings.foldl (fun t (name, b) => t.insert name b) table
      definitions := match definition with
        | some (name, d) => definitions.insert name d
        | none => definitions
      pending := wf.enqueue pending
      denotes h :=
        have ⟨hs, hwf⟩ := wf.split h
        FEnv.denotes_push hex hwf (denotes hs) }

def checked {F : FEnv} {ℓ : Nat} {P : Prop} (d : Declaration) (check : CheckM F ℓ (PLift P)) :
    DriverM (PLift P) := do
  let some h ← check.eval.run | Driver.reject d.line
  pure h

def checkLocally (d : Declaration) : Bool :=
  match d.decl with
  | .axiom c _ => small 4 c.type
  | .def c v .. | .opaque c v _ | .theorem c v => small 4 c.type && small 4 v
  | .inductive .. | .quot .. => false
where
  small : Nat → EExpr → Bool
    | 0, _ => false
    | k + 1, .app a b | k + 1, .lam a b | k + 1, .forallE a b => small k a && small k b
    | k + 1, .letE t v b => small k t && small k v && small k b
    | k + 1, .proj _ _ a => small k a
    | _, _ => true

def later {F : FEnv} {fe : FEntry} (ds : Declarations) (d : Declaration)
    (check : DriverM (PLift (EntryWFSpec F fe))) : BaseIO (Justification F fe) := do
  let run := (do
    if !ds.verbose then return ← check.run
    let start ← IO.monoNanosNow
    let r ← check.run
    ds.log d start
    return r : IO _).toBaseIO
  if checkLocally d then
    match ← run with
    | .ok (.ok ⟨h⟩) => pure (.now h)
    | result => pure (.later d.line (.pure (some result)))
  else
    pure (.later d.line (← ds.pool.submit run))

def FState.checkFresh (st : FState) (names : List Lean.Name) : Option Unit := do
  checkDistinctNames names
  if names.any st.table.contains then failure

def stepAxiom (st : FState) (ds : Declarations) (d : Declaration) (c : EConst) :
    OptionT BaseIO (Change st.F) := do
  checkDistinctNames c.levelParams
  let ⟨ft, ht⟩ ← translateClosed st.F st.table st.definitions c.levelParams c.type
  st.checkFresh [c.name]
  let wf ← later ds d (checked d (checkAxiom st.F st.hints st.accel c.levelParams.length ft))
  pure (.add ⟨[(c.name, .const st.F.size)], none, _, .opaque, EntryWF.axiom ht, wf⟩)

def stepDef (st : FState) (ds : Declarations) (d : Declaration) (c : EConst)
    (value : EExpr) (hints : Export.Hints) : OptionT BaseIO (Change st.F) := do
  checkDistinctNames c.levelParams
  let (⟨ft, ht⟩, translateValue) ←
    translateClosedPair st.F st.table st.definitions c.levelParams c.type value
  let ⟨v, hv⟩ ← translateValue
  st.checkFresh [c.name]
  let wf ← later ds d (checked d (checkDef st.F st.hints st.accel c.levelParams.length ft v))
  pure (.add ⟨[(c.name, .const st.F.size)], some (c.name, c.levelParams, value), _, hints,
    EntryWF.def ht hv, wf⟩)

def stepOpaque (st : FState) (ds : Declarations) (d : Declaration) (c : EConst)
    (value : EExpr) (requireProp : Bool) : OptionT BaseIO (Change st.F) := do
  checkDistinctNames c.levelParams
  let (⟨ft, ht⟩, translateValue) ←
    translateClosedPair st.F st.table st.definitions c.levelParams c.type value
  st.checkFresh [c.name]
  let check := checkOpaque st.F st.hints st.accel c.levelParams.length ft
  let wf ← later ds d do
    let some v ← translateValue.run | Driver.reject d.line
    checked d (check v requireProp)
  pure (.add ⟨[(c.name, .const st.F.size)], none, _, .opaque, EntryWF.opaque ht, wf⟩)

def stepQuot (st : FState) (name : Lean.Name) :
    Export.QuotKind → OptionT BaseIO (Change st.F)
  | .type => do
    let some eqPos := st.table.eqInd | failure
    st.checkFresh [name]
    let ⟨⟨hex⟩, ⟨hwf⟩⟩ ← checkQuot st.F eqPos
    pure (.add ⟨[(name, .quot st.F.size .type)], none, _, .opaque, hex, .now hwf⟩)
  | kind => do
    let some pos := st.table.quotPrerequisite kind | failure
    st.checkFresh [name]
    pure (.bind name (.quot pos kind))

def stepInductive (st : FState) (ds : Declarations) (d : Declaration) (eI : EInductive) :
    OptionT BaseIO (Change st.F) := do
  for ty in eI.types do
    let t ← translateClosed st.F st.table st.definitions ty.levelParams ty.type
    discard (inferSortedLevel st.F ty.levelParams.length st.hints st.accel #[] t.val).eval
  let result ← analyzeBlock st.F st.table st.hints st.accel eI st.definitions
  let bindings := result.bindings
  st.checkFresh (bindings.map (·.1))
  let ⟨I, hI⟩ ← result.pre.eval
  let wf ← later ds d (checked d (checkInductiveEntry st.F st.hints st.accel result.ι I))
  pure (.add ⟨bindings, none, _, .opaque, EntryWF.inductive (fI := I) hI, wf⟩)

def change (st : FState) (ds : Declarations) (d : Declaration) : OptionT BaseIO (Change st.F) :=
  Frontend.dispatch (stepAxiom st ds d) (stepDef st ds d) (stepOpaque st ds d)
    (stepQuot st) (stepInductive st ds d) d.decl

def Pending.result (p : Pending) : DriverM (PLift p.P) := do
  match ← IO.wait p.task with
  | none => throwThe IO.Error (.userError s!"line {p.line}: check abandoned")
  | some (.error e) => throwThe IO.Error e
  | some (.ok r) => liftExcept r

def settle (pending : Std.Queue Pending) (wait : Bool) :
    DriverM {q : Std.Queue Pending //
      (Pending.Satisfied q → Pending.Satisfied pending) ∧ (wait → Pending.Satisfied pending)} :=
  go ⟨pending, id⟩
where
  go : {q : Std.Queue Pending // Pending.Satisfied q → Pending.Satisfied pending} →
      DriverM {q : Std.Queue Pending //
        (Pending.Satisfied q → Pending.Satisfied pending) ∧ (wait → Pending.Satisfied pending)}
    | ⟨⟨[], []⟩, h⟩ => pure ⟨⟨[], []⟩, h, fun _ => h (by simp [Pending.Satisfied])⟩
    | ⟨⟨p :: ps, []⟩, h⟩ =>
      go ⟨⟨[], (p :: ps).reverse⟩, fun hs =>
        h ⟨by simp, fun o ho => hs.1 o (List.mem_reverse.mpr ho)⟩⟩
    | ⟨⟨es, p :: ps⟩, h⟩ => do
      if hw : wait = false then
        unless ← IO.hasFinished p.task do
          return ⟨⟨es, p :: ps⟩, h, by simp [hw]⟩
      let ⟨hp⟩ ← p.result
      go ⟨⟨es, ps⟩, fun hs => h ⟨List.forall_mem_cons.mpr ⟨hp, hs.1⟩, hs.2⟩⟩
termination_by q => q.val.dList.length + 2 * q.val.eList.length

def check (ds : Declarations) :
    DriverM {F : FEnv // ∃ (ζ : Sigs) (E : Env ζ), E ⊢ ok ∧ FEnv.Denotes F E} := do
  let mut st := FState.initial
  for d in ds do
    let some c ← (change st ds d).run | do
      discard (settle st.pending true)
      Driver.reject d.line
    let start ← IO.monoNanosNow
    let logNow := c matches .bind ..
    st := st.apply c
    if let some accel ← (verifyOp st.F st.hints st.table st.accel
        (st.F.size - 1) d.decl.name).run then
      st := { st with accel }
    else
      IO.eprintln s!"warning: {d.decl.name}: is not verifiable"
    if logNow then ds.log d start
    let ⟨pending, h, _⟩ ← settle st.pending false
    st := { st with pending, denotes := st.denotes ∘ h }
  let ⟨_, _, h⟩ ← settle st.pending true
  pure ⟨st.F, st.denotes (h rfl)⟩

end Metalean.Checker.UnsafeFast
