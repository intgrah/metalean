/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Check
public import Metalean.Checker.Fast.Acceleration.Verify
public import Metalean.Checker.Driver

@[expose] public section

namespace Metalean.Checker.Fast

open Lean (Name)
open Frontend (Table Binding)
open Driver (Declaration Declarations DriverM)

abbrev Outcome (P : Prop) := Option (Except IO.Error (Except Failure (PLift P)))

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
  bindings : List (Name × Binding)
  definition : Option (Name × List Name × Export.Expr)
  entry : FEntry
  hint : Export.Hints
  hex : EntryWF F entry
  wf : Justification F entry

inductive Change (F : FEnv) where
  | bind (name : Name) (b : Binding)
  | add (a : Addition F)

structure FState where
  F : FEnv
  hints : PArray Export.Hints
  accel : Registry F
  table : Table
  definitions : Export.Definitions
  pending : Std.Queue Pending
  /-- Soundness of the typechecker -/
  denotes : Pending.Satisfied pending → ∃ (ζ : Sigs) (E : Env ζ), EnvWF E ∧ FEnv.Denotes F E

def FState.initial : FState where
  F := ∅
  hints := ∅
  accel := {}
  table := ∅
  definitions := ∅
  pending := ∅
  denotes _ := ⟨.nil, .nil, .nil, .nil⟩

theorem FEnv.denotes_push {F : FEnv} {fe : FEntry}
    (hex : EntryWF F fe) (hwf : EntryWFSpec F fe) :
    (∃ (ζ : Sigs) (E : Env ζ), EnvWF E ∧ FEnv.Denotes F E) →
    ∃ (ζ : Sigs) (E : Env ζ), EnvWF E ∧ FEnv.Denotes (F.push fe) E
  | ⟨_, E, hE, hF⟩ =>
    have ⟨_, hden₀⟩ := hex hF
    have ⟨entry, hden, hwf'⟩ := hwf hF hE hden₀
    ⟨_, E.snoc entry, hE.snoc hwf', .snoc hF hden⟩

def FState.apply : (st : FState) → Change st.F → FState
  | ⟨F, hints, accel, table, definitions, pending, denotes⟩, .bind name b =>
    ⟨F, hints, accel, table.insert name b, definitions, pending, denotes⟩
  | ⟨F, hints, accel, table, definitions, pending, denotes⟩,
    .add ⟨bindings, definition, fe, hint, hex, wf⟩ =>
    {
      F := F.push fe
      hints := hints.push hint
      accel := accel.push fe
      table := bindings.foldl (fun t (name, b) => t.insert name b) table
      definitions := match definition with
        | some (name, d) => definitions.insert name d
        | none => definitions
      pending := wf.enqueue pending
      denotes h :=
        have ⟨hs, hwf⟩ := wf.split h
        FEnv.denotes_push hex hwf (denotes hs) }

def later {F : FEnv} {fe : FEntry} (ds : Declarations) (d : Declaration)
    (check : EIO Failure (PLift (EntryWFSpec F fe))) : BaseIO (Justification F fe) := do
  let task ← ds.pool.submit do
    let start ← IO.monoNanosNow
    let r ← check.toBaseIO
    match ← (ds.log d start).toBaseIO with
    | .ok () => pure (.ok r)
    | .error e => pure (.error e)
  pure (.later d.line task)

def checkLevelParams (lps : List Name) : Except Failure Unit := do
  if lps.eraseDups.length != lps.length then
    throw (.reject .duplicateLevelParam)

def FState.checkFresh (st : FState) (names : List Name) : Except Failure Unit := do
  if names.eraseDups.length != names.length then throw (.reject .duplicateName)
  if names.any st.table.contains then throw (.reject .duplicateName)

def stepAxiom (st : FState) (ds : Declarations) (d : Declaration) (c : Export.ConstantDecl) :
    EIO Failure (Change st.F) := do
  checkLevelParams c.levelParams
  let ⟨ft, ht⟩ ← translateClosed st.F st.table st.definitions c.levelParams st.hints st.accel c.type
  st.checkFresh [c.name]
  let wf ← later ds d (checkAxiom st.F st.hints st.accel c.levelParams.length ft).eval
  pure (.add ⟨[(c.name, .const st.F.size)], none, _, .opaque, EntryWF.axiom ht, wf⟩)

def stepDef (st : FState) (ds : Declarations) (d : Declaration) (c : Export.ConstantDecl)
    (value : Export.Expr) (hints : Export.Hints) : EIO Failure (Change st.F) := do
  checkLevelParams c.levelParams
  let (⟨ft, ht⟩, ⟨v, hv⟩) ←
    translateClosedPair st.F st.table st.definitions c.levelParams st.hints st.accel c.type value
  st.checkFresh [c.name]
  let wf ← later ds d (checkDef st.F st.hints st.accel c.levelParams.length ft v).eval
  pure (.add ⟨[(c.name, .const st.F.size)], some (c.name, c.levelParams, value), _, hints,
    EntryWF.def ht hv, wf⟩)

def stepOpaque (st : FState) (ds : Declarations) (d : Declaration) (c : Export.ConstantDecl)
    (value : Export.Expr) (requireProp : Bool) : EIO Failure (Change st.F) := do
  checkLevelParams c.levelParams
  let (⟨ft, ht⟩, v) ←
    translateClosedPair st.F st.table st.definitions c.levelParams st.hints st.accel c.type value
  st.checkFresh [c.name]
  let wf ← later ds d (checkOpaque st.F st.hints st.accel c.levelParams.length ft v requireProp).eval
  pure (.add ⟨[(c.name, .const st.F.size)], none, _, .opaque, EntryWF.opaque ht, wf⟩)

def stepQuot (st : FState) (name : Name) :
    Export.QuotKind → EIO Failure (Change st.F)
  | .type => do
    let some (.ind eqPos 0 _) := st.table.get? `Eq | throw (.reject .eqShape)
    st.checkFresh [name]
    let ⟨⟨hex⟩, ⟨hwf⟩⟩ ← checkQuot st.F eqPos
    pure (.add ⟨[(name, .quot st.F.size .type)], none, _, .opaque, hex, .now hwf⟩)
  | kind => do
    let some (.quot pos .type) := st.table.get? `Quot | throw (.reject .shape)
    st.checkFresh [name]
    pure (.bind name (.quot pos kind))

def stepInductive (st : FState) (ds : Declarations) (d : Declaration)
    (types : List Export.InductiveType) (ctors : List Export.Constructor) :
    EIO Failure (Change st.F) := do
  let result ← tryCatch (analyzeBlock st.F st.table st.hints st.accel
    types ctors st.definitions) (throw ∘ Frontend.blockFailure types)
  let bindings := result.bindings
  st.checkFresh (bindings.map (·.1))
  let ⟨I, hI⟩ ← result.pre.eval
  let wf ← later ds d (checkInductiveEntry st.F st.hints st.accel result.ι I).eval
  pure (.add ⟨bindings, none, _, .opaque, EntryWF.inductive (fI := I) hI, wf⟩)

def change (st : FState) (ds : Declarations) (d : Declaration) : EIO Failure (Change st.F) :=
  match d.decl with
  | .axiom c isUnsafe =>
    if isUnsafe then throw (.decline .unsafe) else stepAxiom st ds d c
  | .def c value safety hints =>
    if safety != .safe then throw (.decline .unsafe)
    else stepDef st ds d c value hints
  | .theorem c value => stepOpaque st ds d c value true
  | .opaque c value isUnsafe =>
    if isUnsafe then throw (.decline .unsafe) else stepOpaque st ds d c value false
  | .quot name => do stepQuot st name (← Frontend.quotKind name)
  | .inductive types ctors => stepInductive st ds d types ctors

def Pending.result (p : Pending) : DriverM (PLift p.P) := do
  match ← IO.wait p.task with
  | none => throwThe IO.Error (.userError s!"line {p.line}: check abandoned")
  | some (.error e) => throwThe IO.Error e
  | some (.ok (.error f)) => throw ⟨p.line, f⟩
  | some (.ok (.ok h)) => pure h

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
    DriverM {F : FEnv // ∃ (ζ : Sigs) (E : Env ζ), EnvWF E ∧ FEnv.Denotes F E} := do
  let mut st := FState.initial
  for d in ds do
    match ← (change st ds d).toBaseIO with
    | .error f =>
      discard (settle st.pending true)
      throw ⟨d.line, f⟩
    | .ok c =>
      let start ← IO.monoNanosNow
      let logNow := c matches .bind ..
      st := st.apply c
      st := { st with accel := ← d.check (verifyAccel st.F st.hints st.table d.decl.name
        (st.F.size - 1) st.accel) }
      if logNow then ds.log d start
      let ⟨pending, h, _⟩ ← settle st.pending false
      st := { st with pending, denotes := st.denotes ∘ h }
  let ⟨_, _, h⟩ ← settle st.pending true
  pure ⟨st.F, st.denotes (h rfl)⟩

end Metalean.Checker.Fast
