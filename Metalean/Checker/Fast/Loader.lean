/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Soundness

import Metalean.Meta.Judgement
import Std.Data.HashMap.Lemmas

@[expose] public section

namespace Metalean.Checker.Fast

open Driver (Declaration Declarations DriverM)

abbrev Outcome (P : Prop) := Option (Except IO.Error (Except Driver.Diagnostic (PLift P)))

structure Pending where
  line : Nat
  P : Prop
  task : Task (Outcome P)

def Pending.Satisfied (q : Std.Queue Pending) : Prop :=
  (∀ p ∈ q.dList, p.P) ∧ ∀ p ∈ q.eList, p.P

structure Job where
  line : Nat
  verify : CheckM Unit

judgement Chain (F : FEnv) : Array Job → FEnv → Prop where

  ──────────────────── nil
  Chain F #[] F

  Chain F jobs G
  source.Extends G.source
  ∀ (name : Lean.Name) (p : Nat), G.names[name]? = some p → names[name]? = some p
  ──────────────────── publish {jobs} {G : FEnv} {source : Export.Source}
    {names : Std.HashMap Lean.Name Nat}
  Chain F jobs { G with source, names }

  Chain F jobs G
  change G d = some c
  ──────────────────── push {jobs G} {d : Declaration} {c : Change}
  Chain F (jobs.push ⟨d.line, c.verify⟩) c.next

@[inline] def Caches.reset (s : Caches) : Caches :=
  if s.arena.nodes.size > 65536 then .empty else s

def Job.run (s : Caches) (j : Job) : Except Nat Caches := do
  let s := s.reset
  let .ok () s := j.verify.run s | throw j.line
  return s

def runBatch (jobs : Array Job) : Except Nat Caches :=
  jobs.foldlM Job.run .empty

theorem Chain.checked {F H : FEnv} {jobs : Array Job} {s₁ s₂ : Caches}
    (h : Chain F jobs H) (hf : F.Checked s₁) (hr : runBatch jobs = .ok s₂) :
    H.Checked s₂ := by
  induction h generalizing s₂ with
  | nil =>
    cases hr
    exact .reset hf
  | publish _ hs hn ih => exact (ih hr).publish hs hn
  | @push jobs _ d c _ hc ih =>
    rw [runBatch, Array.foldlM_push] at hr
    generalize hs : jobs.foldlM Job.run .empty = r at hr
    cases r with
    | error => cases hr
    | «ok» s =>
      change Job.run s ⟨d.line, c.verify⟩ = .ok s₂ at hr
      dsimp only [Job.run] at hr
      split at hr
      · next s' hv =>
        cases hr
        refine .snoc ?_ hc hv
        unfold Caches.reset
        split
        · exact .reset (ih hs)
        exact ih hs
      cases hr

def checked (jobs : Array Job) :
    DriverM (PLift (∃ s, runBatch jobs = .ok s)) := do
  match h : runBatch jobs with
  | .error line => Driver.reject line
  | .ok s => return ⟨s, h⟩

def later (ds : Declarations) (d : Declaration) (jobs : Array Job) :
    BaseIO (Task (Outcome (∃ s, runBatch jobs = .ok s))) := do
  let run := (do
    if !ds.verbose then return ← (checked jobs).run
    let start ← IO.monoNanosNow
    let r ← (checked jobs).run
    ds.log d start
    return r : IO _).toBaseIO
  if ds.pool.workers == 1 then return .pure (some (← run))
  ds.pool.submit run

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

structure FState where
  F : FEnv
  jobs : Array Job
  pending : Std.Queue Pending
  valid : Pending.Satisfied pending → ∃ G s, FEnv.Checked G s ∧ Chain G jobs F

def FState.flush (ds : Declarations) (d : Declaration) (st : FState) : DriverM FState := do
  let task ← later ds d st.jobs
  let q : Std.Queue Pending := ⟨⟨d.line, _, task⟩ :: st.pending.eList, st.pending.dList⟩
  let ⟨pending, h, _⟩ ← settle q false
  return ⟨st.F, #[], pending, fun hs =>
    have ⟨hd, he⟩ := h hs
    have ⟨⟨s₂, hv⟩, ht⟩ := List.forall_mem_cons.mp he
    have ⟨_, _, hg, hc⟩ := st.valid ⟨hd, ht⟩
    ⟨st.F, s₂, hc.checked hg hv, .nil⟩⟩

def Positions (names : Std.HashMap Lean.Name Nat) :=
  {m : Std.HashMap Lean.Name Nat //
    ∀ (name : Lean.Name) (p : Nat), names[name]? = some p → m[name]? = some p}

@[inline] def Positions.insert {names : Std.HashMap Lean.Name Nat} (m : Positions names)
    (k : Lean.Name) : Positions names :=
  ⟨m.val.insertIfNew k m.val.size, by
    intro name p h
    have hm := m.property name p h
    rw [Std.HashMap.getElem?_insertIfNew, ite_eq_right]
    · exact hm
    intro ⟨he, hn⟩
    cases eq_of_beq he
    exact hn (Std.HashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hm))⟩

def positions (names : Std.HashMap Lean.Name Nat) (file : Export.File) :
    Positions names := Id.run do
  let mut m : Positions names := ⟨names, fun _ _ => id⟩
  for (_, e) in file.entries do
    match e with
    | .inductive I =>
      for t in I.types do m := m.insert t.name
      for t in I.types do
        for name in t.ctors do m := m.insert name
      for r in I.recs do m := m.insert r.name
    | _ => m := m.insert e.name
  return m

def FState.submit (st : FState) (ds : Declarations) (file : Export.Batch st.F.source) :
    DriverM FState := do
  let ⟨names, hn⟩ := positions st.F.names file.toFile
  let F := { st.F with source := file.source, names }
  let batch := min 512 (max 32 (file.entries.size / (2 * ds.pool.workers)))
  let mut st : FState := ⟨F, st.jobs, st.pending, fun hs =>
    have ⟨G, s, hg, h⟩ := st.valid hs
    ⟨G, s, hg, h.publish file.extendsBase hn⟩⟩
  for d in file.toFile do
    let some ⟨c, hc⟩ := (change st.F d).attach | do
      discard (settle st.pending true)
      discard (checked st.jobs)
      Driver.reject d.line
    st := ⟨c.next, st.jobs.push ⟨d.line, c.verify⟩, st.pending, fun hs =>
      have ⟨G, s, hg, h⟩ := st.valid hs
      ⟨G, s, hg, h.push hc⟩⟩
    if ds.verbose || st.jobs.size ≥ batch then
      st ← st.flush ds d
  return st

def FState.finish (st : FState) : DriverM {F : FEnv // F.Sound} := do
  let ⟨_, _, h⟩ ← settle st.pending true
  let ⟨hv⟩ ← checked st.jobs
  return ⟨st.F, by
    have ⟨s, hr⟩ := hv
    have ⟨_, _, hg, hc⟩ := st.valid (h rfl)
    exact (hc.checked hg hr).sound⟩

def check (ds : Declarations) : DriverM {F : FEnv // F.Sound} := do
  let F : FEnv := { source := .empty, names := ∅ }
  let mut st : FState := ⟨F, #[], ∅, fun _ => ⟨F, .empty, .nil _ _, .nil⟩⟩
  let mut reader := ds.reader
  let mut error? := none
  repeat
    let n := st.F.source.code.size
    let threshold := if ds.pool.workers == 1 then none else some (n + max 131072 (n / 2))
    let file ← ds.read reader st.F.source threshold
    st ← st.submit ds file
    let some next := file.next | do
      error? := file.error?
      break
    reader := next
  let r ← st.finish
  Driver.checkParse error?
  return r

end Metalean.Checker.Fast
