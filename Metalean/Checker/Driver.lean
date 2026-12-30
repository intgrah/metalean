/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Parser
public import Std.Sync.Channel

@[expose] public section

namespace Metalean.Checker.Driver

structure Options where
  input : System.FilePath
  verbose : Bool := false
  jobs : Nat := 8

inductive Status where
  | reject
  | decline
deriving Repr

structure Diagnostic where
  line : Nat
  status : Status
  message : Option String := none

abbrev DriverM := ExceptT Diagnostic IO

def progressEvery : Nat := 4096

structure Declaration extends Export.Position where
  decl : EEntry Export.ExprRef

def reject {α : Type} (line : Nat) : DriverM α :=
  throw { line, status := .reject }

def close {α : Type} (channel : Std.CloseableChannel.Sync α) : IO Unit := do
  match ← channel.close.toBaseIO with
  | .ok () | .error .alreadyClosed => pure ()
  | .error e => throw (.userError s!"{e}")

def shutdown {α : Type} (channel : Std.CloseableChannel.Sync α) : IO Unit := do
  close channel
  for _ in channel do
    pure ()

structure Pool where
  workers : Nat
  queue : Std.CloseableChannel.Sync (BaseIO Unit)

def Pool.start (workers : Nat) : BaseIO Pool := do
  let queue : Std.CloseableChannel.Sync (BaseIO Unit) ←
    Std.CloseableChannel.Sync.new (some (16 * workers))
  for _ in [0:workers] do
    discard <| IO.asTask (prio := .dedicated) do
      for job in queue do
        job
  pure ⟨workers, queue⟩

def Pool.submit {α : Type} [Nonempty α] (p : Pool) (act : BaseIO α) :
    BaseIO (Task (Option α)) := do
  let promise ← IO.Promise.new
  discard (p.queue.send (do promise.resolve (← act))).toBaseIO
  pure promise.result?

structure Declarations where
  verbose : Bool
  pool : Pool
  reader : Export.Reader

def Declarations.read (ds : Declarations) (reader : Export.Reader) (base : Export.Source)
    (threshold : Option Nat := none) : IO (Export.Batch base) := do
  if !ds.verbose then return ← reader.readRanges base threshold
  let file ← reader.read base none fun line => do
    if line % progressEvery == 0 then IO.eprint s!"\rscanned {line} lines"
  IO.eprintln s!"\rscanned {file.entries.size} declarations"
  return file

def checkParse (error? : Option Export.ParseError) : DriverM Unit := do
  if let some e := error? then throw ⟨e.line, .reject, some e.message⟩

def millis (ns : Nat) : String :=
  let micros := toString (ns / 1000 % 1000)
  s!"{ns / 1000000}.{"".pushn '0' (3 - micros.length)}{micros}ms"

instance : ForIn DriverM Export.File Declaration where
  forIn ds init f := do
    let mut acc := init
    for (line, e) in ds.entries, i in [:ds.entries.size] do
      match ← f ⟨⟨line, i + 1, ds.entries.size⟩, e⟩ acc with
      | .done a => return a
      | .yield a => acc := a
    return acc

def Declarations.log (ds : Declarations) (d : Declaration) (start : Nat) : IO Unit := do
  if ds.verbose then
    IO.eprint s!"{d.index}/{d.total} {d.decl.name} {millis ((← IO.monoNanosNow) - start)}\n"

def checkSequential {σ : Type} (initial : σ) (step : σ → EEntry → Option σ)
    (ds : Declarations) : DriverM σ := do
  let file := (← ds.read ds.reader .empty).toFile
  let mut st := initial
  for d in file do
    let start ← IO.monoNanosNow
    let some e := file.source.entry d.decl | reject d.line
    let some next := step st e | reject d.line
    st := next
    ds.log d start
  checkParse file.error?
  return st

def pipeline (opts : Options) (check : Declarations → DriverM Unit) : DriverM Unit := do
  let reader ← Export.Reader.start opts.input
  let pool ← Pool.start (max opts.jobs 1)
  try check ⟨opts.verbose, pool, reader⟩
  finally shutdown pool.queue

def exitCode : Status → UInt32
  | .reject => 1
  | .decline => 2

def run {σ : Type} (opts : Options) (check : Declarations → DriverM σ) : IO UInt32 := do
  try
    match ← (pipeline opts (discard ∘ check)).run with
    | .ok () => pure 0
    | .error ⟨line, f, message⟩ =>
      IO.eprintln s!"line {line}: {message.getD (reprStr f)}"
      IO.println (repr f)
      pure (exitCode f)
  catch e =>
    IO.eprintln e
    pure 3

end Metalean.Checker.Driver
