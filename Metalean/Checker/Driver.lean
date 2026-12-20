/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Export.Stream
public import Std.Sync.Channel

@[expose] public section

namespace Metalean.Checker.Driver

open Export (Decl Lines Record RefCounts Tables)

structure Options where
  input : System.FilePath
  verbose : Bool := false
  jobs : Nat := 8

inductive Status where
  | reject
  | decline
  | malformed
deriving Repr

structure Diagnostic where
  line : Nat
  status : Status

abbrev DriverM := ExceptT Diagnostic IO

def progressEvery : Nat := 4096

structure Declaration where
  index : Nat
  line : Nat
  decl : Decl

def Declaration.isUnsafe (d : Declaration) : Bool :=
  match d.decl with
  | .axiom _ u | .opaque _ _ u => u
  | .def _ _ safety _ => safety != .safe
  | .inductive types _ => types.any (·.isUnsafe)
  | .theorem .. | .quot .. => false

def reject {α : Type} (line : Nat) : DriverM α :=
  throw ⟨line, .reject⟩

def Declaration.unsupportedLiteral (d : Declaration) (nat str bytes : Bool) : Bool :=
  match d.decl with
  | .axiom c _ => go c.type
  | .def c v .. | .opaque c v _ | .theorem c v => go c.type || go v
  | .inductive types ctors => types.any (go ·.type) || ctors.any (go ·.type)
  | .quot _ => false
where
  go : Export.Expr → Bool
    | .natLit _ => !nat
    | .stringLit _ => !str
    | .byteArrayLit _ => !bytes
    | .app f a | .lam f a | .forallE f a => go f || go a
    | .letE t v b => go t || go v || go b
    | .proj _ _ e => go e
    | .bvar _ | .sort _ | .const .. => false

def Declaration.failed {α : Type} (d : Declaration) (nat str bytes : Bool) : DriverM α :=
  if d.isUnsafe || (!(nat && str && bytes) && d.unsupportedLiteral nat str bytes) then
    throw ⟨d.line, .decline⟩
  else reject d.line

def produce (lines : Lines) (refs : RefCounts) (malformedLine : Option Nat)
    (channel : Std.CloseableChannel.Sync Declaration) : DriverM Unit := do
  let mut tables : Tables := {}
  let mut refs := refs
  let mut index := 0
  for line in lines do
    if malformedLine == some line.number then throw ⟨line.number, .malformed⟩
    let .ok r := Record.parse line.bytes | throw ⟨line.number, .malformed⟩
    let .ok (t, decl) := tables.resolve r
      | if r matches .expr _ "byteArrayVal" _ then reject line.number
        else throw ⟨line.number, .malformed⟩
    let some (t, remaining) := t.evict refs r | throw ⟨line.number, .malformed⟩
    tables := t
    refs := remaining
    if let some decl := decl then
      index := index + 1
      let d : Declaration := ⟨index, line.number, decl⟩
      if (← (channel.send d).toBaseIO) matches .error .closed then break

def close {α : Type} (channel : Std.CloseableChannel.Sync α) : IO Unit := do
  match ← channel.close.toBaseIO with
  | .ok () | .error .alreadyClosed => pure ()
  | .error e => throw (.userError s!"{e}")

def shutdown {α : Type} (channel : Std.CloseableChannel.Sync α) : IO Unit := do
  close channel
  for _ in channel do
    pure ()

structure Pool where
  queue : Std.CloseableChannel.Sync (BaseIO Unit)

def Pool.start (workers : Nat) : BaseIO Pool := do
  let queue : Std.CloseableChannel.Sync (BaseIO Unit) ← Std.CloseableChannel.Sync.new (some workers)
  for _ in [0:workers] do
    discard <| IO.asTask (prio := .dedicated) do
      for job in queue do
        job
  pure ⟨queue⟩

def Pool.submit {α : Type} [Nonempty α] (p : Pool) (act : BaseIO α) :
    BaseIO (Task (Option α)) := do
  let promise ← IO.Promise.new
  discard (p.queue.send (do promise.resolve (← act))).toBaseIO
  pure promise.result?

structure Declarations where
  total : Nat
  verbose : Bool
  pool : Pool
  channel : Std.CloseableChannel.Sync Declaration

def millis (ns : Nat) : String :=
  let micros := toString (ns / 1000 % 1000)
  s!"{ns / 1000000}.{"".pushn '0' (3 - micros.length)}{micros}ms"

instance : ForIn DriverM Declarations Declaration where
  forIn ds init f := forIn ds.channel init f

def Declarations.log (ds : Declarations) (d : Declaration) (start : Nat) : IO Unit := do
  if ds.verbose then
    IO.eprint s!"{d.index}/{ds.total} {d.decl.name} {millis ((← IO.monoNanosNow) - start)}\n"

def pipeline (opts : Options) (check : Declarations → DriverM Unit) : DriverM Unit := do
  let handle ← IO.FS.Handle.mk opts.input .read
  let lines : Lines := ⟨handle⟩
  let ⟨total, refs, malformedLine⟩ ← lines.scan fun line => do
    if opts.verbose && line % progressEvery == 0 then IO.eprint s!"\rscanned {line} lines"
  if opts.verbose && malformedLine.isNone then IO.eprintln s!"\rscanned {total} declarations"
  handle.rewind
  let channel ← Std.CloseableChannel.Sync.new (some 1024)
  let producer ← IO.asTask (prio := .dedicated) do
    try (produce lines refs malformedLine channel).run finally close channel
  let pool ← Pool.start (max opts.jobs 1)
  let checked : Except Diagnostic Unit ←
    try (check ⟨total, opts.verbose, pool, channel⟩ |>.run : IO _)
    finally
      shutdown pool.queue
      shutdown channel
  let parsed : Except Diagnostic Unit ← (IO.ofExcept (← IO.wait producer) : IO _)
  match parsed, checked with
  | .ok (), .ok () => pure ()
  | .error p, .error c => throw (if c.line < p.line then c else p)
  | .error e, .ok () | .ok (), .error e => throw e

def exitCode : Status → UInt32
  | .reject => 1
  | .decline => 2
  | .malformed => 3

def run (opts : Options) (check : Declarations → DriverM Unit) : IO UInt32 := do
  try
    match ← (pipeline opts check).run with
    | .ok () => pure 0
    | .error ⟨line, f⟩ =>
      IO.eprintln s!"line {line}: {repr f}"
      IO.println (repr f)
      pure (exitCode f)
  catch e =>
    IO.eprintln e
    pure 3

end Metalean.Checker.Driver
