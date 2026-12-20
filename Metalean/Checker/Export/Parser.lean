/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Basic
import LeanExport.Scan.Scanner
import Std.Data.HashMap.Basic

namespace Metalean.Checker.Export

open Lean (Name)
open LeanExport.Scan

public structure Position where
  line : Nat
  index : Nat
  total : Nat

public inductive ParseError where
  | invalid (line : Nat) (message : String)
  | malformed (line : Nat) (message : String)

def scanError (line : Nat) (start : USize) (e : ScanErr) : ParseError :=
  let message := ScanErr.render { e with offset := e.offset - start.toNat }
  match e.what with
  | .badUtf8 | .badSurrogate | .badByteArrayVal | .badNatVal => .invalid line message
  | _ => .malformed line message

structure Records where
  handle : IO.FS.Handle

inductive Record where
  | line (number : Nat) (value : LineRec)
  | error (e : ParseError)

instance {m : Type → Type} [Monad m] [MonadLiftT IO m] : ForIn m Records Record where
  forIn records init f := do
    let mut buf : ByteArray := ∅
    let mut start : USize := 0
    let mut number := 1
    let mut acc := init
    let mut eof := false
    repeat
      if start < buf.usize then
        let p := skipWs buf start
        if byteAt buf p == 10 then
          start := p + 1
          number := number + 1
          continue
        match scanLineFwd buf start with
        | .err e =>
          if eof || newlineFrom buf start then
            acc := (← f (.error (scanError number start e)) acc).value
            break
        | .ok r next =>
          if next != 0 then
            match ← f (.line number r) acc with
            | .done a =>
              acc := a
              break
            | .yield a => acc := a
            start := next
            number := number + 1
            continue
      if eof then break
      let chunk ← records.handle.read 1048576
      let tail := buf.extract start.toNat buf.size
      start := 0
      if chunk.isEmpty then
        if tail.isEmpty then break
        buf := tail.push 10
        eof := true
      else
        buf := if tail.isEmpty then chunk else tail ++ chunk
    return acc

def exprIds : LineRec → List Nat
  | .expr i (.app f a) => [i, f, a]
  | .expr i (.lam _ _ t b) | .expr i (.forallE _ _ t b) => [i, t, b]
  | .expr i (.letE _ t v b _) => [i, t, v, b]
  | .expr i (.proj _ _ s) | .expr i (.mdata s) => [i, s]
  | .expr i _ => [i]
  | .decl (.ind types ctors _) => types.map (·.cv.type) ++ ctors.map (·.cv.type)
  | .decl (.ax c _) => [c.type]
  | .decl (.defn c v ..) | .decl (.thm c v _) | .decl (.opaq c v ..) => [c.type, v]
  | .decl (.quot ..) | .header | .name .. | .level .. => []

structure RefCounts where
  counts : ByteArray := ∅
  overflow : Std.HashMap Nat Nat := ∅

def growTo (a : ByteArray) (n : Nat) : ByteArray :=
  if a.size < n then growTo (a.push 0) n else a

def RefCounts.noteUses (refs : RefCounts) (r : LineRec) : RefCounts := Id.run do
  let mut overflow := refs.overflow
  let mut counts := match r with
    | .expr i _ => growTo refs.counts (i + 1)
    | _ => refs.counts
  for i in exprIds r do
    if h : i < counts.size then
      let n := counts[i]
      if n == 255 then
        overflow := overflow.alter i fun m => some (m.getD 0 + 1)
      else
        counts := counts.set i (n + 1)
  return ⟨counts, overflow⟩

def put {α : Type} (a : Array (Option α)) (i : Nat) (v : α) : Array (Option α) :=
  if i = a.size then a.push (some v)
  else if h : i < a.size then a.set i (some v) else put (a.push none) i v
termination_by i + 1 - a.size

structure Tables where
  names : Array (Option Name) := #[]
  levels : Array (Option ELevel) := #[]
  exprs : Array (Option EExpr) := #[]

namespace Tables

def name (t : Tables) (i : Nat) : Except String Name := do
  if i == 0 then return .anonymous
  let some n := t.names[i]?.join | throw s!"unknown name index {i}"
  return n

def level (t : Tables) (i : Nat) : Except String ELevel := do
  if i == 0 then return .zero
  let some l := t.levels[i]?.join | throw s!"unknown level index {i}"
  return l

def expr (t : Tables) (i : Nat) : Except String EExpr := do
  let some e := t.exprs[i]?.join | throw s!"unknown expression index {i}"
  return e

def parseName (t : Tables) : NameRec → Except String Name
  | .str p s => return .str (← t.name p) s
  | .num p i => return .num (← t.name p) i

def parseLevel (t : Tables) : LevelRec → Except String ELevel
  | .succ u => return .succ (← t.level u)
  | .param n => return .param (← t.name n)
  | .max u v => return .max (← t.level u) (← t.level v)
  | .imax u v => return .imax (← t.level u) (← t.level v)

def parseExpr (t : Tables) : ExprRec → Except String EExpr
  | .bvar k => return .bvar k
  | .sort u => return .sort (← t.level u)
  | .const n us => return .const (← t.name n) (← us.mapM t.level)
  | .app f a => return .app (← t.expr f) (← t.expr a)
  | .lam _ _ a b => return .lam (← t.expr a) (← t.expr b)
  | .forallE _ _ a b => return .forallE (← t.expr a) (← t.expr b)
  | .letE _ a v b _ => return .letE (← t.expr a) (← t.expr v) (← t.expr b)
  | .proj n i s => return .proj (← t.name n) i (← t.expr s)
  | .natVal n => return .natLit n
  | .strVal s => return .stringLit s
  | .byteArrayVal bs => return .byteArrayLit bs
  | .mdata e => t.expr e

def parseConst (t : Tables) (c : CVRec) : Except String EConst := do
  return ⟨← t.name c.name, ← c.levelParams.mapM t.name, ← t.expr c.type⟩

def parseSafety : String → Except String Safety
  | "safe" => return .safe
  | "unsafe" => return .unsafe
  | "partial" => return .partial
  | s => throw s!"unknown safety {s}"

def parseHints : HintsRec → Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular n => .regular n

def parseInductiveType (t : Tables) (r : IndTypeRec) : Except String EInductiveType := do
  let c ← t.parseConst r.cv
  return {
    name := c.name
    levelParams := c.levelParams
    type := c.type
    numParams := r.numParams
    ctors := ← r.ctors.mapM t.name
    isUnsafe := r.isUnsafe
    isImpredicative := r.isImpredicative
    isK := r.isK
    hasProjections := r.hasProjections
    hasEta := r.hasEta
    hasLargeElim := r.hasLargeElim }

def parseCtor (t : Tables) (r : IndCtorRec) : Except String ECtor := do
  return ⟨← t.name r.cv.name, ← t.expr r.cv.type⟩

def parseEntry (t : Tables) : DeclRec → Except String EEntry
  | .ax c u => return .axiom (← t.parseConst c) u
  | .defn c v h s _ => return .def (← t.parseConst c) (← t.expr v) (← parseSafety s) (parseHints h)
  | .thm c v _ => return .theorem (← t.parseConst c) (← t.expr v)
  | .opaq c v u _ => return .opaque (← t.parseConst c) (← t.expr v) u
  | .quot c _ => return .quot (← t.name c.name)
  | .ind types ctors _ => return .inductive ⟨← types.mapM t.parseInductiveType, ← ctors.mapM t.parseCtor⟩

def resolve (t : Tables) : LineRec → Except String (Tables × Option EEntry)
  | .header => return (t, none)
  | .name i r => do
    let n ← t.parseName r
    return ({ t with names := put t.names i n }, none)
  | .level i r => do
    let l ← t.parseLevel r
    return ({ t with levels := put t.levels i l }, none)
  | .expr i r => do
    let e ← t.parseExpr r
    return ({ t with exprs := put t.exprs i e }, none)
  | .decl d => return (t, some (← t.parseEntry d))

def evict (t : Tables) (refs : RefCounts) (r : LineRec) : Option (Tables × RefCounts) := do
  let mut exprs := t.exprs
  let mut counts := refs.counts
  let mut overflow := refs.overflow
  for i in exprIds r do
    if hi : i < exprs.size then
      if h : i < counts.size then
        let n := counts[i]
        if n == 255 then
          if let some m := overflow[i]? then
            overflow := if m == 1 then overflow.erase i else overflow.insert i (m - 1)
            continue
        guard (n != 0)
        counts := counts.set i (n - 1)
        if n == 1 then exprs := exprs.set i none
      else failure
  return ({ t with exprs }, ⟨counts, overflow⟩)

end Tables

public def parse (input : System.FilePath) (emit : Position → EEntry → IO Bool)
    (onLine : Nat → IO Unit := fun _ => pure ())
    (onTotal : Nat → IO Unit := fun _ => pure ()) : ExceptT ParseError IO Unit := do
  let handle ← IO.FS.Handle.mk input .read
  let records : Records := ⟨handle⟩
  let mut total := 0
  let mut refs : RefCounts := {}
  let mut error? := none
  for record in records do
    match record with
    | .error e =>
      error? := some e
      break
    | .line line r =>
      onLine line
      refs := refs.noteUses r
      if r matches .decl .. then total := total + 1
  if error?.isNone then onTotal total
  handle.rewind
  let mut tables : Tables := {}
  let mut index := 0
  for record in records do
    match record with
    | .error e => throw e
    | .line line r =>
      let (t, entry?) ← liftExcept ((tables.resolve r).mapError (ParseError.malformed line))
      let some (t, remaining) := t.evict refs r | throw (.malformed line "invalid reference count")
      tables := t
      refs := remaining
      if let some entry := entry? then
        index := index + 1
        unless ← emit ⟨line, index, total⟩ entry do break
  if let some e := error? then throw e

end Metalean.Checker.Export
