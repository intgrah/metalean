/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Basic
import LeanExport.Scan.Scanner
import Metalean.Control.Guard
import Std.Data.HashMap.Basic

namespace Metalean.Checker.Export

open LeanExport.Scan

public structure Position where
  line : Nat
  index : Nat
  total : Nat

public structure ParseError where
  line : Nat
  message : String

def scanError (line : Nat) (start : USize) (e : ScanErr) : ParseError :=
  ⟨line, ScanErr.render { e with offset := e.offset - start.toNat }⟩

structure Records where
  handle : IO.FS.Handle

inductive Record where
  | line (number : Nat) (value : LineRec)
  | error (e : ParseError)

inductive ChunkResult (α : Type) where
  | more (start : USize) (line : Nat) (acc : α)
  | done (acc : α)

@[specialize] def scanChunk {m : Type → Type} [Monad m] {α : Type}
    (f : Record → α → m (ForInStep α)) (buf : ByteArray) (start : USize) (line : Nat)
    (acc : α) : m (ChunkResult α) := do
  if _h : start < buf.usize then
    match scanLineFwd buf start with
    | .ok r next =>
      if _hn : start < next then
        match ← f (.line line r) acc with
        | .done a => return .done a
        | .yield a => scanChunk f buf next (line + 1) a
      else if next == 0 then
        return .more start line acc
      else
        return .done (← f (.error ⟨line, ErrTag.noProgress.describe⟩) acc).value
    | .err e =>
      let p := skipWs buf start
      if _hn : start < p + 1 ∧ byteAt buf p == 10 then
        scanChunk f buf (p + 1) (line + 1) acc
      else if newlineFrom buf start then
        return .done (← f (.error (scanError line start e)) acc).value
      else
        return .more start line acc
  else
    return .more start line acc
termination_by buf.size - start.toNat
decreasing_by
  · exact Nat.sub_lt_sub_left (usizeInBounds buf start _h) (USize.lt_iff_toNat_lt.mp _hn)
  · exact Nat.sub_lt_sub_left (usizeInBounds buf start _h) (USize.lt_iff_toNat_lt.mp _hn.1)

instance {m : Type → Type} [Monad m] [MonadLiftT IO m] : ForIn m Records Record where
  forIn records init f := do
    let mut tail : ByteArray := ∅
    let mut line := 1
    let mut acc := init
    repeat
      let chunk ← records.handle.read 1048576
      if chunk.isEmpty && tail.isEmpty then break
      let buf :=
        if tail.isEmpty then chunk
        else if chunk.isEmpty then tail.push 10
        else tail ++ chunk
      match ← scanChunk f buf 0 line acc with
      | .done a =>
        acc := a
        break
      | .more start number a =>
        acc := a
        if chunk.isEmpty then break
        line := number
        tail := buf.extract start.toNat buf.size
    return acc

@[inline] def foldExprIdsM {m : Type → Type} [Monad m] {α : Type}
    (f : α → Nat → m α) (s : α) : LineRec → m α
  | .expr i e => do
    let s ← f s i
    match e with
    | .app a b | .lam _ _ a b | .forallE _ _ a b => f (← f s a) b
    | .letE _ t v b _ =>
      let s ← f s t
      f (← f s v) b
    | .proj _ _ e | .mdata e => f s e
    | .bvar _ | .sort _ | .const .. | .natVal _ | .strVal _ | .byteArrayVal _ => pure s
  | .decl (.ind types ctors recs) => do
    let s ← types.foldlM (fun s t => f s t.cv.type) s
    let s ← ctors.foldlM (fun s c => f s c.cv.type) s
    recs.foldlM (fun s r => do
      let s ← f s r.cv.type
      r.rules.foldlM (fun s rule => f s rule.rhs) s) s
  | .decl (.ax c _) | .decl (.quot c _) => f s c.type
  | .decl (.defn c v ..) | .decl (.thm c v _) | .decl (.opaq c v ..) => do
    f (← f s c.type) v
  | .header | .name .. | .level .. => pure s

structure RefCounts where
  counts : ByteArray := ∅
  overflow : Std.HashMap Nat Nat := ∅

def growTo (a : ByteArray) (n : Nat) : ByteArray :=
  if a.size < n then growTo (a.push 0) n else a

def RefCounts.note (refs : RefCounts) (i : Nat) : RefCounts :=
  if h : i < refs.counts.size then
    let n := refs.counts[i]
    if n == 255 then
      { refs with overflow := refs.overflow.alter i fun m => some (m.getD 0 + 1) }
    else
      { refs with counts := refs.counts.set i (n + 1) }
  else refs

def RefCounts.noteUses (refs : RefCounts) (r : LineRec) : RefCounts :=
  let refs := match r with
    | .expr i _ => { refs with counts := growTo refs.counts (i + 1) }
    | _ => refs
  foldExprIdsM (m := Id) note refs r

def put {α : Type} (a : Array (Option α)) (i : Nat) (v : α) : Array (Option α) :=
  if i = a.size then a.push (some v)
  else if h : i < a.size then a.set i (some v) else put (a.push none) i v
termination_by i + 1 - a.size

structure Tables where
  refs : RefCounts
  names : Array (Option Lean.Name) := #[]
  levels : Array (Option ELevel) := #[]
  exprs : Array (Option EExpr) := #[]

namespace Tables

def name (t : Tables) (i : Nat) : Except String Lean.Name := do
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

def parseName (t : Tables) : NameRec → Except String Lean.Name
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

private def quotBinders (u : Lean.Name) (body : EExpr) : EExpr :=
  .forallE (.sort (.param u))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) body)

private def quotApp (u : Lean.Name) (n : Nat) : EExpr :=
  .app (.app (.const ``Quot [.param u]) (.bvar (n + 1))) (.bvar n)

private def quotType : QuotKind → List Lean.Name → Option EExpr
  | .type, [u] => some (quotBinders u (.sort (.max (.succ .zero) (.param u))))
  | .ctor, [u] => some (quotBinders u (.forallE (.bvar 1) (quotApp u 1)))
  | .lift, [u, v] => do
    guard (u != v)
    let f : EExpr := .forallE (.bvar 2) (.bvar 1)
    let rxy : EExpr := .app (.app (.bvar 4) (.bvar 1)) (.bvar 0)
    let eq : EExpr := .app (.const ``Eq [.param v]) (.bvar 4)
    let respect : EExpr := .forallE (.bvar 3) (.forallE (.bvar 4) (.forallE rxy
      (.app (.app eq (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1)))))
    pure (quotBinders u (.forallE (.sort (.param v)) (.forallE f
      (.forallE respect (.forallE (quotApp u 3) (.bvar 3))))))
  | .ind, [u] =>
    let motive : EExpr := .forallE (quotApp u 0) (.sort .zero)
    let mk : EExpr := .app (.app (.app (.const ``Quot.mk [.param u]) (.bvar 3)) (.bvar 2)) (.bvar 0)
    let minor : EExpr := .forallE (.bvar 2) (.app (.bvar 1) mk)
    some (quotBinders u (.forallE motive (.forallE minor
      (.forallE (quotApp u 2) (.app (.bvar 2) (.bvar 0))))))
  | _, _ => none

private def parseQuotKind : String → Except String QuotKind
  | "type" => pure .type
  | "ctor" => pure .ctor
  | "lift" => pure .lift
  | "ind" => pure .ind
  | s => throw s!"unknown quotient kind {s}"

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
  return ⟨← t.name r.cv.name, ← t.expr r.cv.type, r.isUnsafe⟩

def parseRecursor (t : Tables) (r : IndRecRec) : Except String ERecursor := do
  return {
    toEConst := ← t.parseConst r.cv
    isUnsafe := r.isUnsafe
    k := r.k
    numIndices := r.numIndices
    numMinors := r.numMinors
    numMotives := r.numMotives
    numParams := r.numParams
    rules := ← r.rules.mapM fun rule => do
      return ⟨← t.name rule.ctor, rule.nfields, ← t.expr rule.rhs⟩
    all := ← r.all.mapM t.name }

def parseEntry (t : Tables) : DeclRec → Except String EEntry
  | .ax c u => return .axiom (← t.parseConst c) u
  | .defn c v h s _ => return .def (← t.parseConst c) (← t.expr v) (← parseSafety s) (parseHints h)
  | .thm c v _ => return .theorem (← t.parseConst c) (← t.expr v)
  | .opaq c v u _ => return .opaque (← t.parseConst c) (← t.expr v) u
  | .quot c k => do
    let kind ← parseQuotKind k
    let cv ← t.parseConst c
    unless cv.name == kind.name do throw s!"expected {kind.name}, got {cv.name}"
    unless quotType kind cv.levelParams == some cv.type do
      throw s!"invalid type for {cv.name}"
    return .quot kind
  | .ind types ctors recs =>
    return .inductive ⟨← types.mapM t.parseInductiveType, ← ctors.mapM t.parseCtor,
      ← recs.mapM t.parseRecursor⟩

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

def release (t : Tables) (i : Nat) : Option Tables := do
  have ⟨counts, overflow⟩ := t.refs
  let ⟨h⟩ ← guardProof (i < counts.size)
  let n := counts[i]
  if n == 255 then
    if let some m := overflow[i]? then
      let overflow := if m == 1 then overflow.erase i else overflow.insert i (m - 1)
      return { t with refs := ⟨counts, overflow⟩ }
  guard (n != 0)
  let refs := RefCounts.mk (counts.set i (n - 1)) overflow
  if n == 1 then
    let ⟨hi⟩ ← guardProof (i < t.exprs.size)
    return { t with refs, exprs := t.exprs.set i none }
  return { t with refs }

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
  let mut tables : Tables := { refs }
  let mut index := 0
  for record in records do
    match record with
    | .error e => throw e
    | .line line r =>
      let (t, entry?) ← liftExcept ((tables.resolve r).mapError (ParseError.mk line))
      let some t := foldExprIdsM Tables.release t r | throw ⟨line, "invalid reference count"⟩
      tables := t
      if let some entry := entry? then
        index := index + 1
        unless ← emit ⟨line, index, total⟩ entry do break
  if let some e := error? then throw e

end Metalean.Checker.Export
