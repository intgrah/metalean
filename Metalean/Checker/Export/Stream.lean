/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Parser
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Metalean.Checker.Export

structure Line where
  number : Nat
  bytes : ByteArray

structure Lines where
  handle : IO.FS.Handle

namespace Lines

def readSize : USize := 1048576

def trimEnd (b : ByteArray) (s e : Nat) : Nat :=
  if s < e then
    let c := b[e - 1]!
    if c == ' '.toUInt8 || c == '\t'.toUInt8 || c == '\r'.toUInt8 then trimEnd b s (e - 1) else e
  else e

instance {m : Type → Type} [Monad m] [MonadLiftT IO m] : ForIn m Lines Line where
  forIn lines init f := do
    let mut buf : ByteArray := ∅
    let mut start := 0
    let mut number := 0
    let mut b := init
    repeat
      match buf.findIdx? (· == '\n'.toUInt8) start with
      | some j =>
        number := number + 1
        let s := start
        let e := trimEnd buf s j
        start := j + 1
        if e == s then continue
        match ← f ⟨number, buf.extract s e⟩ b with
        | .done b' =>
          b := b'
          break
        | .yield b' => b := b'
      | none =>
        let chunk ← lines.handle.read readSize
        if chunk.isEmpty then
          let e := trimEnd buf start buf.size
          if start < e then b := (← f ⟨number + 1, buf.extract start e⟩ b).value
          break
        buf := buf.extract start buf.size ++ chunk
        start := 0
    return b

end Lines

structure RefCounts where
  counts : ByteArray := ∅
  overflow : Std.HashMap Nat Nat := ∅

namespace RefCounts

def growTo (a : ByteArray) (n : Nat) : ByteArray :=
  if a.size < n then growTo (a.push 0) n else a

def noteUses (refs : RefCounts) (r : Record) : RefCounts := Id.run do
  let mut overflow := refs.overflow
  let counts := refs.counts
  let mut counts := match r with
    | .app i .. | .lam i .. | .forallE i .. | .expr i .. => growTo counts (i + 1)
    | _ => counts
  for i in r.exprIds do
    if h : i < counts.size then
      let n := counts[i]
      if n == 255 then
        overflow := overflow.alter i fun m => some (m.getD 0 + 1)
      else
        counts := counts.set i (n + 1)
  return ⟨counts, overflow⟩

end RefCounts

def Tables.evict (t : Tables) (refs : RefCounts) (r : Record) : Option (Tables × RefCounts) := do
  let mut exprs := t.exprs
  let mut counts := refs.counts
  let mut overflow := refs.overflow
  for i in r.exprIds do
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

structure Scan where
  decls : Nat
  refs : RefCounts
  malformedLine : Option Nat

def Lines.scan (lines : Lines) (progress : Nat → IO Unit) : IO Scan := do
  let mut decls := 0
  let mut refs : RefCounts := {}
  for line in lines do
    progress line.number
    let .ok r := Record.parse line.bytes | return ⟨decls, refs, some line.number⟩
    refs := refs.noteUses r
    if r matches .decl .. then decls := decls + 1
  return ⟨decls, refs, none⟩

end Metalean.Checker.Export
