/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Export.Parser

@[expose] public section

namespace Metalean.Export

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

structure Scan where
  decls : Nat
  lastUse : Array UInt32
  malformedLine : Option Nat

namespace Scan

def growTo (a : Array UInt32) (n : Nat) : Array UInt32 :=
  if a.size < n then growTo (a.push 0) n else a

def noteUses (lastUse : Array UInt32) (line : Nat) (r : Record) : Array UInt32 :=
  let a := match r with
    | .app i .. | .expr i .. => growTo lastUse (i + 1)
    | _ => lastUse
  r.exprIds.foldl (fun a i => if h : i < a.size then a.set i line.toUInt32 else a) a

end Scan

def Tables.evict (t : Tables) (lastUse : Array UInt32) (line : Nat) (r : Record) : Tables :=
  let exprs := r.exprIds.foldl (fun a i =>
    if lastUse[i]? == some line.toUInt32 then a.setIfInBounds i none else a) t.exprs
  { t with exprs }

def Lines.scan (lines : Lines) (progress : Nat → IO Unit) : IO Scan := do
  let mut decls := 0
  let mut lastUse : Array UInt32 := #[]
  for line in lines do
    progress line.number
    let .ok r := Record.parse line.bytes | return ⟨decls, lastUse, some line.number⟩
    lastUse := Scan.noteUses lastUse line.number r
    if r matches .decl .. then decls := decls + 1
  return ⟨decls, lastUse, none⟩

end Metalean.Export
