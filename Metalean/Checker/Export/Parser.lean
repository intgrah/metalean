/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Export.Source
public import LeanExport.Scan.Scanner

namespace Metalean.Checker.Export

open LeanExport.Scan

public structure Position where
  line : Nat
  index : Nat
  total : Nat

public structure ParseError where
  line : Nat
  message : String

public structure File where
  source : Source
  entries : Array (Nat × EEntry ExprRef)
  error? : Option ParseError

def scanError (line : Nat) (start : USize) (e : ScanErr) : ParseError :=
  ⟨line, ScanErr.render { e with offset := e.offset - start.toNat }⟩

def put {α : Type} (a : Array (Option α)) (i : Nat) (v : α) : Array (Option α) :=
  if i = a.size then a.push (some v)
  else if h : i < a.size then a.set i (some v) else put (a.push none) i v
termination_by i + 1 - a.size

public structure Reader where
  handle : IO.FS.Handle
  tail : ByteArray := ∅
  line : Nat := 1
  names : Array (Option Lean.Name) := #[]
  levels : Array (Option ELevel) := #[]
  aliases : Option (Nat × Std.HashMap Nat Nat) := none

public structure Batch (base : Source) extends File where
  next : Option Reader
  extendsBase : source.Extends base

structure Tables (base : Source) where
  names : Array (Option Lean.Name) := #[]
  levels : Array (Option ELevel) := #[]
  source : Source
  aliases : Option (Nat × Std.HashMap Nat Nat) := none
  entries : Array (Nat × EEntry ExprRef) := #[]
  extendsBase : source.Extends base

variable {base : Source}

@[inline] def lookupName (names : @& Array (Option Lean.Name)) (i : Nat) : Option Lean.Name :=
  if i == 0 then some .anonymous else names[i]?.join

namespace Tables

def name (t : Tables base) (i : Nat) : Except String Lean.Name := do
  let some n := lookupName t.names i | throw s!"unknown name index {i}"
  return n

def level (t : Tables base) (i : Nat) : Except String ELevel := do
  if i == 0 then return .zero
  let some l := t.levels[i]?.join | throw s!"unknown level index {i}"
  return l

@[inline] def lookup (t : Tables base) (i : Nat) :
    Except String {e : ExprRef // e.idx < t.source.code.size} := do
  let j ← match t.aliases with
    | none => pure i
    | some (n, m) =>
      match m[i]? with
      | some j => pure j
      | none => if i < n then pure i else throw s!"unknown expression index {i}"
  if h : j < t.source.code.size then return ⟨⟨j⟩, h⟩
  throw s!"unknown expression index {i}"

def expr (t : Tables base) (i : Nat) : Except String ExprRef :=
  Subtype.val <$> t.lookup i

def parseName (t : Tables base) : NameRec → Except String Lean.Name
  | .str p s => return .str (← t.name p) s
  | .num p i => return .num (← t.name p) i

def parseLevel (t : Tables base) : LevelRec → Except String ELevel
  | .succ u => return .succ (← t.level u)
  | .param n => return .param (← t.name n)
  | .max u v => return .max (← t.level u) (← t.level v)
  | .imax u v => return .imax (← t.level u) (← t.level v)

def parseExpr (t : Tables base) :
    ExprRec → Except String {e : ExprNode // e.Below t.source.code.size}
  | .bvar i => pure ⟨.bvar i, trivial⟩
  | .sort u => do return ⟨.sort (← t.level u), trivial⟩
  | .const n us => do return ⟨.const (← t.name n) (← us.mapM t.level), trivial⟩
  | .app f a => do
    let ⟨f, hf⟩ ← t.lookup f
    let ⟨a, ha⟩ ← t.lookup a
    return ⟨.app f a, hf, ha⟩
  | .lam _ _ u b => do
    let ⟨u, hu⟩ ← t.lookup u
    let ⟨b, hb⟩ ← t.lookup b
    return ⟨.lam u b, hu, hb⟩
  | .forallE _ _ u b => do
    let ⟨u, hu⟩ ← t.lookup u
    let ⟨b, hb⟩ ← t.lookup b
    return ⟨.forallE u b, hu, hb⟩
  | .letE _ u v b _ => do
    let ⟨u, hu⟩ ← t.lookup u
    let ⟨v, hv⟩ ← t.lookup v
    let ⟨b, hb⟩ ← t.lookup b
    return ⟨.letE u v b, hu, hv, hb⟩
  | .proj n i e => do
    let ⟨e, he⟩ ← t.lookup e
    return ⟨.proj (← t.name n) i e, he⟩
  | .natVal n => pure ⟨.natLit n, trivial⟩
  | .strVal s => pure ⟨.stringLit s, trivial⟩
  | .byteArrayVal bs => pure ⟨.byteArrayLit bs, trivial⟩
  | .mdata e => do
    let ⟨e, he⟩ ← t.lookup e
    return ⟨.mdata e, he⟩

def parseConst (t : Tables base) (c : CVRec) : Except String (EConst ExprRef) := do
  return ⟨← t.name c.name, ← c.levelParams.mapM t.name, ← t.expr c.type⟩

@[expose] public def quotBinders (u : Lean.Name) (body : EExpr) : EExpr :=
  .forallE (.sort (.param u))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) body)

@[expose] public def quotApp (u : Lean.Name) (n : Nat) : EExpr :=
  .app (.app (.const ``Quot [.param u]) (.bvar (n + 1))) (.bvar n)

@[expose] public def quotType : QuotKind → List Lean.Name → Option EExpr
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

private def isQuotApp (u : Lean.Name) (n : Nat) : EExpr → Bool
  | .app (.app (.const name [.param v]) (.bvar i)) (.bvar j) =>
    name == ``Quot && u == v && i == n + 1 && j == n
  | _ => false

private def isQuotBody (u : Lean.Name) : QuotKind → List Lean.Name → EExpr → Bool
  | .type, [], .sort (.max (.succ .zero) (.param v)) => u == v
  | .ctor, [], .forallE (.bvar 1) q => isQuotApp u 1 q
  | .lift, [v], .forallE (.sort (.param v₁))
      (.forallE (.forallE (.bvar 2) (.bvar 1))
        (.forallE (.forallE (.bvar 3) (.forallE (.bvar 4)
          (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
            (.app (.app (.app (.const name [.param v₂]) (.bvar 4))
              (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1))))))
          (.forallE q (.bvar 3)))) =>
    u != v && v == v₁ && v == v₂ && name == ``Eq && isQuotApp u 3 q
  | .ind, [], .forallE (.forallE q₁ (.sort .zero))
      (.forallE (.forallE (.bvar 2) (.app (.bvar 1)
        (.app (.app (.app (.const name [.param v]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
        (.forallE q₂ (.app (.bvar 2) (.bvar 0)))) =>
    isQuotApp u 0 q₁ && name == ``Quot.mk && u == v && isQuotApp u 2 q₂
  | _, _, _ => false

private def isQuotType (kind : QuotKind) : List Lean.Name → EExpr → Bool
  | u :: ls, .forallE (.sort (.param v))
      (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) b) =>
    u == v && isQuotBody u kind ls b
  | _, _ => false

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

def parseInductiveType (t : Tables base) (r : IndTypeRec) : Except String (EInductiveType ExprRef) := do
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

def parseCtor (t : Tables base) (r : IndCtorRec) : Except String (ECtor ExprRef) := do
  return ⟨← t.name r.cv.name, ← t.expr r.cv.type, r.isUnsafe⟩

def parseRecursor (t : Tables base) (r : IndRecRec) : Except String (ERecursor ExprRef) := do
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

def parseEntry (t : Tables base) : DeclRec → Except String (EEntry ExprRef)
  | .ax c u => return .axiom (← t.parseConst c) u
  | .defn c v h s _ => return .def (← t.parseConst c) (← t.expr v) (← parseSafety s) (parseHints h)
  | .thm c v _ => return .theorem (← t.parseConst c) (← t.expr v)
  | .opaq c v u _ => return .opaque (← t.parseConst c) (← t.expr v) u
  | .quot c k => do
    let kind ← parseQuotKind k
    let cv ← t.parseConst c
    unless cv.name == kind.name do throw s!"expected {kind.name}, got {cv.name}"
    let some e := t.source.expr cv.type | throw s!"unknown expression index {c.type}"
    unless isQuotType kind cv.levelParams e do throw s!"invalid type for {cv.name}"
    return .quot kind cv
  | .ind types ctors recs =>
    return .inductive ⟨← types.mapM t.parseInductiveType, ← ctors.mapM t.parseCtor,
      ← recs.mapM t.parseRecursor⟩

@[inline] def add (t : Tables base) (i : Nat) (e : {e : ExprNode // e.Below t.source.code.size}) :
    Tables base :=
  let j := t.source.code.size
  let aliases := match t.aliases with
    | none => if i == j then none else some (j, (∅ : Std.HashMap Nat Nat).insert i j)
    | some (n, m) => some (n, m.insert i j)
  { t with
    source := t.source.add e, aliases
    extendsBase := (t.source.extends_add e).trans t.extendsBase }

def resolve (t : Tables base) (line : Nat) : LineRec → EStateM.Result String (Tables base) Unit
  | .header => .ok () t
  | .name i r =>
    match t.parseName r with
    | .ok n => .ok () { t with names := put t.names i n }
    | .error msg => .error msg t
  | .level i r =>
    match t.parseLevel r with
    | .ok l => .ok () { t with levels := put t.levels i l }
    | .error msg => .error msg t
  | .expr i r =>
    match t.parseExpr r with
    | .ok e => .ok () (t.add i e)
    | .error msg => .error msg t
  | .decl d =>
    match t.parseEntry d with
    | .ok e => .ok () { t with entries := t.entries.push (line, e) }
    | .error msg => .error msg t

end Tables

namespace Packed

@[inline] def word (b : @& ByteArray) (i : USize) : UInt64 :=
  if h : i < 2147483648 ∧ i + 7 < b.usize then
    b.ugetUInt64LE i (by
      have hi : i.toNat < 2147483648 := by simpa using USize.lt_iff_toNat_lt.mp h.1
      have hm : i.toNat + 7 < 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have h' := usizeInBounds b _ h.2
      simp [USize.toNat_add, Nat.mod_eq_of_lt hm] at h'
      omega)
  else 0

local macro "token " b:term:max i:term:max s:str : term => do
  let a := s.getString.toUTF8
  let mut test ← `(true)
  for j in [:a.size:8] do
    let cs := (a.extract j (j + 8)).data
    let mask := Lean.quote (256 ^ cs.size - 1 : Nat)
    let value := Lean.quote (cs.foldr (fun c w => 256 * w + c.toNat) 0)
    let k := Lean.quote j
    test ← `($test && ((word $b ($i + $k) &&& $mask) == $value))
  return test

@[inline] def index (b : @& ByteArray) (i : USize) : UInt64 := Id.run do
  let w := word b i
  let bad := (w ||| (w + 0x4646464646464646) ||| (w - 0x3030303030303030)) &&& 0x8080808080808080
  let first := (bad &&& (0 - bad)) >>> 7
  let n : UInt64 := if bad == 0 then 8 else (first * 0x0001020304050607) >>> 56
  if n == 0 || (n != 1 && w.toUInt8 == 48) then return 0
  let x : UInt64 := (w &&& 0x0f0f0f0f0f0f0f0f) <<< (8 * (8 - n))
  let pairs := (x * (10 : UInt64) + (x >>> 8)) &&& 0x00ff00ff00ff00ff
  let quads := (pairs * (100 : UInt64) + (pairs >>> 16)) &&& 0x0000ffff0000ffff
  let v := (quads * (10000 : UInt64) + (quads >>> 32)) &&& 0xffffffff
  if n == 8 then
    let c := byteAt b (i + 8)
    if isDigit c then return ((v * 10 + (c - 48).toUInt64) <<< 32) ||| (i.toUInt64 + 9)
  return (v <<< 32) ||| (i.toUInt64 + n)

@[inline] def value (x : UInt64) : Nat :=
  (x >>> 32).toNat

@[inline] def next (x : UInt64) : USize :=
  x.toUInt32.toUSize

@[inline] def binder (b : @& ByteArray) (i : USize) (n : Nat) :
    Option (USize × {r : ExprRef × ExprRef // r.1.idx < n ∧ r.2.idx < n}) := do
  let j ← if token b i r#"default","body":"# then pure (i + 16)
    else if token b i r#"implicit","body":"# then pure (i + 17)
    else if token b i r#"instImplicit","body":"# then pure (i + 21)
    else if token b i r#"strictImplicit","body":"# then pure (i + 23)
    else none
  let v := index b j
  guard (v != 0 && token b (next v) r#","name":"#)
  let name := index b (next v + 8)
  guard (name != 0 && token b (next name) r#","type":"#)
  let t := index b (next name + 8)
  guard (t != 0)
  if h : value t < n ∧ value v < n then return (next t, ⟨(⟨value t⟩, ⟨value v⟩), h⟩)
  none

@[inline] def encode (n f a tag : Nat) (h : f < n ∧ a < n) (hn : n ≤ Source.width) (ht : tag < 3) :
    {w : Nat // ∀ extra, ∃ e, Source.decode extra w = some e ∧ e.Below n} := by
  let w := ((f.toUInt64 * 8589934592 + a.toUInt64 * 8) + tag.toUInt64).toNat
  have hw : w = 8 * (Source.width * f + a) + tag := by
    unfold Source.width at *
    simp [w, UInt64.toNat_add, UInt64.toNat_mul]
    omega
  refine ⟨w, ?_⟩
  intro extra
  rw [hw]
  have ha := Nat.lt_of_lt_of_le h.2 hn
  unfold Source.width at *
  have hor : tag = 0 ∨ tag = 1 ∨ tag = 2 := by omega
  rcases hor with rfl | rfl | rfl <;>
    simp [Source.decode, Source.width, Nat.mul_add_div, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha,
      ExprNode.Below, h]

@[inline] def scan (b : @& ByteArray) (i : USize) (n : Nat) :
    Option (USize × {w : Nat // ∀ extra, ∃ e, Source.decode extra w = some e ∧ e.Below n}) := do
  guard (i < 0x7fffff00)
  if hn : n ≤ Source.width then
    if token b i r#"{"app":{"arg":"# then
      let a := index b (i + 14)
      guard (a != 0 && token b (next a) r#","fn":"#)
      let f := index b (next a + 6)
      guard (f != 0 && token b (next f) r#"},"ie":"#)
      let k := index b (next f + 7)
      guard (k != 0 && value k == n && token b (next k) "}\n")
      if h : value f < n ∧ value a < n then
        return (next k + 2, encode n (value f) (value a) 0 h hn (by decide))
      none
    if token b i r#"{"ie":"# then
      let k := index b (i + 6)
      guard (k != 0 && value k == n && token b (next k) r#","lam":{"binderInfo":""#)
      let (j, ⟨(t, v), h⟩) ← binder b (next k + 22) n
      guard (token b j "}}\n")
      return (j + 3, encode n t.idx v.idx 1 h hn (by decide))
    guard (token b i r#"{"forallE":{"binderInfo":""#)
    let (j, ⟨(t, v), h⟩) ← binder b (i + 26) n
    guard (token b j r#"},"ie":"#)
    let k := index b (j + 7)
    guard (k != 0 && value k == n && token b (next k) "}\n")
    return (next k + 2, encode n t.idx v.idx 2 h hn (by decide))
  none

@[inline] def scanName (b : @& ByteArray) (i : USize) (names : @& Array (Option Lean.Name)) :
    Option (USize × Lean.Name) := do
  guard (token b i r#"{"in":"#)
  let k := index b (i + 6)
  guard (k != 0 && value k == names.size)
  if token b (next k) r#","str":{"pre":"# then
    let p := index b (next k + 14)
    guard (p != 0 && token b (next p) r#","str":"#)
    let pre ← lookupName names (value p)
    let .ok s j := scanString b (next p + 7) | none
    guard (token b j "}}\n")
    return (j + 3, .str pre s)
  guard (token b (next k) r#","num":{"i":"#)
  let j := next k + 12
  let l := numEnd b j
  guard (l != j && token b l r#","pre":"#)
  let p := index b (l + 7)
  guard (p != 0 && token b (next p) "}}\n")
  let pre ← lookupName names (value p)
  return (next p + 3, .num pre (readNatAt b j l))

structure Result (base : Source) where
  next : USize
  line : Nat
  names : Array (Option Lean.Name)
  source : Source
  extendsBase : source.Extends base

def run (line size : @& Nat)
    (b : @& ByteArray) (i : USize) (names : Array (Option Lean.Name))
    (extra : Array ExprNode) (code : Array Nat)
    (valid : ∀ k w, code[k]? = some w → ∃ e, Source.decode extra w = some e ∧ e.Below k)
    (he : Source.Extends ⟨code, extra, valid⟩ base) : Result base := Id.run do
  if hi : i < b.usize then
    if let some (j, ⟨w, hw⟩) := scan b i code.size then
      if hj : i < j then
        return run line size b j names extra (code.push w) (by
          intro k v h
          rw [Array.getElem?_push] at h
          split at h
          · next hk =>
            cases h
            exact hk.symm ▸ hw extra
          exact valid k v h) ((Source.extends_code (fun _ _ => id)).trans he)
    if let some (j, name) := scanName b i names then
      if hj : i < j then
        return run line size b j (names.push (some name)) extra code valid he
  return ⟨i, line + (code.size + names.size - size), names, ⟨code, extra, valid⟩, he⟩
termination_by b.size - i.toNat
decreasing_by
  all_goals exact Nat.sub_lt_sub_left (usizeInBounds b i hi) (USize.lt_iff_toNat_lt.mp hj)

end Packed

inductive ChunkResult (base : Source) where
  | more (start : USize) (line : Nat) (t : Tables base)
  | error (e : ParseError) (t : Tables base)

@[specialize onRange] def scanChunk (onRange : Option (Nat → Nat → IO Unit)) (buf : @& ByteArray)
    (start : USize) (line : Nat) (t : Tables base) : IO (ChunkResult base) := do
  if _h : start < buf.usize then
    let ⟨i, number, names, source, extendsBase⟩ := if t.aliases.isNone then
        Packed.run line (t.source.code.size + t.names.size) buf start t.names t.source.extra
          t.source.code t.source.valid t.extendsBase
      else ⟨start, line, t.names, t.source, t.extendsBase⟩
    let t := { t with names, source, extendsBase }
    let scanned := scanLineFwd buf i
    if let some report := onRange then
      let stop := match scanned with
        | .ok _ next => if start < next then number + 1 else number
        | .err _ => number
      report line stop
    match scanned with
    | .ok r next =>
      if _hn : start < next then
        match t.resolve number r with
        | .ok () t => scanChunk onRange buf next (number + 1) t
        | .error message t => return .error ⟨number, message⟩ t
      else if next == 0 then
        return .more i number t
      else return .error ⟨number, ErrTag.noProgress.describe⟩ t
    | .err e =>
      let p := skipWs buf i
      if _hn : start < p + 1 ∧ byteAt buf p == 10 then
        scanChunk onRange buf (p + 1) (number + 1) t
      else if newlineFrom buf i then
        return .error (scanError number i e) t
      else return .more i number t
  else return .more start line t
termination_by buf.size - start.toNat
decreasing_by
  · exact Nat.sub_lt_sub_left (usizeInBounds buf start _h) (USize.lt_iff_toNat_lt.mp _hn)
  · exact Nat.sub_lt_sub_left (usizeInBounds buf start _h) (USize.lt_iff_toNat_lt.mp _hn.1)

public def Reader.start (input : System.FilePath) : IO Reader := do
  return { handle := ← IO.FS.Handle.mk input .read }

@[always_inline] public def Reader.ignoreLine (_ : Nat) : IO Unit :=
  pure ()

@[specialize onRange] public def Reader.readRanges (r : Reader) (base : Source)
    (threshold : Option Nat := none) (onRange : Option (Nat → Nat → IO Unit) := none) :
    IO (Batch base) := do
  let mut tail := r.tail
  let mut line := r.line
  let mut t : Tables base := ⟨r.names, r.levels, base, r.aliases, #[], .refl _⟩
  let mut error? := none
  repeat
    let chunk ← r.handle.read 1048576
    if chunk.isEmpty && tail.isEmpty then break
    let buf :=
      if tail.isEmpty then chunk
      else if chunk.isEmpty then tail.push 10
      else tail ++ chunk
    match ← scanChunk onRange buf 0 line t with
    | .error e parsed =>
      t := parsed
      error? := some e
      break
    | .more start number next =>
      t := next
      if chunk.isEmpty then break
      line := number
      tail := buf.extract start.toNat buf.size
      if let some n := threshold then
        if !t.entries.isEmpty && t.source.code.size ≥ n then
          let next : Reader := ⟨r.handle, tail, line, t.names, t.levels, t.aliases⟩
          return ⟨⟨t.source, t.entries, none⟩, some next, t.extendsBase⟩
  return ⟨⟨t.source, t.entries, error?⟩, none, t.extendsBase⟩

@[inline] public def Reader.read (r : Reader) (base : Source) (threshold : Option Nat := none)
    (onLine : Nat → IO Unit := Reader.ignoreLine) : IO (Batch base) :=
  r.readRanges base threshold (some fun start stop => do
    for k in [start:stop] do onLine k)

@[specialize] public def parse (input : System.FilePath)
    (onLine : Nat → IO Unit := Reader.ignoreLine) : IO File := do
  let reader ← Reader.start input
  return (← reader.read .empty none onLine).toFile

end Metalean.Checker.Export
