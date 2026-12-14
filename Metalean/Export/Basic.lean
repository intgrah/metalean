/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Lean.Data.Json.Parser
public import Std.Data.HashMap.Basic

@[expose] public section

namespace Metalean.Export

open Lean (Name Json)

inductive Level where
  | zero
  | succ (l : Level)
  | max (l₁ l₂ : Level)
  | imax (l₁ l₂ : Level)
  | param (name : Name)
deriving DecidableEq, Repr

def maskUnder (m : UInt64) : UInt64 := (m >>> 1) ||| (m &&& ((1 : UInt64) <<< 63))

inductive Expr where
  | bvar (i : Nat)
  | sort (l : Level)
  | const (name : Name) (levels : List Level)
  | app (fn arg : Expr)
  | lam (type body : Expr)
  | forallE (type body : Expr)
  | letE (type value body : Expr)
  | proj (typeName : Name) (idx : Nat) (struct : Expr)
  | natLit (n : Nat)
  | stringLit (s : String)
with
  @[computed_field] looseMask : Expr → UInt64
    | .bvar i => if i ≥ 63 then (1 : UInt64) <<< 63 else (1 : UInt64) <<< i.toUInt64
    | .sort _ | .const _ _ | .natLit _ | .stringLit _ => 0
    | .app f a => f.looseMask ||| a.looseMask
    | .lam t b | .forallE t b => t.looseMask ||| maskUnder b.looseMask
    | .letE t v b => t.looseMask ||| v.looseMask ||| maskUnder b.looseMask
    | .proj _ _ s => s.looseMask
deriving DecidableEq, Repr

inductive Safety where
  | safe
  | «unsafe»
  | «partial»
deriving DecidableEq, Repr

inductive Hints where
  | «opaque»
  | abbrev
  | regular (height : Nat)
deriving DecidableEq, Repr

inductive QuotKind where
  | type
  | ctor
  | lift
  | ind
deriving DecidableEq, Repr

structure ConstantDecl where
  name : Name
  levelParams : List Name
  type : Expr
deriving DecidableEq, Repr

structure InductiveType where
  name : Name
  levelParams : List Name
  type : Expr
  numParams : Nat
  numIndices : Nat
  ctors : List Name
  numNested : Nat
  isUnsafe : Bool
deriving DecidableEq, Repr

structure Constructor where
  name : Name
  levelParams : List Name
  type : Expr
deriving DecidableEq, Repr

inductive Decl where
  | «axiom» (c : ConstantDecl) (isUnsafe : Bool)
  | «def» (c : ConstantDecl) (value : Expr) (safety : Safety) (hints : Hints)
  | «theorem» (c : ConstantDecl) (value : Expr)
  | «opaque» (c : ConstantDecl) (value : Expr) (isUnsafe : Bool)
  | quot (c : ConstantDecl) (kind : QuotKind)
  | «inductive» (types : List InductiveType) (ctors : List Constructor) (recNames : List Name)
deriving DecidableEq, Repr

def Decl.name : Decl → Name
  | .axiom c _
  | .def c _ _ _
  | .theorem c _
  | .opaque c _ _
  | .quot c _ =>
    c.name
  | .inductive types _ _ => (types.head?.map (·.name)).getD .anonymous

@[inline] def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

partial def skipWs (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    let c := b[i]
    if c == 32 || c == 9 || c == 13 || c == 10 then skipWs b (i + 1) else i
  else i

partial def digits (b : ByteArray) (i n : Nat) : Nat × Nat :=
  if h : i < b.size then
    let c := b[i]
    if n == 0 && c == 48 then (0, i + 1)
    else if isDigit c then digits b (i + 1) (n * 10 + (c - 48).toNat) else (n, i)
  else (n, i)

partial def stringEnd (b : ByteArray) (i : Nat) (escaped : Bool) : Option (Nat × Bool) :=
  if h : i < b.size then
    let c := b[i]
    if c < 32 then none
    else if c == 34 then some (i, escaped)
    else if c == 92 then stringEnd b (i + 2) true
    else stringEnd b (i + 1) escaped
  else none

partial def spanIs (b : ByteArray) (s e : Nat) (lit : ByteArray) (k : Nat := 0) : Bool :=
  if k = 0 && e - s != lit.size then false
  else if h : k < lit.size then
    b[s + k]! == lit[k] && spanIs b s e lit (k + 1)
  else true

partial def keyCode (b : ByteArray) (s e : Nat) (k : Nat := 0) (acc : UInt64 := 0) : UInt64 :=
  if 8 < e - s then 0
  else if h : s + k < e ∧ s + k < b.size then
    if b[s + k] == 0 then 0
    else keyCode b s e (k + 1) (acc ||| (b[s + k].toUInt64 <<< (8 * k).toUInt64))
  else acc

def code (key : String) : UInt64 :=
  let b := key.toUTF8
  keyCode b 0 b.size

def refCodes : Array UInt64 :=
  #["fn", "arg", "type", "body", "value", "struct", "rhs", "expr"].map code

def defCode : UInt64 := code "ie"

def decodedKey? (b : ByteArray) (s e : Nat) : Option String := do
  let raw ← String.fromUTF8? (b.extract s (e + 1))
  let .str key ← (Json.parse raw).toOption | none
  pure key

@[specialize]
partial def foldIds {σ : Type} (b : ByteArray) (f : σ → Bool → Nat → σ) (i : Nat) (acc : σ) : σ :=
  if h : i < b.size then
    if b[i] == 34 then
      match stringEnd b (i + 1) false with
      | none => acc
      | some (j, escaped) =>
        let k := skipWs b (j + 1)
        if k < b.size && b[k]! == 58 then
          let v := skipWs b (k + 1)
          if v < b.size && isDigit b[v]! then
            let (n, e) := digits b v 0
            let c := if escaped then ((decodedKey? b i j).map code).getD 0
              else keyCode b (i + 1) j
            if c == defCode then foldIds b f e (f acc true n)
            else if refCodes.contains c then foldIds b f e (f acc false n)
            else foldIds b f e acc
          else foldIds b f v acc
        else foldIds b f (j + 1) acc
    else foldIds b f (i + 1) acc
  else acc

def literalAt (b : ByteArray) (i : Nat) (lit : ByteArray) : Bool :=
  i + lit.size ≤ b.size && spanIs b i (i + lit.size) lit

def put {α : Type} (a : Array (Option α)) (i : Nat) (v : α) : Array (Option α) :=
  if i < a.size then a.set! i (some v) else put (a.push none) i v
termination_by i + 1 - a.size

structure Tables where
  names : Array (Option Name) := #[]
  levels : Array (Option Level) := #[]
  exprs : Array (Option Expr) := #[]

namespace Tables

def getName? (t : Tables) (i : Nat) : Option Name :=
  if i = 0 then some .anonymous else t.names[i]?.join

def getLevel? (t : Tables) (i : Nat) : Option Level :=
  if i = 0 then some .zero else t.levels[i]?.join

def getExpr? (t : Tables) (i : Nat) : Option Expr :=
  t.exprs[i]?.join

def name? (t : Tables) (j : Json) : Except String Name := do
  let some n := t.getName? (← j.getNat?) | throw "name"
  pure n

def expr? (t : Tables) (j : Json) : Except String Expr := do
  let some e := t.getExpr? (← j.getNat?) | throw "expr"
  pure e

def nameAt (t : Tables) (o : Json) (key : String) : Except String Name := do
  t.name? (← o.getObjVal? key)

def namesAt (t : Tables) (o : Json) (key : String) : Except String (List Name) := do
  (← (← o.getObjVal? key).getArr?).toList.mapM t.name?

def exprAt (t : Tables) (o : Json) (key : String) : Except String Expr := do
  t.expr? (← o.getObjVal? key)

end Tables

def natAt (o : Json) (key : String) : Except String Nat := do
  (← o.getObjVal? key).getNat?

def boolAt (o : Json) (key : String) : Except String Bool := do
  (← o.getObjVal? key).getBool?

def stringAt (o : Json) (key : String) : Except String String := do
  (← o.getObjVal? key).getStr?

def parseConstant (t : Tables) (o : Json) : Except String ConstantDecl := do
  pure {
    name := ← t.nameAt o "name"
    levelParams := ← t.namesAt o "levelParams"
    type := ← t.exprAt o "type" }

def parseSafety (o : Json) : Except String Safety := do
  match ← stringAt o "safety" with
  | "safe" => pure .safe
  | "unsafe" => pure .unsafe
  | "partial" => pure .partial
  | _ => throw "safety"

def parseHints (o : Json) : Except String Hints := do
  let h ← o.getObjVal? "hints"
  match h with
  | .str "opaque" => pure .opaque
  | .str "abbrev" => pure .abbrev
  | .obj _ => pure (.regular (← natAt h "regular"))
  | _ => throw "hints"

def parseQuotKind (o : Json) : Except String QuotKind := do
  match ← stringAt o "kind" with
  | "type" => pure .type
  | "ctor" => pure .ctor
  | "lift" => pure .lift
  | "ind" => pure .ind
  | _ => throw "quot kind"

def parseInductiveType (t : Tables) (o : Json) : Except String InductiveType := do
  pure {
    name := ← t.nameAt o "name"
    levelParams := ← t.namesAt o "levelParams"
    type := ← t.exprAt o "type"
    numParams := ← natAt o "numParams"
    numIndices := ← natAt o "numIndices"
    ctors := ← t.namesAt o "ctors"
    numNested := ← natAt o "numNested"
    isUnsafe := ← boolAt o "isUnsafe" }

def parseConstructor (t : Tables) (o : Json) : Except String Constructor := do
  pure {
    name := ← t.nameAt o "name"
    levelParams := ← t.namesAt o "levelParams"
    type := ← t.exprAt o "type" }

def arrayAt (o : Json) (key : String) : Except String (List Json) := do
  pure (← (← o.getObjVal? key).getArr?).toList

def parseDecl (t : Tables) (j : Json) : Except String (Option Decl) := do
  let [(key, o)] := (← j.getObj?).toList | throw "declaration"
  match key with
  | "axiom" => do pure (some (.axiom (← parseConstant t o) (← boolAt o "isUnsafe")))
  | "def" => do
    pure (some (.def (← parseConstant t o) (← t.exprAt o "value") (← parseSafety o)
      (← parseHints o)))
  | "thm" => do pure (some (.theorem (← parseConstant t o) (← t.exprAt o "value")))
  | "opaque" => do
    pure (some (.opaque (← parseConstant t o) (← t.exprAt o "value") (← boolAt o "isUnsafe")))
  | "quot" => do pure (some (.quot (← parseConstant t o) (← parseQuotKind o)))
  | "inductive" => do
    let types ← (← arrayAt o "types").mapM (parseInductiveType t)
    let ctors ← (← arrayAt o "ctors").mapM (parseConstructor t)
    let recs ← (← arrayAt o "recs").mapM fun r => t.nameAt r "name"
    pure (some (.inductive types ctors recs))
  | "meta" => pure none
  | _ => throw "declaration"

def growTo (a : Array UInt32) (n : Nat) : Array UInt32 :=
  if a.size < n then growTo (a.push 0) n else a
termination_by n - a.size

@[inline] def noteRef (lineNo : Nat) (a : Array UInt32) (isDef : Bool) (i : Nat) : Array UInt32 :=
  if isDef then (growTo a (i + 1)).set! i lineNo.toUInt32
  else if i < a.size then a.set! i lineNo.toUInt32 else a

@[inline] def fieldNat (b : ByteArray) (i : Nat) (lit : ByteArray) : Option (Nat × Nat) := do
  unless literalAt b i lit do none
  let j := i + lit.size
  unless j < b.size && isDigit b[j]! do none
  return digits b j 0

def compactApp? (b : ByteArray) : Option (Nat × Nat × Nat) := do
  let (a, i) ← fieldNat b 0 "{\"app\":{\"arg\":".toUTF8
  let (f, j) ← fieldNat b i ",\"fn\":".toUTF8
  let (id, k) ← fieldNat b j "},\"ie\":".toUTF8
  unless k + 1 == b.size && b[k]! == 125 do none
  return (id, f, a)

def evictId (lastUse : Array UInt32) (lineNo : Nat) (exprs : Array (Option Expr)) (i : Nat) :
    Array (Option Expr) :=
  if lastUse[i]? == some lineNo.toUInt32 && i < exprs.size then exprs.set! i none else exprs

def evict (exprs : Array (Option Expr)) (lastUse : Array UInt32) (b : ByteArray) (lineNo : Nat) :
    Array (Option Expr) :=
  foldIds b (fun m _ i => evictId lastUse lineNo m i) 0 exprs

partial def numArray (b : ByteArray) (i : Nat) (acc : Array Nat) : Option (Array Nat × Nat) :=
  if acc.isEmpty && i < b.size && b[i]! == 93 then some (acc, i + 1)
  else if i < b.size && isDigit b[i]! then
    let (n, j) := digits b i 0
    let j := skipWs b j
    if j < b.size && b[j]! == 44 then numArray b (skipWs b (j + 1)) (acc.push n)
    else if j < b.size && b[j]! == 93 then some (acc.push n, j + 1)
    else none
  else none

structure Fields where
  nums : List (UInt64 × Nat) := []
  str : Option String := none
  us : Option (Array Nat) := none

@[inline] def Fields.get? (f : Fields) (key : String) : Option Nat :=
  f.nums.lookup (code key)

inductive Payload where
  | num (n : Nat)
  | pair (a b : Nat)
  | obj (f : Fields)
  | text (s : String)

def Payload.ofJson : Json → Option Payload
  | .str s => some (.text s)
  | .arr #[a, b] => do pure (.pair (← a.getNat?.toOption) (← b.getNat?.toOption))
  | .obj kvs => do
    let mut f : Fields := {}
    for (key, value) in kvs.toList do
      if let .ok n := value.getNat? then
        f := { f with nums := (code key, n) :: f.nums }
      else if key == "str" then
        f := { f with str := value.getStr?.toOption }
      else if key == "us" then
        let us ← value.getArr?.toOption
        f := { f with us := some (← us.mapM fun u => u.getNat?.toOption) }
    pure (.obj f)
  | j => .num <$> j.getNat?.toOption

def keyAt (b : ByteArray) (i : Nat) : Option (UInt64 × Nat) := do
  unless i < b.size && b[i]! == 34 do none
  let (e, escaped) ← stringEnd b (i + 1) false
  if escaped then none
  let k := skipWs b (e + 1)
  unless k < b.size && b[k]! == 58 do none
  pure (keyCode b (i + 1) e, skipWs b (k + 1))

partial def fieldsObject (b : ByteArray) (i : Nat) (f : Fields) : Option (Payload × Nat) := do
  let (key, v) ← keyAt b i
  unless v < b.size do none
  let (f, j) ←
    if isDigit b[v]! then
      let (n, j) := digits b v 0
      pure ({ f with nums := (key, n) :: f.nums }, j)
    else if key == code "us" && b[v]! == 91 then do
      let (us, j) ← numArray b (skipWs b (v + 1)) #[]
      pure ({ f with us := some us }, j)
    else if b[v]! == 34 then do
      let (e, escaped) ← stringEnd b (v + 1) false
      if escaped then none
      let s ← String.fromUTF8? (b.extract (v + 1) e)
      pure (if key == code "str" then { f with str := some s } else f, e + 1)
    else if literalAt b v "true".toUTF8 then pure (f, v + 4)
    else if literalAt b v "false".toUTF8 then pure (f, v + 5)
    else none
  let j := skipWs b j
  if j < b.size && b[j]! == 44 then fieldsObject b (skipWs b (j + 1)) f
  else if j < b.size && b[j]! == 125 then some (.obj f, j + 1)
  else none

def fastPayload (b : ByteArray) (v : Nat) : Option (Payload × Nat) := do
  unless v < b.size do none
  if isDigit b[v]! then
    let (n, j) := digits b v 0
    return (.num n, j)
  if b[v]! == 123 then return ← fieldsObject b (skipWs b (v + 1)) {}
  unless b[v]! == 91 do none
  let (#[a, c], j) ← numArray b (skipWs b (v + 1)) #[] | none
  pure (.pair a c, j)

inductive Item where
  | name (n : Name)
  | level (l : Level)
  | expr (e : Expr) (refs : List Nat)

def Tables.appItem (t : Tables) (f a : Nat) : Option Item := do
  pure (.expr (.app (← t.getExpr? f) (← t.getExpr? a)) [f, a])

def Tables.decode (t : Tables) (key : UInt64) : Payload → Option Item
  | .num n => do
    if key == code "succ" then return .level (.succ (← t.getLevel? n))
    if key == code "param" then return .level (.param (← t.getName? n))
    if key == code "bvar" then return .expr (.bvar n) []
    if key == code "sort" then return .expr (.sort (← t.getLevel? n)) []
    none
  | .pair a b => do
    let l₁ ← t.getLevel? a
    let l₂ ← t.getLevel? b
    if key == code "max" then return .level (.max l₁ l₂)
    if key == code "imax" then return .level (.imax l₁ l₂)
    none
  | .text s => do
    if key == code "natVal" then return .expr (.natLit (← s.toNat?)) []
    if key == code "strVal" then return .expr (.stringLit s) []
    none
  | .obj f => do
    if key == code "str" then return .name (.str (← t.getName? (← f.get? "pre")) (← f.str))
    if key == code "num" then return .name (.num (← t.getName? (← f.get? "pre")) (← f.get? "i"))
    if key == code "const" then
      let name ← t.getName? (← f.get? "name")
      return .expr (.const name (← (← f.us).toList.mapM t.getLevel?)) []
    if key == code "app" then return ← t.appItem (← f.get? "fn") (← f.get? "arg")
    if key == code "proj" then
      let name ← t.getName? (← f.get? "typeName")
      let e ← f.get? "struct"
      return .expr (.proj name (← f.get? "idx") (← t.getExpr? e)) [e]
    if key == code "mdata" then
      let e ← f.get? "expr"
      return .expr (← t.getExpr? e) [e]
    let a ← f.get? "type"
    let b ← f.get? "body"
    let type ← t.getExpr? a
    let body ← t.getExpr? b
    if key == code "lam" then return .expr (.lam type body) [a, b]
    if key == code "forallE" then return .expr (.forallE type body) [a, b]
    if key == code "letE" then
      let v ← f.get? "value"
      return .expr (.letE type (← t.getExpr? v) body) [a, v, b]
    none

def idCodes : Array UInt64 := #["in", "il", "ie"].map code

partial def fastItem (t : Tables) (b : ByteArray) (i : Nat) (id : Option (Nat × Nat))
    (item : Option Item) : Option (Nat × Nat × Item) := do
  let (key, v) ← keyAt b i
  let (id, item, j) ←
    if let some tag := idCodes.idxOf? key then do
      if id.isSome then none
      unless v < b.size && isDigit b[v]! do none
      let (n, j) := digits b v 0
      pure (some (tag, n), item, j)
    else do
      if item.isSome then none
      let (payload, j) ← fastPayload b v
      pure (id, some (← t.decode key payload), j)
  let j := skipWs b j
  if j < b.size && b[j]! == 44 then fastItem t b (skipWs b (j + 1)) id item
  else if j < b.size && b[j]! == 125 && skipWs b (j + 1) = b.size then
    match id, item with
    | some (tag, n), some x => some (tag, n, x)
    | _, _ => none
  else none

def fastLine (t : Tables) (b : ByteArray) : Option (Nat × Nat × Item) := do
  if let some (id, f, a) := compactApp? b then
    return (2, id, ← t.appItem f a)
  unless 0 < b.size && b[0]! == 123 do none
  fastItem t b (skipWs b 1) none none

def Tables.add (t : Tables) (lastUse : Array UInt32) (lineNo : Nat) :
    Nat × Nat × Item → Except String Tables
  | (0, i, .name n) => have ⟨names, levels, exprs⟩ := t; pure ⟨put names i n, levels, exprs⟩
  | (1, i, .level l) => have ⟨names, levels, exprs⟩ := t; pure ⟨names, put levels i l, exprs⟩
  | (2, i, .expr x refs) =>
    have ⟨names, levels, exprs⟩ := t
    pure ⟨names, levels, (i :: refs).foldl (evictId lastUse lineNo) (put exprs i x)⟩
  | _ => throw "id"

def parseLine (t : Tables) (lastUse : Array UInt32) (lineNo : Nat) (line : ByteArray) :
    Except String (Tables × Option Decl) := do
  if let some x := fastLine t line then return (← t.add lastUse lineNo x, none)
  let some str := String.fromUTF8? line | throw "utf8"
  let j ← Json.parse str
  let kvs ← j.getObj?
  for (idKey, id) in kvs.toList do
    if let some tag := idCodes.idxOf? (code idKey) then
      let [(key, value)] := (kvs.erase idKey).toList | throw "payload"
      let some item := (Payload.ofJson value).bind (t.decode (code key)) | throw key
      return (← t.add lastUse lineNo (tag, ← id.getNat?, item), none)
  let d ← parseDecl t j
  have ⟨names, levels, exprs⟩ := t
  pure (⟨names, levels, evict exprs lastUse line lineNo⟩, d)

def declCodes : Array UInt64 :=
  #["def", "thm", "axiom", "opaque", "quot"].map code

def inductiveKey : ByteArray := "inductive".toUTF8

def isDecl (b : ByteArray) : Bool := Id.run do
  let i := skipWs b 0
  unless b[i]? == some 123 do return false
  let j := skipWs b (i + 1)
  unless b[j]? == some 34 do return false
  let some (e, escaped) := stringEnd b (j + 1) false | return false
  if escaped then
    let some key := decodedKey? b j e | return false
    return key == "inductive" || declCodes.contains (code key)
  return declCodes.contains (keyCode b (j + 1) e) || spanIs b (j + 1) e inductiveKey

end Metalean.Export
