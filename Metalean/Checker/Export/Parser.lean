/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Lean.Data.Json.Parser
public import LeanExport.Scan.Scanner
public import Metalean.Checker.Export.Basic
public import Std.Internal.Parsec.ByteArray

@[expose] public section

namespace Metalean.Checker.Export

open Lean (Name Json)

def natAt (o : Json) (key : String) : Except String Nat := do
  (← o.getObjVal? key).getNat?

def boolAt (o : Json) (key : String) : Except String Bool := do
  (← o.getObjVal? key).getBool?

def stringAt (o : Json) (key : String) : Except String String := do
  (← o.getObjVal? key).getStr?

def arrayAt (o : Json) (key : String) : Except String (List Json) := do
  pure (← (← o.getObjVal? key).getArr?).toList

inductive Record where
  | «meta»
  | name (id : Nat) (key : String) (value : Json)
  | level (id : Nat) (key : String) (value : Json)
  | expr (id : Nat) (key : String) (value : Json)
  | app (id fn arg : Nat)
  | lam (id type body : Nat)
  | forallE (id type body : Nat)
  | decl (key : String) (value : Json)

namespace Record

def ofJson (j : Json) : Except String Record := do
  let fields ← j.getObj?
  let indexed (tag : String) : Except String (Nat × String × Json) := do
    let [(key, value)] := (fields.erase tag).toList | throw "payload"
    pure (← natAt j tag, key, value)
  if fields.contains "in" then
    let (i, k, v) ← indexed "in"
    return .name i k v
  if fields.contains "il" then
    let (i, k, v) ← indexed "il"
    return .level i k v
  if fields.contains "ie" then
    let (i, k, v) ← indexed "ie"
    if k == "app" then return .app i (← natAt v "fn") (← natAt v "arg")
    return .expr i k v
  let [(k, v)] := fields.toList | throw "declaration"
  if k == "meta" then return .meta
  return .decl k v

section

open Std.Internal.Parsec ByteArray

@[inline] def literal (s : String) : Parser Unit := fun it =>
  let stop := it.pos + s.utf8ByteSize
  if it.array.extract it.pos stop == s.toUTF8 then .success ⟨it.array, stop⟩ ()
  else .error it (.other "field")

@[inline] def index : Parser Nat := do
  if (← peek!) == '0'.toUInt8 then
    skip
    return 0
  digits

def compactApp : Parser Record := do
  literal "{\"app\":{\"arg\":"
  let arg ← index
  literal ",\"fn\":"
  let fn ← index
  literal "},\"ie\":"
  let id ← index
  skipByteChar '}'
  eof
  pure (.app id fn arg)

def binder : Parser (Nat × Nat) := do
  literal "{\"binderInfo\":\""
  literal "default" <|> literal "implicit" <|> literal "instImplicit" <|> literal "strictImplicit"
  literal "\",\"body\":"
  let body ← index
  literal ",\"name\":"
  discard index
  literal ",\"type\":"
  let type ← index
  skipByteChar '}'
  pure (type, body)

def compactLam : Parser Record := do
  literal "{\"ie\":"
  let id ← index
  literal ",\"lam\":"
  let (type, body) ← binder
  skipByteChar '}'
  eof
  pure (.lam id type body)

def compactForall : Parser Record := do
  literal "{\"forallE\":"
  let (type, body) ← binder
  literal ",\"ie\":"
  let id ← index
  skipByteChar '}'
  eof
  pure (.forallE id type body)

def compact (line : ByteArray) : Option Record := do
  let c ← line[2]?
  let p ← match Char.ofNat c.toNat with
    | 'a' => some compactApp
    | 'f' => some compactForall
    | 'i' => some compactLam
    | _ => none
  let .success _ r := p line.iter | none
  pure r

end

def parse (line : ByteArray) : Except String Record := do
  if let some r := compact line then return r
  let some s := String.fromUTF8? line | throw "utf8"
  ofJson (← Json.parse s)

def refs (keys : List String) : Json → List Nat
  | .obj fields => keys.filterMap fun key => (fields.get? key).bind (·.getNat?.toOption)
  | _ => []

def exprIds : Record → List Nat
  | .app id fn arg => [id, fn, arg]
  | .lam id type body | .forallE id type body => [id, type, body]
  | .expr id "lam" o | .expr id "forallE" o => id :: refs ["type", "body"] o
  | .expr id "letE" o => id :: refs ["type", "value", "body"] o
  | .expr id "proj" o => id :: refs ["struct"] o
  | .expr id "mdata" o => id :: refs ["expr"] o
  | .expr id _ _ => [id]
  | .decl "inductive" o =>
    ["types", "ctors"].flatMap fun key =>
      match o.getObjValD key with
      | .arr entries => entries.toList.flatMap (refs ["type"])
      | _ => []
  | .decl "axiom" o => refs ["type"] o
  | .decl "def" o | .decl "thm" o | .decl "opaque" o => refs ["type", "value"] o
  | .decl .. | .meta | .name .. | .level .. => []

end Record

def put {α : Type} (a : Array (Option α)) (i : Nat) (v : α) : Array (Option α) :=
  if i = a.size then a.push (some v)
  else if h : i < a.size then a.set i (some v) else put (a.push none) i v
termination_by i + 1 - a.size

structure Tables where
  names : Array (Option Name) := #[]
  levels : Array (Option ELevel) := #[]
  exprs : Array (Option EExpr) := #[]

namespace Tables

def getName? (t : Tables) (i : Nat) : Option Name :=
  if i = 0 then some .anonymous else t.names[i]?.join

def getLevel? (t : Tables) (i : Nat) : Option ELevel :=
  if i = 0 then some .zero else t.levels[i]?.join

def getExpr? (t : Tables) (i : Nat) : Option EExpr :=
  t.exprs[i]?.join

def name? (t : Tables) (j : Json) : Except String Name := do
  let some n := t.getName? (← j.getNat?) | throw "name"
  pure n

def expr? (t : Tables) (j : Json) : Except String EExpr := do
  let some e := t.getExpr? (← j.getNat?) | throw "expr"
  pure e

def nameAt (t : Tables) (o : Json) (key : String) : Except String Name := do
  t.name? (← o.getObjVal? key)

def namesAt (t : Tables) (o : Json) (key : String) : Except String (List Name) := do
  (← (← o.getObjVal? key).getArr?).toList.mapM t.name?

def exprAt (t : Tables) (o : Json) (key : String) : Except String EExpr := do
  t.expr? (← o.getObjVal? key)

def parseConstant (t : Tables) (o : Json) : Except String EConst := do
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

def parseInductiveTypes (t : Tables) : List Json → Except String (List EInductiveType)
  | [] => pure []
  | types@(first :: _) => do
    let levelParams ← t.namesAt first "levelParams"
    let numParams ← natAt first "numParams"
    types.mapM fun o => do
      pure {
        name := ← t.nameAt o "name"
        levelParams
        type := ← t.exprAt o "type"
        numParams
        ctors := ← t.namesAt o "ctors"
        isUnsafe := ← boolAt o "isUnsafe"
        isImpredicative := ← boolAt o "isImpredicative"
        isK := ← boolAt o "isK"
        hasProjections := ← boolAt o "hasProjections"
        hasEta := ← boolAt o "hasEta"
        hasLargeElim := ← boolAt o "hasLargeElim" }

def parseConstructor (t : Tables) (o : Json) : Except String ECtor := do
  pure ⟨← t.nameAt o "name", ← t.exprAt o "type"⟩

def parseDecl (t : Tables) (o : Json) : String → Except String EEntry
  | "axiom" => do pure (.axiom (← parseConstant t o) (← boolAt o "isUnsafe"))
  | "def" => do
    pure (.def (← parseConstant t o) (← t.exprAt o "value") (← parseSafety o) (← parseHints o))
  | "thm" => do pure (.theorem (← parseConstant t o) (← t.exprAt o "value"))
  | "opaque" => do
    pure (.opaque (← parseConstant t o) (← t.exprAt o "value") (← boolAt o "isUnsafe"))
  | "quot" => .quot <$> t.nameAt o "name"
  | "inductive" => do
    let types ← parseInductiveTypes t (← arrayAt o "types")
    let ctors ← (← arrayAt o "ctors").mapM (parseConstructor t)
    pure (.inductive ⟨types, ctors⟩)
  | _ => throw "declaration"

def level? (t : Tables) (j : Json) : Except String ELevel := do
  let some l := t.getLevel? (← j.getNat?) | throw "level"
  pure l

def parseName (t : Tables) (o : Json) : String → Except String Name
  | "str" => do pure (.str (← t.nameAt o "pre") (← stringAt o "str"))
  | "num" => do pure (.num (← t.nameAt o "pre") (← natAt o "i"))
  | _ => throw "name"

def parseLevel (t : Tables) (o : Json) : String → Except String ELevel
  | "succ" => .succ <$> t.level? o
  | "param" => .param <$> t.name? o
  | "max" => pair .max
  | "imax" => pair .imax
  | _ => throw "level"
where
  pair (mk : ELevel → ELevel → ELevel) : Except String ELevel := do
    let #[a, b] ← o.getArr? | throw "level pair"
    pure (mk (← t.level? a) (← t.level? b))

def parseExpr (t : Tables) (o : Json) : String → Except String EExpr
  | "bvar" => .bvar <$> o.getNat?
  | "sort" => .sort <$> t.level? o
  | "const" => do pure (.const (← t.nameAt o "name") (← (← arrayAt o "us").mapM t.level?))
  | "lam" => do pure (.lam (← t.exprAt o "type") (← t.exprAt o "body"))
  | "forallE" => do pure (.forallE (← t.exprAt o "type") (← t.exprAt o "body"))
  | "letE" => do pure (.letE (← t.exprAt o "type") (← t.exprAt o "value") (← t.exprAt o "body"))
  | "proj" => do pure (.proj (← t.nameAt o "typeName") (← natAt o "idx") (← t.exprAt o "struct"))
  | "natVal" => do
    let some n := (← o.getStr?).toNat? | throw "natVal"
    pure (.natLit n)
  | "strVal" => .stringLit <$> o.getStr?
  | "byteArrayVal" => do
    let some bs := LeanExport.Scan.hexValue? (← o.getStr?) | throw "byteArrayVal"
    pure (.byteArrayLit bs)
  | "mdata" => t.exprAt o "expr"
  | _ => throw "expr"

def resolve (t : Tables) : Record → Except String (Tables × Option EEntry)
  | .meta => pure (t, none)
  | .name i k o => do
    let n ← t.parseName o k
    pure ({ t with names := put t.names i n }, none)
  | .level i k o => do
    let l ← t.parseLevel o k
    pure ({ t with levels := put t.levels i l }, none)
  | .expr i k o => do
    let e ← t.parseExpr o k
    pure ({ t with exprs := put t.exprs i e }, none)
  | .app i fn arg => do
    let some f := t.getExpr? fn | throw "fn"
    let some a := t.getExpr? arg | throw "arg"
    pure ({ t with exprs := put t.exprs i (.app f a) }, none)
  | .lam i type body => do
    let some a := t.getExpr? type | throw "type"
    let some b := t.getExpr? body | throw "body"
    pure ({ t with exprs := put t.exprs i (.lam a b) }, none)
  | .forallE i type body => do
    let some a := t.getExpr? type | throw "type"
    let some b := t.getExpr? body | throw "body"
    pure ({ t with exprs := put t.exprs i (.forallE a b) }, none)
  | .decl k o => do pure (t, some (← t.parseDecl o k))

end Tables

end Metalean.Checker.Export
