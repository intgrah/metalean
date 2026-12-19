/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Frontend.Translate

@[expose] public section

namespace Metalean.Frontend

open Lean (Name)

variable {nsorts : Nat}

def spineOf (e : Export.Expr) : Export.Expr × List Export.Expr :=
  go [] e
where
  go (args : List Export.Expr) : Export.Expr → Export.Expr × List Export.Expr
    | .app fn arg => go (arg :: args) fn
    | head => (head, args)

def peelForalls : Export.Expr → List Export.Expr × Export.Expr
  | .forallE type body =>
    let (binders, rest) := peelForalls body
    (type :: binders, rest)
  | e => ([], e)

def takeForallsRevWhnf (defs : Export.Definitions) (e : Export.Expr) (k : Nat) :
    Except Failure (List Export.Expr × Export.Expr) :=
  go [] e k
where
  go (rev : List Export.Expr) (e : Export.Expr) :
      Nat → Except Failure (List Export.Expr × Export.Expr)
    | 0 => pure (rev, Export.whnf defs e)
    | k + 1 => do
      let .forallE type body := Export.whnf defs e | throw (.reject .arity)
      go (type :: rev) body k

partial def peelFieldForalls (defs : Export.Definitions) (e : Export.Expr) :
    List Export.Expr × Export.Expr :=
  match Export.whnf defs e with
  | .forallE type body =>
    let (binders, rest) := peelFieldForalls defs body
    (type :: binders, rest)
  | e => ([], e)

def paramArgsOk (nparams offset : Nat) (args : List Export.Expr) : Bool :=
  (List.range nparams).map (fun p => Export.Expr.bvar (nparams + offset - 1 - p))
    |>.isPrefixOf args

def levelArgsOk (lps : List Name) (us : List Export.Level) : Bool :=
  us == lps.map Export.Level.param

def mentionsSort (sortIdx? : Name → Option (Fin nsorts)) : Export.Expr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
  | .const name _ => (sortIdx? name).isSome
  | .app fn arg => mentionsSort sortIdx? fn || mentionsSort sortIdx? arg
  | .lam type body | .forallE type body =>
    mentionsSort sortIdx? type || mentionsSort sortIdx? body
  | .letE type value body =>
    mentionsSort sortIdx? type || mentionsSort sortIdx? value || mentionsSort sortIdx? body
  | .proj _ _ struct => mentionsSort sortIdx? struct

def occurs (i : Nat) : Export.Expr → Bool
  | .bvar j => i == j
  | .app f a => occurs i f || occurs i a
  | .lam t b | .forallE t b => occurs i t || occurs (i + 1) b
  | .letE t v b => occurs i t || occurs i v || occurs (i + 1) b
  | .proj _ _ e => occurs i e
  | _ => false

def applyBound (e : Export.Expr) (k : Nat) : Export.Expr :=
  (List.range k).foldl (fun f j => .app f (.bvar (k - 1 - j))) (e.rename (· + k))

def Block.inputArity? (B : Block) (p : Nat) : Option Nat := do
  let i ← B.order.toMeta[p]?
  guard (B.sig.nparams ≤ i.val)
  if h : i.val - B.sig.nparams < B.sig.nnestables then
    some (B.sig.arity ⟨_, h⟩)
  else none

partial def positive (defs : Export.Definitions) (table : Table)
    (sortIdx? : Name → Option (Fin nsorts)) (np arity i : Nat) (e : Export.Expr) : Bool := Id.run do
  if !occurs i e then return true
  let e := Export.whnf defs e
  if let .forallE t b := e then
    return !occurs i t && positive defs table sortIdx? np arity (i + 1) b
  let (head, args) := spineOf e
  if let .bvar j := head then
    return (i != j || args.length == arity) && !args.any (occurs i)
  if let .const name _ := head then
    if (sortIdx? name).isSome then return !(args.drop np).any (occurs i)
    if let some (.ind _ _ B) := table.get? name then
      return args.zipIdx.all fun (arg, p) =>
        match B.inputArity? p with
        | none => !occurs i arg
        | some k => positive defs table sortIdx? np arity (i + k) (applyBound arg k)
  return !occurs i e

structure RawCtor where
  name : Name
  fields : List Export.Expr
  indices : List Export.Expr

structure RawSort where
  indices : List Export.Expr
  level : Export.Level
  ctors : List RawCtor

def readCtor (defs : Export.Definitions) (sortIdx? : Name → Option (Fin nsorts))
    (lps : List Name) (np ni : Nat) (s : Fin nsorts) (ctor : Export.Constructor) :
    Except Failure RawCtor := do
  let (_, rest) ← takeForallsRevWhnf defs ctor.type np
  let (fields, result) := peelForalls rest
  let (.const name us, args) := spineOf result | throw (.reject .shape)
  unless sortIdx? name == some s && levelArgsOk lps us && paramArgsOk np fields.length args do
    throw (.reject .shape)
  unless args.length == np + ni do throw (.reject .arity)
  pure ⟨ctor.name, fields, args.drop np⟩

structure Binder where
  leanPos : Nat
  type : Export.Expr

structure Input where
  leanPos : Nat
  bindersRev : List Export.Expr
  level : Export.Level

def usesBinder (types : List Export.Expr) (p : Nat) : Bool :=
  types.zipIdx.any fun (type, j) => p < j && occurs (j - 1 - p) type

def nestable? (defs : Export.Definitions) (table : Table) (sortIdx? : Name → Option (Fin nsorts))
    (params : List Export.Expr) (sorts : Fin nsorts → RawSort) (p : Binder) : Option Input := do
  let (binders, .sort u) := peelFieldForalls defs p.type | none
  guard (!usesBinder params p.leanPos)
  let i := params.length - 1 - p.leanPos
  for s in List.finRange nsorts do
    let sort := sorts s
    guard (!sort.indices.zipIdx.any fun (t, j) => occurs (i + j) t)
    for ctor in sort.ctors do
      guard (!ctor.indices.any (occurs (i + ctor.fields.length)))
      for (t, j) in ctor.fields.zipIdx do
        if occurs (i + j) t then
          guard (!usesBinder ctor.fields j && !ctor.indices.any (occurs (ctor.fields.length - 1 - j)))
          guard (positive defs table sortIdx? params.length binders.length (i + j) t)
  pure ⟨p.leanPos, binders.reverse, u⟩

structure CtorShape where
  decl : Constructor
  ords : Array Binder
  recs : Array Binder

def CtorShape.toSig (shape : CtorShape) : CtorSig :=
  ⟨shape.ords.size, shape.recs.size⟩

def shapeCtor (sortIdx? : Name → Option (Fin nsorts)) (np : Nat)
    (inputs : Array Input) (ctor : RawCtor) : Except Failure CtorShape := do
  let fields := ctor.fields.zipIdx.map fun (type, j) => Binder.mk j type
  let (recs, ords) := fields.partition fun f =>
    mentionsSort sortIdx? f.type || inputs.any fun i => occurs (np + f.leanPos - 1 - i.leanPos) f.type
  let order ← FieldOrder.ofPositions ((ords ++ recs).map (·.leanPos)).toArray
  pure ⟨⟨ctor.name, ctor.fields, order, ctor.indices⟩, ords.toArray, recs.toArray⟩

def paramScope (order : FieldOrder) (leanPos target : Nat) : Scope target := fun k => do
  guard (k < leanPos)
  let p ← order.toMeta[leanPos - 1 - k]?
  if h : p.val < target then some ⟨_, h⟩ else none

def fieldScope (params fields : FieldOrder) (np leanPos target : Nat) : Scope target := fun k => do
  if k < leanPos then
    let f ← fields.toMeta[leanPos - 1 - k]?
    if h : np + f.val < target then some ⟨_, h⟩ else none
  else
    let p ← paramScope params params.size np (k - leanPos)
    if h : p.val < target then some ⟨_, h⟩ else none

structure SortData where
  name : Name
  indicesRev : List Export.Expr
  level : Export.Level
  shapes : Array CtorShape

structure BlockShape (nsorts : Nat) where
  levelParams : List Name
  params : List Export.Expr
  order : FieldOrder
  ordinary : Array Binder
  inputs : Array Input
  sorts : Fin nsorts → SortData

def BlockShape.arity (B : BlockShape nsorts) : IndArity where
  nlevels := B.levelParams.length
  nparams := B.ordinary.size
  nnestables := B.inputs.size
  arity i := B.inputs[i].bindersRev.length
  nsorts := nsorts
  nindices s := (B.sorts s).indicesRev.length
  nctors s := (B.sorts s).shapes.size
  ctors s c := ((B.sorts s).shapes[c.val]'c.isLt).toSig

inductive FieldShape (α : IndArity) where
  | const (type : Export.Expr)
  | pi (dom : Export.Expr) (body : FieldShape α)
  | leaf (s : Fin α.nsorts) (indices : List Export.Expr)
  | input (i : Fin α.nnestables) (args : List Export.Expr)
  | nested (pos : Nat) (κ : IndSig) (s : Fin κ.nsorts) (ls : List Export.Level)
    (params : List Export.Expr) (args : Fin κ.nnestables → FieldShape α) (indices : List Export.Expr)

def FieldShape.sig {α : IndArity} : FieldShape α → FieldSig α
  | .const _ => .const
  | .pi _ b => .pi b.sig
  | .leaf s _ => .leaf s
  | .input i _ => .input i
  | .nested _ κ s _ _ args _ => .nested κ.toIndArity κ.fields s fun i => (args i).sig

def BlockShape.sortIdx? (B : BlockShape nsorts) (name : Name) : Option (Fin nsorts) :=
  (List.finRange nsorts).find? fun s => (B.sorts s).name == name

partial def describe (defs : Export.Definitions) (table : Table) (B : BlockShape nsorts)
    (depth : Nat) (e : Export.Expr) : Except Failure (FieldShape B.arity) := do
  let affected := fun t => mentionsSort B.sortIdx? t ||
    B.inputs.any fun i => occurs (B.params.length + depth - 1 - i.leanPos) t
  if !affected e then return .const e
  let e := Export.whnf defs e
  if !affected e then return .const e
  if let .forallE t b := e then
    if affected t then throw (.reject .positivity)
    return .pi t (← describe defs table B (depth + 1) b)
  let (head, args) := spineOf e
  if let .bvar j := head then
    if let some i := B.inputs.findFinIdx? (fun i => B.params.length + depth == j + 1 + i.leanPos) then
      return .input i args
  if let .const name ls := head then
    if let some s := B.sortIdx? name then
      unless levelArgsOk B.levelParams ls && paramArgsOk B.params.length depth args do
        throw (.reject .positivity)
      let is := args.drop B.params.length
      if is.any affected then throw (.reject .positivity)
      return .leaf s is
    if let some (.ind pos s D) := table.get? name then
      let κ := D.sig
      let ⟨hs⟩ ← guardProofOr (s < κ.nsorts) .internal
      unless args.length == D.params.length + κ.nindices ⟨s, hs⟩ do throw (.reject .arity)
      let π ← D.order.perm (κ.nparams + κ.nnestables)
      let params ← (List.finRange κ.nparams).mapM fun p => do
        let some arg := args[(π.symm (p.castAdd _)).val]? | throw .internal
        if affected arg then throw (.reject .positivity)
        pure arg
      let inputs ← Fin.mapM fun i : Fin κ.nnestables => do
        let some arg := args[(π.symm (i.natAdd _)).val]? | throw .internal
        describe defs table B (depth + κ.arity i) (applyBound arg (κ.arity i))
      let is := args.drop D.params.length
      if is.any affected then throw (.reject .positivity)
      return .nested pos κ ⟨s, hs⟩ ls params inputs is
  throw (.reject .positivity)

structure Declaration (nsorts : Nat) extends BlockShape nsorts where
  fields (s : Fin nsorts) (c : Fin (toBlockShape.arity.nctors s))
    (j : Fin (toBlockShape.arity.ctors s c).nrecFields) : FieldShape toBlockShape.arity

def Declaration.sig (D : Declaration nsorts) : IndSig where
  toIndArity := D.arity
  fields s c j := (D.fields s c j).sig

def Declaration.block (D : Declaration nsorts) : Block where
  sig := D.sig
  levelParams := D.levelParams
  params := D.params
  order := D.order
  sorts := Array.ofFn fun s : Fin nsorts =>
    let sort := D.sorts s
    ⟨sort.name, sort.indicesRev.reverse, sort.level, sort.shapes.map (·.decl)⟩

structure BlockResult (P : IndSig → Type) where
  ι : IndSig
  pre : P ι
  bindings : List (Name × Binding)

def blockFailure (types : List Export.InductiveType) : Failure → Failure
  | .reject (.unknownName name) =>
    if types.any (·.name == name) then .reject .positivity else .reject (.unknownName name)
  | f => f

def shapeBlock (table : Table) (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (defs : Export.Definitions := ∅) : Except Failure (Declaration types.length) := do
  let ⟨hpos⟩ ← guardProofOr (0 < types.length) (.reject .shape)
  let first := types[0]
  if types.any (·.isUnsafe) then throw (.decline .unsafe)
  let lps := first.levelParams
  if lps.eraseDups.length != lps.length then throw (.reject .duplicateLevelParam)
  if ctors.length != (types.map (·.ctors.length)).sum then throw (.reject .shape)
  let byName := Std.HashMap.ofList (ctors.map fun c => (c.name, c))
  if byName.size != ctors.length then throw (.reject .duplicateName)
  let sortIdx? : Name → Option (Fin types.length) := fun nm => types.findFinIdx? (·.name == nm)
  let (rev, _) ← takeForallsRevWhnf defs first.type first.numParams
  let params := rev.reverse
  let raw ← Fin.mapM fun s : Fin types.length => do
    let ty := types[s.val]
    let (_, rest) ← takeForallsRevWhnf defs ty.type first.numParams
    let (indices, .sort level) := peelFieldForalls defs rest | throw (.reject .shape)
    let ctors ← ty.ctors.mapM fun cname => do
      let some c := byName.get? cname | throw (.reject .shape)
      readCtor defs sortIdx? lps params.length indices.length s c
    pure (RawSort.mk indices level ctors)
  let (ordinary, inputs) := (params.zipIdx.map fun (t, j) => Binder.mk j t).partitionMap fun p =>
    match nestable? defs table sortIdx? params raw p with
    | some input => .inr input
    | none => .inl p
  let order ← FieldOrder.ofPositions (ordinary.map (·.leanPos) ++ inputs.map (·.leanPos)).toArray
  let sorts ← Fin.mapM fun s : Fin types.length => do
    let sort := raw s
    let shapes ← sort.ctors.mapM (shapeCtor sortIdx? params.length inputs.toArray)
    pure (SortData.mk types[s.val].name sort.indices.reverse sort.level shapes.toArray)
  let B : BlockShape types.length := ⟨lps, params, order, ordinary.toArray, inputs.toArray, sorts⟩
  let fields ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM fun c : Fin (B.arity.nctors s) =>
      Fin.mapM fun j : Fin (B.arity.ctors s c).nrecFields =>
        let f := ((B.sorts s).shapes[c.val]'c.isLt).recs[j.val]'j.isLt
        describe defs table B f.leanPos f.type
  pure ⟨B, fields⟩

end Metalean.Frontend
