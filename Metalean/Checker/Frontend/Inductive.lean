/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Checker.Frontend.Translate

@[expose] public section

namespace Metalean.Checker.Frontend

variable {nsorts : Nat}

def spineOf (e : EExpr) : EExpr × List EExpr :=
  go [] e
where
  go (args : List EExpr) : EExpr → EExpr × List EExpr
    | .app fn arg => go (arg :: args) fn
    | head => (head, args)

def peelForalls : EExpr → List EExpr × EExpr
  | .forallE type body =>
    let (binders, rest) := peelForalls body
    (type :: binders, rest)
  | e => ([], e)

def takeForallsRevWhnf (defs : Export.Definitions) (e : EExpr) (k : Nat) :
    Option (List EExpr × EExpr) :=
  go [] e k
where
  go (rev : List EExpr) (e : EExpr) :
      Nat → Option (List EExpr × EExpr)
    | 0 => pure (rev, Export.whnf defs e)
    | k + 1 => do
      let .forallE type body := Export.whnf defs e | none
      go (type :: rev) body k

partial def peelFieldForalls (defs : Export.Definitions) (e : EExpr) :
    List EExpr × EExpr :=
  match Export.whnf defs e with
  | .forallE type body =>
    let (binders, rest) := peelFieldForalls defs body
    (type :: binders, rest)
  | e => ([], e)

def paramArgsOk (nparams offset : Nat) (args : List EExpr) : Bool :=
  (List.range nparams).all fun p =>
    match args[p]? with
    | some (.bvar i) => i == nparams + offset - 1 - p
    | _ => false

def levelArgsOk (lps : List Lean.Name) (us : List ELevel) : Bool :=
  us == lps.map ELevel.param

def mentionsSort (sortIdx? : Lean.Name → Option (Fin nsorts)) : EExpr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ | .byteArrayLit _ => false
  | .const name _ => (sortIdx? name).isSome
  | .app fn arg => mentionsSort sortIdx? fn || mentionsSort sortIdx? arg
  | .lam type body | .forallE type body =>
    mentionsSort sortIdx? type || mentionsSort sortIdx? body
  | .letE type value body =>
    mentionsSort sortIdx? type || mentionsSort sortIdx? value || mentionsSort sortIdx? body
  | .proj _ _ struct => mentionsSort sortIdx? struct

def occurs (i : Nat) : EExpr → Bool
  | .bvar j => i == j
  | .app f a => occurs i f || occurs i a
  | .lam t b | .forallE t b => occurs i t || occurs (i + 1) b
  | .letE t v b => occurs i t || occurs i v || occurs (i + 1) b
  | .proj _ _ e => occurs i e
  | _ => false

def applyBound (e : EExpr) (k : Nat) : EExpr :=
  (List.range k).foldl (fun f j => .app f (.bvar (k - 1 - j))) (e.rename (· + k))

def Block.inputArity? (B : Block) (p : Nat) : Option Nat := do
  let i ← B.order.toMeta[p]?
  guard (B.sig.nparams ≤ i.val)
  if h : i.val - B.sig.nparams < B.sig.nnestables then
    some (B.sig.arity ⟨_, h⟩)
  else none

partial def positive (defs : Export.Definitions) (table : Table)
    (sortIdx? : Lean.Name → Option (Fin nsorts)) (np arity i : Nat) (e : EExpr) : Bool := Id.run do
  if !occurs i e then return true
  let e := Export.whnf defs e
  if let .forallE t b := e then
    return !occurs i t && positive defs table sortIdx? np arity (i + 1) b
  let (head, args) := spineOf e
  if let .bvar j := head then
    return (i != j || args.length == arity) && !args.any (occurs i)
  if let .const name _ := head then
    if (sortIdx? name).isSome then return !(args.drop np).any (occurs i)
    if let some (.ind _ _ B) := table.find? name then
      return args.zipIdx.all fun (arg, p) =>
        match B.inputArity? p with
        | none => !occurs i arg
        | some k => positive defs table sortIdx? np arity (i + k) (applyBound arg k)
  return !occurs i e

structure RawCtor where
  name : Lean.Name
  fields : List EExpr
  indices : List EExpr

structure RawSort where
  indices : List EExpr
  level : ELevel
  ctors : List RawCtor

def readCtor (defs : Export.Definitions) (sortIdx? : Lean.Name → Option (Fin nsorts))
    (lps : List Lean.Name) (np ni : Nat) (s : Fin nsorts) (ctor : ECtor) :
    Option RawCtor := do
  let (_, rest) ← takeForallsRevWhnf defs ctor.type np
  let (fields, result) := peelForalls rest
  let (.const name us, args) := spineOf result | none
  unless sortIdx? name == some s && levelArgsOk lps us && paramArgsOk np fields.length args do
    none
  unless args.length == np + ni do none
  pure ⟨ctor.name, fields, args.drop np⟩

structure Binder where
  leanPos : Nat
  type : EExpr

structure Input where
  leanPos : Nat
  bindersRev : List EExpr
  level : ELevel

def usesBinder (types : List EExpr) (p : Nat) : Bool :=
  types.zipIdx.any fun (type, j) => p < j && occurs (j - 1 - p) type

def nestable? (defs : Export.Definitions) (table : Table) (sortIdx? : Lean.Name →
    Option (Fin nsorts))
    (params : List EExpr) (sorts : Fin nsorts → RawSort) (p : Binder) : Option Input := do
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
          guard (!usesBinder ctor.fields j && !ctor.indices.any
            (occurs (ctor.fields.length - 1 - j)))
          guard (positive defs table sortIdx? params.length binders.length (i + j) t)
  pure ⟨p.leanPos, binders.reverse, u⟩

structure CtorShape where
  decl : Constructor
  ords : Array Binder
  posFields : Array Binder

def CtorShape.toSig (shape : CtorShape) : CtorSig :=
  ⟨shape.ords.size, shape.posFields.size⟩

def shapeCtor (sortIdx? : Lean.Name → Option (Fin nsorts)) (np : Nat)
    (inputs : Array Input) (ctor : RawCtor) : Option CtorShape := do
  let fields := ctor.fields.zipIdx.map fun (type, j) => Binder.mk j type
  let (posFields, ords) := fields.partition fun f =>
    mentionsSort sortIdx? f.type || inputs.any fun i =>
      occurs (np + f.leanPos - 1 - i.leanPos) f.type
  let order ← FieldOrder.ofPositions ((ords ++ posFields).map (·.leanPos)).toArray
  pure ⟨⟨ctor.name, ctor.fields, order, ctor.indices⟩, ords.toArray, posFields.toArray⟩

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
  name : Lean.Name
  hasProjections : Bool
  hasEta : Bool
  indicesRev : List EExpr
  level : ELevel
  shapes : Array CtorShape

structure BlockShape (nsorts : Nat) where
  levelParams : List Lean.Name
  params : List EExpr
  order : FieldOrder
  ordinary : Array Binder
  inputs : Array Input
  sorts : Fin nsorts → SortData
  isImpredicative : Bool
  isK : Bool
  hasLargeElim : Bool

def BlockShape.arity (B : BlockShape nsorts) : IndArity where
  nlevels := B.levelParams.length
  nparams := B.ordinary.size
  nnestables := B.inputs.size
  arity i := B.inputs[i].bindersRev.length
  nsorts := nsorts
  nindices s := (B.sorts s).indicesRev.length
  nctors s := (B.sorts s).shapes.size
  ctors s c := ((B.sorts s).shapes[c.val]'c.isLt).toSig
  isImpredicative := B.isImpredicative
  isK := B.isK
  hasProjections := Vector.ofFn fun s => (B.sorts s).hasProjections
  hasEta := Vector.ofFn fun s => (B.sorts s).hasEta
  hasLargeElim := B.hasLargeElim

def BlockShape.arityImpl (B : BlockShape nsorts) : IndArity :=
  let a := B.arity
  let ctors := Vector.ofFn fun s => (Vector.ofFn (a.ctors s)).toArray
  { a with
    arity := let xs := Vector.ofFn a.arity; fun i => xs[i]
    nindices := let xs := Vector.ofFn a.nindices; fun s => xs[s]
    ctors := fun s c => ctors[s][c.val]'(by simp [ctors]) }

@[csimp] theorem BlockShape.arity_eq : @BlockShape.arity = @BlockShape.arityImpl := by
  funext nsorts B
  simp [arityImpl]

inductive FieldShape (α : IndArity) where
  | const (type : EExpr)
  | pi (dom : EExpr) (body : FieldShape α)
  | leaf (s : Fin α.nsorts) (indices : List EExpr)
  | input (i : Fin α.nnestables) (args : List EExpr)
  | nested (pos : Nat) (κ : IndSig) (s : Fin κ.nsorts) (ls : List ELevel)
    (params : List EExpr) (args : Fin κ.nnestables → FieldShape α) (indices : List EExpr)

def FieldShape.sig {α : IndArity} : FieldShape α → FieldSig α
  | .const _ => .const
  | .pi _ b => .pi b.sig
  | .leaf s _ => .leaf s
  | .input i _ => .input i
  | .nested _ κ s _ _ args _ => .nested κ.toIndArity κ.fields s fun i => (args i).sig

def BlockShape.sortIdx? (B : BlockShape nsorts) (name : Lean.Name) : Option (Fin nsorts) :=
  (List.finRange nsorts).find? fun s => (B.sorts s).name == name

partial def describe (defs : Export.Definitions) (table : Table) (B : BlockShape nsorts)
    (depth : Nat) (e : EExpr) : Option (FieldShape B.arity) := do
  let affected := fun t => mentionsSort B.sortIdx? t ||
    B.inputs.any fun i => occurs (B.params.length + depth - 1 - i.leanPos) t
  if !affected e then return .const e
  let e := Export.whnf defs e
  if !affected e then return .const e
  if let .forallE t b := e then
    if affected t then none
    return .pi t (← describe defs table B (depth + 1) b)
  let (head, args) := spineOf e
  if let .bvar j := head then
    if let some i := B.inputs.findFinIdx? (fun i =>
      B.params.length + depth == j + 1 + i.leanPos) then
      return .input i args
  if let .const name ls := head then
    if let some s := B.sortIdx? name then
      unless levelArgsOk B.levelParams ls && paramArgsOk B.params.length depth args do
        none
      let is := args.drop B.params.length
      if is.any affected then none
      return .leaf s is
    if let some (.ind pos s D) := table.find? name then
      let κ := D.sig
      let ⟨hs⟩ ← guardProof (s < κ.nsorts)
      unless args.length == D.params.length + κ.nindices ⟨s, hs⟩ do none
      let π ← D.order.perm (κ.nparams + κ.nnestables)
      let params ← (List.finRange κ.nparams).mapM fun p => do
        let arg ← args[(π.symm (p.castAdd _)).val]?
        if affected arg then none
        pure arg
      let inputs ← Fin.mapM fun i : Fin κ.nnestables => do
        let arg ← args[(π.symm (i.natAdd _)).val]?
        describe defs table B (depth + κ.arity i) (applyBound arg (κ.arity i))
      let is := args.drop D.params.length
      if is.any affected then none
      return .nested pos κ ⟨s, hs⟩ ls params inputs is
  none

structure Declaration (nsorts : Nat) extends BlockShape nsorts where
  fields (s : Fin nsorts) (c : Fin (toBlockShape.arity.nctors s))
    (j : Fin (toBlockShape.arity.ctors s c).nposFields) : FieldShape toBlockShape.arity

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
  bindings : List (Lean.Name × Binding)

def shapeBlock {α : Type} (table : Table) (I : EInductive α) (read : α → Option EExpr)
    (defs : Export.Definitions := {}) :
    Option (Declaration I.types.length) := do
  let types := I.types
  let ctors := I.ctors
  let ⟨hpos⟩ ← guardProof (0 < types.length)
  let first := types[0]
  if I.isUnsafe then none
  if types.any fun t => t.isImpredicative != first.isImpredicative ||
      t.isK != first.isK || t.hasLargeElim != first.hasLargeElim then none
  let lps := first.levelParams
  checkDistinctNames lps
  if ctors.length != (types.map (·.ctors.length)).sum then none
  let byName := Std.HashMap.ofList (ctors.map fun c => (c.name, c))
  if byName.size != ctors.length then none
  let sortIdx? : Lean.Name → Option (Fin types.length) := fun nm => types.findFinIdx? (·.name == nm)
  let type ← read first.type
  let (rev, _) ← takeForallsRevWhnf defs type first.numParams
  let params := rev.reverse
  let raw ← Fin.mapM fun s : Fin types.length => do
    let ty := types[s.val]
    let t ← if s.val == 0 then pure type else read ty.type
    let (_, rest) ← takeForallsRevWhnf defs t first.numParams
    let (indices, .sort level) := peelFieldForalls defs rest | none
    let ctors ← ty.ctors.mapM fun cname => do
      let c ← byName.get? cname
      readCtor defs sortIdx? lps params.length indices.length s ⟨c.name, ← read c.type, c.isUnsafe⟩
    pure (RawSort.mk indices level ctors)
  let (ordinary, inputs) := (params.zipIdx.map fun (t, j) => Binder.mk j t).partitionMap fun p =>
    match nestable? defs table sortIdx? params raw p with
    | some input => .inr input
    | none => .inl p
  let order ← FieldOrder.ofPositions (ordinary.map (·.leanPos) ++ inputs.map (·.leanPos)).toArray
  let sorts ← Fin.mapM fun s : Fin types.length => do
    let sort := raw s
    let shapes ← sort.ctors.mapM (shapeCtor sortIdx? params.length inputs.toArray)
    let t := types[s.val]
    pure (SortData.mk t.name t.hasProjections t.hasEta sort.indices.reverse
      sort.level shapes.toArray)
  let B : BlockShape types.length :=
    ⟨lps, params, order, ordinary.toArray, inputs.toArray, sorts,
      first.isImpredicative, first.isK, first.hasLargeElim⟩
  let fields ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM fun c : Fin (B.arity.nctors s) =>
      Fin.mapM fun j : Fin (B.arity.ctors s c).nposFields =>
        let f := ((B.sorts s).shapes[c.val]'c.isLt).posFields[j.val]'j.isLt
        describe defs table B f.leanPos f.type
  pure ⟨B, fields⟩

end Metalean.Checker.Frontend
