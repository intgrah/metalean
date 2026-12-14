/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Pre
public import Metalean.Frontend.Translate
import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Metalean.Frontend

open Lean (Name)

variable {ζ : Sigs} {nsorts : Nat}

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

structure OrdField where
  leanPos : Nat
  type : Export.Expr

structure RecField (nsorts : Nat) where
  leanPos : Nat
  bindersRev : List Export.Expr
  target : Fin nsorts
  indices : List Export.Expr

structure CtorShape (nsorts : Nat) where
  name : Name
  order : FieldOrder
  ords : List OrdField
  recs : List (RecField nsorts)
  resultIndices : List Export.Expr

def CtorShape.toSig (shape : CtorShape nsorts) : CtorSig nsorts where
  nfields := shape.ords.length
  nrecFields := shape.recs.length
  recursiveArity r := (shape.recs[r.val]'r.isLt).bindersRev.length
  recursiveTarget r := (shape.recs[r.val]'r.isLt).target

def CtorShape.toSigCached (shape : CtorShape nsorts) : CtorSig nsorts :=
  let arity := (shape.recs.map (·.bindersRev.length)).toArray
  let target := (shape.recs.map (·.target)).toArray
  { nfields := shape.ords.length
    nrecFields := shape.recs.length
    recursiveArity := fun r => arity[r.val]'(by simp [arity])
    recursiveTarget := fun r => target[r.val]'(by simp [target]) }

@[csimp] theorem CtorShape.toSig_eq_cached :
    @CtorShape.toSig = @CtorShape.toSigCached := by
  funext nsorts shape
  simp [CtorShape.toSig, CtorShape.toSigCached]

def mentionsSort (sortIdx? : Name → Option (Fin nsorts)) : Export.Expr → Bool
  | .bvar _ | .sort _ | .natLit _ | .stringLit _ => false
  | .const name _ => (sortIdx? name).isSome
  | .app fn arg => mentionsSort sortIdx? fn || mentionsSort sortIdx? arg
  | .lam type body | .forallE type body =>
    mentionsSort sortIdx? type || mentionsSort sortIdx? body
  | .letE type value body =>
    mentionsSort sortIdx? type || mentionsSort sortIdx? value || mentionsSort sortIdx? body
  | .proj _ _ struct => mentionsSort sortIdx? struct

def classifyField (defs : Export.Definitions) (sortIdx? : Name → Option (Fin nsorts)) (lps : List Name)
    (nparams leanPos : Nat) (type : Export.Expr) :
    Except Failure (OrdField ⊕ RecField nsorts) := do
  let (binders, codomain) := peelFieldForalls defs type
  if binders.any (mentionsSort sortIdx?) then throw (.reject .positivity)
  let (head, args) := spineOf codomain
  if let .const name us := head then
    if let some target := sortIdx? name then
      let indices := args.drop nparams
      unless levelArgsOk lps us && paramArgsOk nparams (leanPos + binders.length) args do
        throw (.reject .positivity)
      if indices.any (mentionsSort sortIdx?) then throw (.reject .positivity)
      return .inr { leanPos, bindersRev := binders.reverse, target, indices }
  if mentionsSort sortIdx? codomain then throw (.decline .unreducedOccurrence)
  return .inl { leanPos, type }

def shapeCtor (defs : Export.Definitions) (sortIdx? : Name → Option (Fin nsorts)) (lps : List Name)
    (nparams nindices : Nat) (s : Fin nsorts) (ctor : Export.Constructor) :
    Except Failure (CtorShape nsorts) := do
  let (binders, codomain) := peelForalls ctor.type
  if binders.length < nparams then throw (.reject .arity)
  let fieldTypes := binders.drop nparams
  let fields ← fieldTypes.zipIdx.mapM fun (type, leanPos) =>
    classifyField defs sortIdx? lps nparams leanPos type
  let (ords, recs) := fields.partitionMap id
  let (head, args) := spineOf codomain
  match head with
  | .const name us =>
    if sortIdx? name != some s then throw (.reject .shape)
    else if !levelArgsOk lps us then throw (.reject .shape)
    else if !paramArgsOk nparams fieldTypes.length args then throw (.reject .shape)
    else if args.length != nparams + nindices then throw (.reject .arity)
    else
      let order ← FieldOrder.ofPositions (ords.map (·.leanPos) ++ recs.map (·.leanPos)).toArray
      pure { name := ctor.name, order, ords, recs, resultIndices := args.drop nparams }
  | _ => throw (.reject .shape)

def fieldScope (order : FieldOrder) (nparams leanPos target : Nat) : Scope target :=
  fun k =>
    if k < leanPos then
      let q := leanPos - 1 - k
      match order.toMeta[q]? with
      | some o =>
        if h : nparams + o.val < target then some ⟨nparams + o.val, h⟩ else none
      | none => none
    else
      let p := k - leanPos
      if h : p < nparams ∧ nparams ≤ target then some ⟨nparams - 1 - p, by omega⟩ else none

structure SortData (nsorts : Nat) where
  indicesRev : List Export.Expr
  level : Export.Level
  shapes : List (CtorShape nsorts)

def indSigOf (nlevels nparams nsorts : Nat) (sd : Fin nsorts → SortData nsorts) : IndSig where
  nlevels := nlevels
  nparams := nparams
  nsorts := nsorts
  nindices s := (sd s).indicesRev.length
  nctors s := (sd s).shapes.length
  ctors s c := ((sd s).shapes[c.val]'c.isLt).toSig

def indSigOfCached (nlevels nparams nsorts : Nat) (sd : Fin nsorts → SortData nsorts) : IndSig :=
  let nindices := Array.ofFn fun s => (sd s).indicesRev.length
  let ctors := Array.ofFn fun s => ((sd s).shapes.map CtorShape.toSig).toArray
  { nlevels, nparams, nsorts
    nindices := fun s => nindices[s.val]'(by simp [nindices])
    nctors := fun s => (ctors[s.val]'(by simp [ctors])).size
    ctors := fun s c => (ctors[s.val]'(by simp [ctors]))[c.val]'c.isLt }

@[csimp] theorem indSigOf_eq_cached : @indSigOf = @indSigOfCached := by
  funext nlevels nparams nsorts sd
  simp! [indSigOf, indSigOfCached]
  apply Function.hfunext rfl
  intro s₁ s₂ hs
  cases hs
  apply Function.hfunext (by simp)
  intro c₁ c₂ hc
  have hc' : c₁.val = c₂.val := (Fin.heq_ext_iff (by simp)).mp hc
  simp [hc']

structure BlockResult (P : IndSig → Type) where
  ι : IndSig
  pre : P ι
  bindings : List (Name × Binding)

def blockBindings (pos : Nat) (types : List Export.InductiveType)
    (sd : Fin types.length → SortData types.length) : List (Name × Binding) :=
  let orders := Array.ofFn fun s => ((sd s).shapes.map (·.order)).toArray
  types.zipIdx.flatMap (fun (ty, s) =>
    [(ty.name, .ind pos s), (ty.name.str "rec", .recr pos s orders)]) ++
    (List.finRange types.length).flatMap fun s =>
      (sd s).shapes.zipIdx.map fun (ctor, c) => (ctor.name, .ctor pos s c ctor.order)

def blockFailure (types : List Export.InductiveType) : Failure → Failure
  | .reject (.unknownName name) =>
    if types.any (·.name == name) then .reject .positivity else .reject (.unknownName name)
  | f => f

variable (leanElim : Bool) (E : Env ζ) (table : Table) (lps : List Name) (project : Projector ζ)

def buildClosed : (rev : List Export.Expr) → Except Failure (Ctx ζ lps.length 0 rev.length)
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildClosed rest
    let t' ← translate leanElim E table lps project Γ (Scope.id rest.length) t
    pure (Γ.snoc t')

def buildFrom {m : Nat} (base : Ctx ζ lps.length 0 m) (ρ : Scope m) :
    (rev : List Export.Expr) → Except Failure (Ctx ζ lps.length m (m + rev.length))
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildFrom base ρ rest
    let t' ← translate leanElim E table lps project (base ++ Γ) (ρ.pushN rest.length) t
    pure (Γ.snoc t')

def preRecField (nparams : Nat) (sd : Fin nsorts → SortData nsorts) (order : FieldOrder)
    (nfields : Nat) (Γ : Ctx ζ lps.length 0 (nparams + nfields)) (rf : RecField nsorts) :
    Except Failure (Metalean.RecField ζ (indSigOf lps.length nparams nsorts sd) nfields
      rf.bindersRev.length rf.target) := do
  let ρ := fieldScope order nparams rf.leanPos (nparams + nfields)
  let telescope ← buildFrom leanElim E table lps project Γ ρ rf.bindersRev
  let is ← rf.indices.mapM (translate leanElim E table lps project (Γ ++ telescope) (ρ.pushN rf.bindersRev.length))
  pure ⟨telescope, ← tupleOf (sd rf.target).indicesRev.length is⟩

def ordinaryFields (nparams : Nat) (params : Ctx ζ lps.length 0 nparams)
    (shape : CtorShape nsorts) :
    (count : Nat) → count ≤ shape.ords.length →
      Except Failure (Ctx ζ lps.length nparams (nparams + count))
  | 0 => fun _ => pure .nil
  | count + 1 => fun h => do
    let Δ ← ordinaryFields nparams params shape count (by omega)
    let field := shape.ords[count]'(by omega)
    let t ← translate leanElim E table lps project (params ++ Δ)
      (fieldScope shape.order nparams field.leanPos (nparams + count)) field.type
    pure (Δ.snoc t)

def preCtorOf (nparams : Nat) (params : Ctx ζ lps.length 0 nparams)
    (sd : Fin nsorts → SortData nsorts) (s : Fin nsorts)
    (shape : CtorShape nsorts) :
    Except Failure (PreCtorDecl ζ (indSigOf lps.length nparams nsorts sd) s shape.toSig) := do
  let fields ← ordinaryFields leanElim E table lps project nparams params shape shape.ords.length le_rfl
  let ordinary := fun f : Fin shape.ords.length =>
    fields.entry (p := nparams + f.val) (by omega) (by omega)
  let recursive : (r : Fin shape.recs.length) →
      Metalean.RecField ζ (indSigOf lps.length nparams nsorts sd) shape.ords.length
        (shape.recs[r.val]'r.isLt).bindersRev.length
        (shape.recs[r.val]'r.isLt).target ←
    Fin.mapM fun r =>
      preRecField leanElim E table lps project nparams sd shape.order shape.ords.length (params ++ fields)
        (shape.recs[r.val]'r.isLt)
  let tis ← shape.resultIndices.mapM (translate leanElim E table lps project (params ++ fields)
    (fieldScope shape.order nparams shape.order.size (nparams + shape.ords.length)))
  let targetIndices ← tupleOf (sd s).indicesRev.length tis
  pure { ordinary, recursive, targetIndices }

structure BlockShape (types : List Export.InductiveType) where
  nonempty : 0 < types.length
  paramsRev : List Export.Expr
  sorts : Fin types.length → SortData types.length

def shapeBlock (types : List Export.InductiveType) (ctors : List Export.Constructor)
    (recNames : List Name) (defs : Export.Definitions := ∅) : Except Failure (BlockShape types) := do
  if hpos : 0 < types.length then
    let first := types[0]
    if types.any (·.isUnsafe) then throw (.decline .unsafe)
    if types.any (·.numNested != 0) then throw (.decline .nested)
    if recNames.length != types.length then throw (.reject .arity)
    let lps := first.levelParams
    if lps.eraseDups.length != lps.length then throw (.reject .duplicateLevelParam)
    if types.any (·.levelParams != lps) then throw (.reject .shape)
    if ctors.any (·.levelParams != lps) then throw (.reject .shape)
    if types.any (·.numParams != first.numParams) then throw (.reject .arity)
    if ctors.length != (types.map (·.ctors.length)).sum then throw (.reject .shape)
    let byName := Std.HashMap.ofList (ctors.map fun c => (c.name, c))
    if byName.size != ctors.length then throw (.reject .duplicateName)
    let sortIdx? : Name → Option (Fin types.length) := fun nm =>
      types.findFinIdx? (·.name == nm)
    let (paramBindersRev, _) ← takeForallsRevWhnf defs first.type first.numParams
    let sd ← Fin.mapM fun s : Fin types.length => do
      let ty := types[s.val]
      let (_, rest) ← takeForallsRevWhnf defs ty.type first.numParams
      let (indicesRev, .sort level) ← takeForallsRevWhnf defs rest ty.numIndices
        | throw (.reject .shape)
      let shapes ← ty.ctors.mapM fun cname => do
        let some c := byName.get? cname | throw (.reject .shape)
        shapeCtor defs sortIdx? lps paramBindersRev.length ty.numIndices s c
      pure ({ indicesRev, level, shapes } : SortData types.length)
    pure ⟨hpos, paramBindersRev, sd⟩
  else throw (.reject .shape)

def analyzeBlock (leanElim : Bool) (E : Env ζ) (table : Table) (project : Projector ζ) (types : List Export.InductiveType)
    (ctors : List Export.Constructor) (recNames : List Name) (defs : Export.Definitions := ∅) :
    Except Failure (BlockResult (PreInductive ζ)) := do
  let ⟨hpos, paramBindersRev, sd⟩ ← shapeBlock types ctors recNames defs
  let lps := types[0].levelParams
  let levels ← Fin.mapM fun s : Fin types.length => translateLevel lps (sd s).level
  let level := levels ⟨0, hpos⟩
  if ∃ s, levels s ≠ level then throw (.reject .shape)
  let params ← buildClosed leanElim E table lps project paramBindersRev
  let indices ← Fin.mapM fun s : Fin types.length =>
    buildFrom leanElim E table lps project params (Scope.id paramBindersRev.length) (sd s).indicesRev
  let preCtors ← Fin.mapM fun s : Fin types.length =>
    Fin.mapM fun c : Fin (sd s).shapes.length =>
      preCtorOf leanElim E table lps project paramBindersRev.length params sd s ((sd s).shapes[c.val]'c.isLt)
  pure {
    ι := indSigOf lps.length paramBindersRev.length types.length sd
    pre := { params, indices, level, ctors := preCtors }
    bindings := blockBindings ζ.length types sd }

end Metalean.Frontend
