/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Frontend.Inductive

@[expose] public section

namespace Metalean.Frontend

open Lean (Name)

def boundVars (n k : Nat) : List Export.Expr :=
  (List.range n).map fun i => .bvar (n + k - 1 - i)

def applyArgs (e : Export.Expr) (args : List Export.Expr) : Export.Expr :=
  args.foldl .app e

def Block.minorCount (B : Block) : Nat :=
  B.sorts.foldl (fun n s => n + s.ctors.size) 0

def Specialization.inst (S : Specialization) (depth : Nat) (e : Export.Expr) : Export.Expr :=
  let ls := S.block.levelParams.zip S.levels
  let ps := S.params.reverse.toArray
  (e.instLevels fun p => (ls.lookup p).getD (.param p)).subst fun i =>
    if i < depth then .bvar i else
    match ps[i - depth]? with
    | some a => a.rename (· + depth)
    | none => .bvar i

def Specialization.specialize (S : Specialization) (ts : List Export.Expr) : List Export.Expr :=
  ts.zipIdx.map fun (t, j) => S.inst j t

def Specialization.matches (S : Specialization) (ls : List Export.Level)
    (ps : List Export.Expr) (depth : Nat) : Bool :=
  S.levels == ls && S.params.map (·.rename (· + depth)) == ps

partial def specializations (table : Table) (defs : Export.Definitions)
    (pos : Nat) (B : Block) : Except Failure (Array Specialization) := do
  let root : Specialization := ⟨pos, B, B.levelParams.map .param, boundVars B.params.length 0, 0, 0⟩
  let mut blocks := #[root]
  let mut motives := B.sorts.size
  let mut minors := B.minorCount
  let mut i := 0
  while h : i < blocks.size do
    let S := blocks[i]
    for sort in S.block.sorts do
      for ctor in sort.ctors do
        for (type, j) in (S.specialize ctor.fields).zipIdx do
          let (doms, cod) := peelFieldForalls defs type
          let (.const name ls, args) := spineOf cod | continue
          let some (.ind p _ D) := table.get? name | continue
          let ps := args.take D.params.length
          if !ps.any (mentionsSort fun nm => B.sorts.findFinIdx? (·.name == nm)) then continue
          let depth := j + doms.length
          if ps.any fun e => (List.range depth).any (occurs · e) then throw (.reject .positivity)
          if blocks.any fun T => T.pos == p && T.matches ls ps depth then continue
          blocks := blocks.push ⟨p, D, ls, ps.map (·.rename (· - depth)), motives, minors⟩
          motives := motives + D.sorts.size
          minors := minors + D.minorCount
    i := i + 1
  pure blocks

def blockBindings (table : Table) (defs : Export.Definitions)
    (pos : Nat) (B : Block) : Except Failure (List (Name × Binding)) := do
  let blocks ← specializations table defs pos B
  let some first := B.sorts[0]? | throw (.reject .shape)
  let mut bindings := #[]
  for (sort, s) in B.sorts.toList.zipIdx do
    bindings := bindings.push (sort.name, Binding.ind pos s B)
    bindings := bindings.push (sort.name.str "rec", .recr blocks 0 s)
    for (ctor, c) in sort.ctors.toList.zipIdx do
      bindings := bindings.push (ctor.name, .ctor pos s c B)
  for (S, i) in blocks.toList.zipIdx.drop 1 do
    for s in [:S.block.sorts.size] do
      let idx := S.motiveStart + s + 1 - B.sorts.size
      bindings := bindings.push (first.name.str s!"rec_{idx}", .recr blocks i s)
  pure bindings.toList

structure Occurrence where
  index : Nat
  sort : Nat
  indices : List Export.Expr

def occurrence? (blocks : Array Specialization) (depth : Nat) (e : Export.Expr) :
    Option Occurrence := do
  let (.const name ls, args) := spineOf e | none
  for (S, i) in blocks.toList.zipIdx do
    if let some s := S.block.sorts.findIdx? (·.name == name) then
      if S.matches ls (args.take S.params.length) depth then
        return ⟨i, s, args.drop S.params.length⟩
  none

inductive Traversal where
  | skip
  | pi (body : Traversal)
  | leaf
  | input
  | nested (index : Nat) (args : Array Traversal)
deriving Inhabited

partial def traversal (defs : Export.Definitions) (blocks : Array Specialization)
    {α : IndArity} (depth : Nat) (e : Export.Expr) (d : FieldSig α) :
    Except Failure Traversal := do
  let (doms, cod) := peelFieldForalls defs e
  let some occ := occurrence? blocks (depth + doms.length) cod | return .skip
  match d with
  | .const => throw (.reject .positivity)
  | .leaf _ => return .leaf
  | .input _ => return .input
  | .pi b =>
    let .forallE _ body := Export.whnf defs e | throw (.reject .shape)
    return .pi (← traversal defs blocks (depth + 1) body b)
  | .nested κ _ _ ds =>
    let some S := blocks[occ.index]? | throw .internal
    let π ← S.block.order.perm (κ.nparams + κ.nnestables)
    let args ← (List.finRange κ.nnestables).mapM fun i => do
      let some arg := S.params[(π.symm (i.natAdd _)).val]? | throw .internal
      traversal defs blocks (κ.arity i) (applyBound arg (κ.arity i)) (ds i)
    return .nested occ.index args.toArray

structure Minor where
  type : Export.Expr
  adapter : Export.Expr
  choices : Array Traversal

structure Elimination where
  params : List Export.Expr
  motives : List Export.Expr
  minors : Array Minor
  major : List Export.Expr

def Elimination.binders (r : Elimination) : List Export.Expr :=
  r.params ++ r.motives ++ r.minors.toList.map (·.type) ++ r.major

def Specialization.major (S : Specialization) (sort : SortDecl) : List Export.Expr :=
  let indices := S.specialize sort.indices
  let params := S.params.map fun a => a.rename (· + indices.length)
  indices ++ [applyArgs (.const sort.name S.levels) (params ++ boundVars indices.length 0)]

def mkForalls (ts : List Export.Expr) (t : Export.Expr) : Export.Expr :=
  ts.foldr .forallE t

def mkMinor (defs : Export.Definitions) (blocks : Array Specialization)
    (S : Specialization) (s : Fin S.block.sig.nsorts) (c : Fin (S.block.sig.nctors s))
    (nm nc : Nat) : Except Failure Minor := do
  let some ctor := S.block.sorts[s.val]?.bind (·.ctors[c.val]?) | throw .internal
  let fields := S.specialize ctor.fields
  let nf := fields.length
  let χ := S.block.sig.ctors s c
  let mut ihs := #[]
  let mut ihPos := #[]
  for (t, j) in fields.zipIdx do
    let (doms, cod) := peelFieldForalls defs t
    if let some occ := occurrence? blocks (j + doms.length) cod then
      let some T := blocks[occ.index]? | throw .internal
      let offset := nf + ihs.size
      let ms := Export.Expr.bvar (nm + offset + doms.length - 1 - (T.motiveStart + occ.sort))
      let x := applyBound (.bvar (offset - 1 - j)) doms.length
      let move := fun k v => if v < k then v else
        if v < k + j then v + (offset - j) else v + (offset - j) + nm
      let is := occ.indices.map fun a => a.rename (move doms.length)
      let ds := doms.zipIdx.map fun (a, k) => a.rename (move k)
      ihPos := ihPos.push j
      ihs := ihs.push (mkForalls ds (applyArgs ms (is ++ [x])))
  let fds := fields.zipIdx.map fun (t, j) => t.rename fun v => if v < j then v else v + nm
  let binds := fds ++ ihs.toList
  let count := binds.length
  let motive := Export.Expr.bvar (nm + count - 1 - (S.motiveStart + s.val))
  let params := S.params.map fun a => a.rename (· + count + nm)
  let value := applyArgs (.const ctor.name S.levels) (params ++ boundVars nf ihs.size)
  let indices := ctor.indices.map fun i =>
    (S.inst nf i).rename fun v => if v < nf then v + ihs.size else v + ihs.size + nm
  let type := (mkForalls binds (applyArgs motive (indices ++ [value]))).rename (· + nc)
  let mut sources := #[]
  let mut qs := #[]
  for i in [:χ.nfields] do
    let some j := ctor.order.toLean[i]? | throw .internal
    sources := sources.push j.val
  for i in List.finRange χ.nrecFields do
    let some j := ctor.order.toLean[χ.nfields + i.val]? | throw .internal
    let some t := fields[j.val]? | throw .internal
    qs := qs.push (← traversal defs blocks j.val t (S.block.sig.fields s c i))
    sources := sources.push j.val
    sources := sources.push ((ihPos.findIdx? (· == j.val)).map (nf + ·) |>.getD j.val)
  unless (List.range count).all sources.contains do throw (.reject .shape)
  let mut domains := #[]
  for (src, k) in sources.toList.zipIdx do
    let some dom := binds[src]? | throw .internal
    for j in [:src] do
      if occurs (src - 1 - j) dom && sources.idxOf j ≥ k then throw (.reject .positivity)
    let dom := dom.rename fun v =>
      if v < src then k - 1 - sources.idxOf (src - 1 - v)
      else v - src + k + nc + 1
    domains := domains.push dom
  let args := (List.range count).map fun j => Export.Expr.bvar (sources.size - 1 - sources.idxOf j)
  let body := applyArgs (.bvar sources.size) args
  pure ⟨type, domains.toList.foldr .lam body, qs⟩

def elimination (defs : Export.Definitions) (blocks : Array Specialization)
    (index s : Nat) (u : Export.Level) (ls : List Export.Level) : Except Failure Elimination := do
  let some root := blocks[0]? | throw .internal
  unless root.levels.length == ls.length do throw (.reject .arity)
  let levels := root.block.levelParams.zip ls
  let inst := fun p => (levels.lookup p).getD (.param p)
  let some S := blocks[index]? | throw .internal
  let some sort := S.block.sorts[s]? | throw .internal
  let mut motives := #[]
  for T in blocks do
    for decl in T.block.sorts do
      let ds := (T.major decl).map (·.instLevels inst)
      motives := motives.push ((mkForalls ds (.sort u)).rename (· + motives.size))
  let nm := motives.size
  let mut minors := #[]
  for T in blocks do
    for t in List.finRange T.block.sig.nsorts do
      for c in List.finRange (T.block.sig.nctors t) do
        let m ← mkMinor defs blocks T t c nm minors.size
        minors := minors.push { m with type := m.type.instLevels inst, adapter := m.adapter.instLevels inst }
  let major := (S.major sort).zipIdx.map fun (t, j) =>
    (t.instLevels inst).rename fun v => if v < j then v else v + nm + minors.size
  pure ⟨root.block.params.map (·.instLevels inst), motives.toList, minors, major⟩

def Specialization.minor (S : Specialization) (s : Fin S.block.sig.nsorts)
    (c : Fin (S.block.sig.nctors s)) : Nat :=
  S.minorStart + (Fin.encodeSigma S.block.sig.nctors ⟨s, c⟩).val

inductive Path where
  | here
  | field (s c j : Nat) (rest : Path)
  | pi (rest : Path)
  | nested (rest : Path)
  | arg (i : Nat) (rest : Path)

mutual

partial def Elimination.path (r : Elimination) (blocks : Array Specialization)
    (target index : Nat) : Option Path := do
  if target == index then return .here
  let S ← blocks[index]?
  for s in List.finRange S.block.sig.nsorts do
    for c in List.finRange (S.block.sig.nctors s) do
      let m ← r.minors[S.minor s c]?
      for (q, j) in m.choices.toList.zipIdx do
        if let some p := r.fieldPath blocks target q then return .field s c j p
  none

partial def Elimination.fieldPath (r : Elimination) (blocks : Array Specialization)
    (target : Nat) : Traversal → Option Path
  | .skip | .leaf | .input => none
  | .pi b => .pi <$> r.fieldPath blocks target b
  | .nested index args => do
    if let some p := r.path blocks target index then return .nested p
    for (a, i) in args.toList.zipIdx do
      if let some p := r.fieldPath blocks target a then return .arg i p
    none

end

end Metalean.Frontend
