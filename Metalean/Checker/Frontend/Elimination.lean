/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Frontend.Inductive

@[expose] public section

namespace Metalean.Checker.Frontend

def boundVars (n k : Nat) : List EExpr :=
  (List.range n).map fun i => .bvar (n + k - 1 - i)

def applyArgs (e : EExpr) (args : List EExpr) : EExpr :=
  args.foldl .app e

def Block.minorCount (B : Block) : Nat :=
  B.sorts.foldl (fun n s => n + s.ctors.size) 0

def Specialization.inst (S : Specialization) (depth : Nat) (e : EExpr) : EExpr :=
  let ls := S.block.levelParams.zip S.levels
  let ps := S.params.reverse.toArray
  (e.instLevels fun p => (ls.lookup p).getD (.param p)).subst fun i =>
    if i < depth then .bvar i else
    match ps[i - depth]? with
    | some a => a.rename (· + depth)
    | none => .bvar i

def Specialization.specialize (S : Specialization) (ts : List EExpr) : List EExpr :=
  ts.zipIdx.map fun (t, j) => S.inst j t

def Specialization.matches (S : Specialization) (ls : List ELevel)
    (ps : List EExpr) (depth : Nat) : Bool :=
  S.levels == ls && S.params.map (·.rename (· + depth)) == ps

partial def specializations (table : Table) (defs : Export.Definitions)
    (pos : Nat) (B : Block) : Option (Array Specialization) := do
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
          let some (.ind p _ D) := table.find? name | continue
          let ps := args.take D.params.length
          if !ps.any (mentionsSort fun nm => B.sorts.findFinIdx? (·.name == nm)) then continue
          let depth := j + doms.length
          if ps.any fun e => (List.range depth).any (occurs · e) then none
          if blocks.any fun T => T.pos == p && T.matches ls ps depth then continue
          if D.sig.isK || (B.sig.isImpredicative && D.sig.hasProjections.any id) then none
          blocks := blocks.push ⟨p, D, ls, ps.map (·.rename (· - depth)), motives, minors⟩
          motives := motives + D.sorts.size
          minors := minors + D.minorCount
    i := i + 1
  pure blocks

structure Occurrence where
  index : Nat
  sort : Nat
  indices : List EExpr

def occurrence? (blocks : Array Specialization) (depth : Nat) (e : EExpr) :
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
    {α : IndArity} (depth : Nat) (e : EExpr) (d : FieldSig α) :
    Option Traversal := do
  let (doms, cod) := peelFieldForalls defs e
  let some occ := occurrence? blocks (depth + doms.length) cod | return .skip
  match d with
  | .const => none
  | .leaf _ => return .leaf
  | .input _ => return .input
  | .pi b =>
    let .forallE _ body := Export.whnf defs e | none
    return .pi (← traversal defs blocks (depth + 1) body b)
  | .nested κ _ _ ds =>
    let S ← blocks[occ.index]?
    let π ← S.block.order.perm (κ.nparams + κ.nnestables)
    let args ← (List.finRange κ.nnestables).mapM fun i => do
      let arg ← S.params[(π.symm (i.natAdd _)).val]?
      traversal defs blocks (κ.arity i) (applyBound arg (κ.arity i)) (ds i)
    return .nested occ.index args.toArray

structure Minor where
  type : EExpr
  adapter : EExpr
  choices : Array Traversal

structure Elimination where
  params : List EExpr
  motives : List EExpr
  minors : Array Minor
  major : List EExpr

def Elimination.common (r : Elimination) : List EExpr :=
  r.params ++ r.motives ++ r.minors.toList.map (·.type)

def Elimination.binders (r : Elimination) : List EExpr :=
  r.common ++ r.major

@[inline] def Elimination.mapAdaptersM {m : Type → Type} [Monad m] {α : Type}
    (r : Elimination) (f : EExpr → m α) : m (Array α) :=
  r.minors.mapIdxM fun i minor =>
    let extra := r.minors.size - 1 - i + r.major.length
    f (minor.adapter.rename (· + extra))

def Specialization.major (S : Specialization) (sort : SortDecl) : List EExpr :=
  let indices := S.specialize sort.indices
  let params := S.params.map fun a => a.rename (· + indices.length)
  indices ++ [applyArgs (.const sort.name S.levels) (params ++ boundVars indices.length 0)]

def consumeTypeAnnotations : EExpr → EExpr
  | e@(.app (.const c _) a) =>
    if c == ``outParam || c == ``semiOutParam then consumeTypeAnnotations a else e
  | e@(.app (.app (.const c _) a) _) =>
    if c == ``optParam || c == ``autoParam then consumeTypeAnnotations a else e
  | e => e

def bindTelescope (binder : EExpr → EExpr → EExpr) (ts : List EExpr) (t : EExpr) : EExpr :=
  ts.foldr (fun a => binder (consumeTypeAnnotations a)) t

def shiftTelescope (extra : Nat) (ts : List EExpr) : List EExpr :=
  ts.zipIdx.map fun (t, j) => t.rename fun v => if v < j then v else v + extra

structure Hypothesis where
  field : Nat
  motive : Nat
  domains : List EExpr
  indices : List EExpr

def hypotheses (defs : Export.Definitions) (blocks : Array Specialization)
    (fields : List EExpr) : Option (Array Hypothesis) := do
  let mut hs := #[]
  for (t, j) in fields.zipIdx do
    let (ds, cod) := peelFieldForalls defs t
    if let some occ := occurrence? blocks (j + ds.length) cod then
      let T ← blocks[occ.index]?
      hs := hs.push ⟨j, T.motiveStart + occ.sort, ds, occ.indices⟩
  return hs

def Hypothesis.bind (h : Hypothesis) (binder : EExpr → EExpr → EExpr)
    (extra offset : Nat) (f : EExpr) : EExpr :=
  let move := fun k v => if v < k then v else
    if v < k + h.field then v + (offset - h.field) else v + (offset - h.field) + extra
  let ds := h.domains.zipIdx.map fun (a, k) => a.rename (move k)
  let is := h.indices.map fun a => a.rename (move ds.length)
  let x := applyBound (.bvar (offset - 1 - h.field)) ds.length
  bindTelescope binder ds (applyArgs (f.rename (· + ds.length)) (is ++ [x]))

def mkMinor (defs : Export.Definitions) (blocks : Array Specialization)
    (S : Specialization) (s : Fin S.block.sig.nsorts) (c : Fin (S.block.sig.nctors s))
    (nm nc : Nat) : Option Minor := do
  let ctor ← S.block.sorts[s.val]?.bind (·.ctors[c.val]?)
  let fields := S.specialize ctor.fields
  let nf := fields.length
  let χ := S.block.sig.ctors s c
  let hs ← hypotheses defs blocks fields
  let ihPos := hs.map (·.field)
  let ihs := hs.mapIdx fun i h =>
    h.bind .forallE nm (nf + i) (.bvar (nm + nf + i - 1 - h.motive))
  let binds := shiftTelescope nm fields ++ ihs.toList
  let count := binds.length
  let motive := EExpr.bvar (nm + count - 1 - (S.motiveStart + s.val))
  let params := S.params.map fun a => a.rename (· + count + nm)
  let value := applyArgs (.const ctor.name S.levels) (params ++ boundVars nf ihs.size)
  let indices := ctor.indices.map fun i =>
    (S.inst nf i).rename fun v => if v < nf then v + ihs.size else v + ihs.size + nm
  let type := (bindTelescope .forallE binds (applyArgs motive (indices ++ [value]))).rename (· + nc)
  let mut sources := #[]
  let mut qs := #[]
  for i in [:χ.nfields] do
    let j ← ctor.order.toLean[i]?
    sources := sources.push j.val
  for i in List.finRange χ.nposFields do
    let j ← ctor.order.toLean[χ.nfields + i.val]?
    let t ← fields[j.val]?
    qs := qs.push (← traversal defs blocks j.val t (S.block.sig.fields s c i))
    sources := sources.push j.val
    sources := sources.push ((ihPos.findIdx? (· == j.val)).map (nf + ·) |>.getD j.val)
  unless (List.range count).all sources.contains do none
  let mut domains := #[]
  for (src, k) in sources.toList.zipIdx do
    let dom ← binds[src]?
    for j in [:src] do
      if occurs (src - 1 - j) dom && sources.idxOf j ≥ k then none
    let dom := dom.rename fun v =>
      if v < src then k - 1 - sources.idxOf (src - 1 - v)
      else v - src + k + nc + 1
    domains := domains.push dom
  let args := (List.range count).map fun j => EExpr.bvar (sources.size - 1 - sources.idxOf j)
  let body := applyArgs (.bvar sources.size) args
  pure ⟨type, domains.toList.foldr .lam body, qs⟩

def elimination (defs : Export.Definitions) (blocks : Array Specialization)
    (index s : Nat) (u : ELevel) (ls : List ELevel) : Option Elimination := do
  let root ← blocks[0]?
  unless root.levels.length == ls.length do none
  let levels := root.block.levelParams.zip ls
  let inst := fun p => (levels.lookup p).getD (.param p)
  let S ← blocks[index]?
  let sort ← S.block.sorts[s]?
  let mut motives := #[]
  for T in blocks do
    for decl in T.block.sorts do
      let ds := (T.major decl).map (·.instLevels inst)
      motives := motives.push ((bindTelescope .forallE ds (.sort u)).rename (· + motives.size))
  let nm := motives.size
  let mut minors := #[]
  for T in blocks do
    for t in List.finRange T.block.sig.nsorts do
      for c in List.finRange (T.block.sig.nctors t) do
        let m ← mkMinor defs blocks T t c nm minors.size
        minors := minors.push { m with
          type := m.type.instLevels inst
          adapter := m.adapter.instLevels inst }
  let major := shiftTelescope (nm + minors.size) ((S.major sort).map (·.instLevels inst))
  pure ⟨root.block.params.map (·.instLevels inst), motives.toList, minors, major⟩

def Specialization.minor (S : Specialization) (s : Fin S.block.sig.nsorts)
    (c : Fin (S.block.sig.nctors s)) : Nat :=
  S.minorStart + (Fin.encodeSigma S.block.sig.nctors ⟨s, c⟩).val

structure Recursors where
  names : Array Lean.Name
  levelParams : List Lean.Name
  common : List EExpr
  numMinors : Nat

def Recursors.rule (r : Recursors) (defs : Export.Definitions) (blocks : Array Specialization)
    (S : Specialization) (s : Fin S.block.sig.nsorts) (c : Fin (S.block.sig.nctors s)) :
    Option ERecursorRule := do
  let ctor ← S.block.sorts[s.val]?.bind (·.ctors[c.val]?)
  let fields := S.specialize ctor.fields
  let nf := fields.length
  let extra := r.names.size + r.numMinors
  let hs ← hypotheses defs blocks fields
  let ihs ← hs.toList.mapM fun h => do
    let name ← r.names[h.motive]?
    let f := applyArgs (.const name (r.levelParams.map .param)) (boundVars r.common.length nf)
    return h.bind .lam extra nf f
  let minor := EExpr.bvar (r.numMinors + nf - 1 - S.minor s c)
  let body := applyArgs minor (boundVars nf 0 ++ ihs)
  let rhs := bindTelescope .lam (r.common ++ shiftTelescope extra fields) body
  return ⟨ctor.name, nf, rhs⟩

def Recursors.derive (r : Recursors) (defs : Export.Definitions) (blocks : Array Specialization)
    (B : Block) (S : Specialization) (s : Fin S.block.sig.nsorts) : Option ERecursor := do
  let sort ← S.block.sorts[s.val]?
  let i := S.motiveStart + s.val
  let extra := r.names.size + r.numMinors
  let major := shiftTelescope extra (S.major sort)
  let motive := EExpr.bvar (extra + major.length - 1 - i)
  let type := bindTelescope .forallE (r.common ++ major)
    (applyArgs motive (boundVars major.length 0))
  let rules ← if B.sig.hasLargeElim then
    (List.finRange (S.block.sig.nctors s)).mapM (r.rule defs blocks S s)
  else pure []
  return {
    name := ← r.names[i]?
    levelParams := r.levelParams
    type
    isUnsafe := false
    k := B.sig.isK
    numIndices := sort.indices.length
    numMinors := r.numMinors
    numMotives := r.names.size
    numParams := B.params.length
    rules
    all := B.sorts.toList.map (·.name) }

def blockBindings (table : Table) (defs : Export.Definitions) (pos : Nat) (B : Block)
    (recs : List ERecursor) : Option (List (Lean.Name × Binding)) := do
  let blocks ← specializations table defs pos B
  let first ← B.sorts[0]?
  let mut names := #[]
  let mut bindings := #[]
  for (S, i) in blocks.toList.zipIdx do
    for (sort, s) in S.block.sorts.toList.zipIdx do
      if i == 0 then
        bindings := bindings.push (sort.name, Binding.ind pos s B)
        names := names.push (sort.name.str "rec")
        for (ctor, c) in sort.ctors.toList.zipIdx do
          bindings := bindings.push (ctor.name, .ctor pos s c B)
      else
        let idx := S.motiveStart + s + 1 - B.sorts.size
        names := names.push (first.name.str s!"rec_{idx}")
  guard (names.size == recs.length)
  let mut supplied := Std.HashMap.ofList (recs.map fun r => (r.name, r))
  let (u, lps) ← if B.sig.hasLargeElim then do
    let name ← (List.range (B.levelParams.length + 1)).findSome? fun i =>
      let n := if i == 0 then `u else Lean.Name.str .anonymous s!"u_{i}"
      if B.levelParams.contains n then none else some n
    pure (ELevel.param name, name :: B.levelParams)
  else pure (.zero, B.levelParams)
  let e ← elimination defs blocks 0 0 u (B.levelParams.map .param)
  let r : Recursors := ⟨names, lps, e.common, e.minors.size⟩
  for (S, i) in blocks.toList.zipIdx do
    for s in List.finRange S.block.sig.nsorts do
      let expected ← r.derive defs blocks B S s
      let actual ← supplied.get? expected.name
      guard (actual == expected)
      supplied := supplied.erase expected.name
      bindings := bindings.push (expected.name, .recr blocks i s.val)
  guard supplied.isEmpty
  return bindings.toList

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

end Metalean.Checker.Frontend
