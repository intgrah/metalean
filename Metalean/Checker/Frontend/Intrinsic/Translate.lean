/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Frontend.Intrinsic.Elimination
public import Metalean.Checker.Shared.Inductive
public import Metalean.Checker.Shared.Source
public import Metalean.Syntax.Inductive.Pre
public import Metalean.Syntax.Structure

@[expose] public section

namespace Metalean.Checker.Frontend.Intrinsic

variable {ζ : Sigs} {ℓ n nsorts : Nat}

def bindName (table : Table) (name : Lean.Name) (b : Binding) : Option Table := do
  if table.contains name then none
  pure (table.insert name b)

def bindBlock (table : Table) (bindings : List (Lean.Name × Binding)) : Option Table :=
  bindings.foldlM (fun t (name, b) => bindName t name b) table

def translateLevel (lps : List Lean.Name) : ELevel → Option (Level lps.length)
  | .zero => pure .zero
  | .succ l => .succ <$> translateLevel lps l
  | .max l₁ l₂ => do pure (.max (← translateLevel lps l₁) (← translateLevel lps l₂))
  | .imax l₁ l₂ => do pure (.imax (← translateLevel lps l₁) (← translateLevel lps l₂))
  | .param name => .param <$> lps.finIdxOf? name

def tupleOf {α : Type*} : (k : Nat) → List α → Option (Fin k → α)
  | 0, [] => some nofun
  | 1, [x] => some fun _ => x
  | k, xs =>
    let a := xs.toArray
    if h : a.size = k then some fun i => a[i.val]'(by omega) else none

def translateLevels (lps : List Lean.Name) (k : Nat) (us : List ELevel) :
    Option (Fin k → Level lps.length) := do
  tupleOf k (← us.mapM (translateLevel lps))

abbrev Projector (ζ : Sigs) :=
  ∀ {ℓ n : Nat}, Ctx ζ ℓ 0 n → Lean.Name → Nat → Expr ζ ℓ n → Option Nat

def saturate (arity : Nat) (args : List (Expr ζ ℓ n))
    (node : ∀ {m}, (Fin arity → Expr ζ ℓ m) → Option (Expr ζ ℓ m))
    (tele : Unit → Option (Ctx ζ ℓ 0 arity)) : Option (Expr ζ ℓ n) :=
  applySaturated (fun e xs => e.appList xs) arity args node fun _ => do
    let Γ ← tele ()
    pure (Shared.Source.localType.apply Fin.elim0 (Γ.lam (← node Expr.var)))

def translateQuot (η : Head ζ .init_quot) (eqHead : Head ζ (.inductive Eq.sig))
    (args : List (Expr ζ ℓ n)) (us : List (Level ℓ)) :
    Export.QuotKind → Option (Expr ζ ℓ n)
  | .type => do
    let [u] := us | none
    saturate 2 args (fun a => pure (.quot η u (a 0) (a 1))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩)]
  | .ctor => do
    let [u] := us | none
    saturate 3 args (fun a => pure (.quotMk η u (a 0) (a 1) (a 2))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩), .var ⟨0, by omega⟩]
  | .lift => do
    let [u, v] := us | none
    saturate 6 args (fun a => pure (.quotLift η u v (a 0) (a 1) (a 2) (a 3) (a 4) (a 5))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩), .sort v,
        .forallE (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩),
        Quot.compatType eqHead v (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
          (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩),
        .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)]
  | .ind => do
    let [u] := us | none
    saturate 5 args (fun a => pure (.quotInd η u (a 0) (a 1) (a 2) (a 3) (a 4))) fun _ =>
      pure #t[.sort u, Quot.relType (.var ⟨0, by omega⟩),
        Quot.motiveType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩),
        Quot.minorType η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)
          (.var ⟨2, by omega⟩),
        .quot η u (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)]

inductive Literal where
  | nat (k : Nat)
  | str (s : String)
  | bytes (bs : ByteArray)
deriving BEq, Hashable

structure Bindings where
  names : Table
  literals : Std.HashMap Literal Nat

structure Translation (ζ : Sigs) (ℓ : Nat) where
  terms : Std.DHashMap (Nat × EExpr) (fun k => Option Nat × Expr ζ ℓ k.1) := ∅
  scope : Nat := 0
  next : Nat := 1
  projections : Nat := 0
  preserveApps : Bool := false

abbrev TranslateM (ζ : Sigs) (ℓ : Nat) := StateT (Translation ζ ℓ) Option

def underBinder {α : Type} (f : TranslateM ζ ℓ α) : TranslateM ζ ℓ α := do
  let scope := (← get).scope
  modify fun s => { s with scope := s.next, next := s.next + 1 }
  let b ← f
  modify fun s => { s with scope }
  return b

variable (E : Env ζ) (table : Bindings) (defs : Export.Definitions)
  (lps : List Lean.Name) (project : Projector ζ)

mutual

partial def translateBinding {n : Nat}
    (us : List ELevel) (args : List (Expr ζ lps.length n)) :
    Binding → Option (Expr ζ lps.length n)
  | .const pos => do
    let some ⟨.const _ nlevels, η⟩ := E.lookup pos | none
    let ls ← translateLevels lps nlevels us
    pure ((Expr.const η ls).appList args)
  | .quot pos kind => do
    let some ⟨.init_quot, η⟩ := E.lookup pos | none
    let us ← us.mapM (translateLevel lps)
    translateQuot η (E.get η).eqHead args us kind
  | .ind pos s B => do
    let some ⟨.inductive ι, η⟩ := E.lookup pos | none
    let sort ← B.sorts[s]?
    let ⟨hs⟩ ← guardProof (s < ι.nsorts)
    let s : Fin ι.nsorts := ⟨s, hs⟩
    let ls ← translateLevels lps ι.nlevels us
    let π ← B.order.perm (ι.nparams + ι.nnestables)
    saturate (ι.nparams + ι.nnestables + ι.nindices s) args
      (fun a =>
        let (ps, is) := (Fin.appendEquiv _ (ι.nindices s)).symm a
        pure ((indArgs η ls π ps).ind s (Vector.ofFn is).get))
      fun _ => bindingTele B us sort.indices _
  | .ctor pos s c B => do
    let some ⟨.inductive ι, η⟩ := E.lookup pos | none
    let ctor ← B.sorts[s]?.bind (·.ctors[c]?)
    let ⟨hs⟩ ← guardProof (s < ι.nsorts)
    let s : Fin ι.nsorts := ⟨s, hs⟩
    let ⟨hc⟩ ← guardProof (c < ι.nctors s)
    let c : Fin (ι.nctors s) := ⟨c, hc⟩
    let χ := ι.ctors s c
    let ls ← translateLevels lps ι.nlevels us
    let π ← B.order.perm (ι.nparams + ι.nnestables)
    let τ ← ctor.order.perm (χ.nfields + χ.nposFields)
    saturate (ι.nparams + ι.nnestables + (χ.nfields + χ.nposFields)) args
      (fun a =>
        let (ps, fs, xs) := ctorArgs (ι.nparams + ι.nnestables) χ τ a
        pure ((indArgs η ls π ps).ctor s c (Vector.ofFn fs).get (Vector.ofFn xs).get))
      fun _ => bindingTele B us ctor.fields _
  | .recr blocks index s => do
    let root ← blocks[0]?
    let some ⟨.inductive ι, η⟩ := E.lookup root.pos | none
    let (u, rest) ← recLevels ι us
    let ls ← translateLevels lps ι.nlevels rest
    let r ← elimination defs blocks index s u rest
    let Γ ← buildClosed r.binders.reverse
    let mins ← r.mapAdaptersM (translateWith (Thunk.pure Γ) (Thunk.pure Subst.id) (Scope.id _))
    let body ← eliminate E r blocks index s η ls (← translateLevel lps u) mins
    applySaturated (fun e xs => e.appList xs) r.binders.reverse.length args
      (fun σ => pure (Shared.Source.localType.apply σ body))
      fun _ => pure (Shared.Source.localType.apply Fin.elim0 (Γ.lam body))

partial def bindingTele (B : Block) (us : List ELevel) (ts : List EExpr) (k : Nat) :
    Option (Ctx ζ lps.length 0 k) := do
  let rev := B.bindingTeleRev us ts
  let ⟨h⟩ ← guardProof (rev.length = k)
  let Γ ← buildClosed rev
  pure (h ▸ Γ)

partial def buildClosed : (rev : List EExpr) → Option (Ctx ζ lps.length 0 rev.length)
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildClosed rest
    let t' ← translateWith (Thunk.pure Γ) (Thunk.pure Subst.id) (Scope.id rest.length) t
    pure (Γ.snoc t')

partial def translateWith {m n : Nat} (Γ : Thunk (Ctx ζ lps.length 0 m))
    (σ : Thunk (Subst ζ lps.length n m)) (ρ : Scope n) (e : EExpr) : Option (Expr ζ lps.length n) :=
  (translateSpine Γ σ ρ [] e).run' {}

partial def translateArg {m n : Nat} (Γ : Thunk (Ctx ζ lps.length 0 m))
    (σ : Thunk (Subst ζ lps.length n m)) (ρ : Scope n) (e : EExpr) :
    TranslateM ζ lps.length (Expr ζ lps.length n) := do
  if let some (scope, t) := (← get).terms.get? (n, e) then
    if scope.isNone then return t
    if scope == some (← get).scope then
      modify fun s => { s with projections := s.projections + 1 }
      return t
  let before := (← get).projections
  let t ← translateSpine Γ σ ρ [] e
  modify fun s =>
    let scope := if s.projections == before then none else some s.scope
    { s with terms := s.terms.insert (n, e) (scope, t) }
  return t

partial def translateSpine {m n : Nat} (Γ : Thunk (Ctx ζ lps.length 0 m))
    (σ : Thunk (Subst ζ lps.length n m)) (ρ : Scope n)
    (args : List (Expr ζ lps.length n)) :
    EExpr → TranslateM ζ lps.length (Expr ζ lps.length n)
  | .bvar i => do pure ((Expr.var (← ρ i)).appList args)
  | .sort l => do pure ((Expr.sort (← translateLevel lps l)).appList args)
  | .const name us => do
    let b ← table.names.find? name
    if (← get).preserveApps then
      return (← translateBinding us [] b).appList args
    liftM (translateBinding us args b)
  | .app fn arg => do
    let arg ← translateArg Γ σ ρ arg
    translateSpine Γ σ ρ (arg :: args) fn
  | .lam type body => do
    let A ← translateArg Γ σ ρ type
    let b ← underBinder <| translateArg ⟨fun _ => Γ.get.snoc (A.subst σ.get)⟩
      (σ.map Subst.lift) ρ.push body
    pure ((Expr.lam A b).appList args)
  | .forallE type body => do
    let A ← translateArg Γ σ ρ type
    let b ← underBinder <| translateArg ⟨fun _ => Γ.get.snoc (A.subst σ.get)⟩
      (σ.map Subst.lift) ρ.push body
    pure ((Expr.forallE A b).appList args)
  | .letE type value body => do
    let A ← translateArg Γ σ ρ type
    let v ← translateArg Γ σ ρ value
    let value := σ.map fun τ => v.subst τ
    let b ← underBinder <| translateArg Γ (σ.map fun τ => τ.extend value.get) ρ.push body
    pure ((Expr.letE A v b).appList args)
  | .proj name idx e => do
    modify fun s => { s with projections := s.projections + 1 }
    let x ← translateArg Γ σ ρ e
    pure ((Expr.proj (← project Γ.get name idx (x.subst σ.get)) x).appList args)
  | .natLit k => do liftM (translateBinding [] args (.const (← table.literals.get? (.nat k))))
  | .stringLit s => do liftM (translateBinding [] args (.const (← table.literals.get? (.str s))))
  | .byteArrayLit bs =>
      do liftM (translateBinding [] args (.const (← table.literals.get? (.bytes bs))))

end

def translate {n : Nat} (Γ : Ctx ζ lps.length 0 n) (ρ : Scope n) (e : EExpr) :
    Option (Expr ζ lps.length n) :=
  translateWith E table defs lps project (Thunk.pure Γ) (Thunk.pure Subst.id) ρ e

def buildFrom {m : Nat} (base : Ctx ζ lps.length 0 m) (ρ : Scope m) :
    (rev : List EExpr) → Option (Ctx ζ lps.length m (m + rev.length))
  | [] => pure #t[]
  | t :: rest => do
    let Γ ← buildFrom base ρ rest
    let t' ← translate E table defs lps project (base ++ Γ) (ρ.pushN rest.length) t
    pure (Γ.snoc t')

def prePosField {α : IndArity} {n : Nat} (Γ : Ctx ζ lps.length 0 n) (ρ : Scope n) :
    (f : FieldShape α) → Option (PrePosField ζ lps.length n f.sig)
  | .const t => .const <$> translate E table defs lps project Γ ρ t
  | .pi t b => do
    let dom ← translate E table defs lps project Γ ρ t
    return .pi dom (← prePosField (Γ.snoc dom) ρ.push b)
  | .leaf s is => do
    let is ← is.mapM (translate E table defs lps project Γ ρ)
    return .leaf (← tupleOf (α.nindices s) is)
  | .input i xs => do
    let xs ← xs.mapM (translate E table defs lps project Γ ρ)
    return .input (← tupleOf (α.arity i) xs)
  | .nested pos κ s us params args indices => do
    let some ⟨.inductive κ', η⟩ := E.lookup pos | none
    let ⟨h⟩ ← guardProof (κ' = κ)
    let η : Head ζ (.inductive κ) := h ▸ η
    let ls ← translateLevels lps κ.nlevels us
    let ps ← tupleOf κ.nparams (← params.mapM (translate E table defs lps project Γ ρ))
    let as ← Fin.mapM fun i : Fin κ.nnestables =>
      prePosField (Γ ++ (E.get η).block.inputTele ls ps i) (ρ.pushN (κ.arity i)) (args i)
    let is ← tupleOf (κ.nindices s) (← indices.mapM (translate E table defs lps project Γ ρ))
    return .nested η ls ps as is

def buildBinders {m : Nat} (Γ : Ctx ζ lps.length 0 m) (binders : Array Binder)
    (scope : (j : Nat) → Nat → Scope (m + j)) :
    (count : Nat) → (h : count ≤ binders.size := by omega) → Option (Ctx ζ lps.length m (m + count))
  | 0 => fun _ => pure .nil
  | count + 1 => fun h => do
    let Δ ← buildBinders Γ binders scope count
    let b := binders[count]
    let t ← translate E table defs lps project (Γ ++ Δ) (scope count b.leanPos) b.type
    pure (Δ.snoc t)

def preCtorOf (D : Declaration nsorts) (params : Ctx ζ D.levelParams.length 0 D.sig.nparams)
    (s : Fin nsorts) (c : Fin (D.sig.nctors s)) : Option (PreCtorDecl ζ D.sig s c) := do
  let shape := (D.sorts s).shapes[c.val]'c.isLt
  let scope := fieldScope D.order shape.decl.order D.sig.nparams
  let fields ← buildBinders E table defs D.levelParams project params shape.ords
    (fun k j => scope j (D.sig.nparams + k)) shape.ords.size
  let ordinary := fun f => fields.proj f
  let Γ := params ++ fields
  let positive ← Fin.mapM fun j : Fin (D.sig.ctors s c).nposFields =>
    let b := shape.posFields[j.val]'j.isLt
    prePosField E table defs D.levelParams project Γ (scope b.leanPos _) (D.fields s c j)
  let indices ← shape.decl.indices.mapM (translate E table defs D.levelParams project Γ
    (scope shape.decl.fields.length _))
  let targetIndices ← tupleOf (D.sig.nindices s) indices
  pure { ordinary, positive, targetIndices }

def analyzeBlock (E : Env ζ) (table : Bindings) (project : Projector ζ) (I : EInductive)
    (defs : Export.Definitions := {}) :
    Option (BlockResult (PreInductive ζ)) := do
  let D ← shapeBlock table.names I defs
  let ⟨hpos⟩ ← guardProof (0 < I.types.length)
  let levels ← Fin.mapM fun s : Fin I.types.length => translateLevel D.levelParams (D.sorts s).level
  let level := levels ⟨0, hpos⟩
  if ∃ s, levels s ≠ level then none
  let Δ ← buildBinders E table defs D.levelParams project .nil D.ordinary
    (fun k j => paramScope D.order j (0 + k)) D.ordinary.size
  let params : Ctx ζ D.levelParams.length 0 D.ordinary.size := Nat.zero_add D.ordinary.size ▸ Δ
  let inputs ← Fin.mapM fun i : Fin D.inputs.size =>
    buildFrom E table defs D.levelParams project params (paramScope D.order D.inputs[i].leanPos _)
      D.inputs[i].bindersRev
  let inputLevels ← Fin.mapM fun i : Fin D.inputs.size =>
    translateLevel D.levelParams D.inputs[i].level
  let indices ← Fin.mapM fun s : Fin I.types.length =>
    buildFrom E table defs D.levelParams project params (paramScope D.order D.params.length _)
      (D.sorts s).indicesRev
  let ctors ← Fin.mapM fun s : Fin I.types.length =>
    Fin.mapM fun c : Fin (D.sig.nctors s) => preCtorOf E table defs project D params s c
  pure {
    ι := D.sig
    pre := { params, inputs, inputLevels, indices, level, ctors }
    bindings := ← blockBindings table.names defs E.size D.block I.recs }

def checkBlockTypes [Shared.TermChecker E] (hE : E ⊢ ok) (previous : Table)
    (I : EInductive) : Option Unit := do
  let first ← I.types.head?
  let lps := first.levelParams
  let check (names : Table) (b : Binding) (raw : EExpr) : Option Unit := do
    let src := { table with names }
    let t ← (translateSpine E src defs lps project (Thunk.pure .nil) (Thunk.pure Subst.id)
      Scope.empty [] raw).run' { preserveApps := true }
    let .isTrue u ht := Shared.TermChecker.checkIsType hE .nil t | none
    let f ← translateBinding E src defs lps project (lps.map .param) [] b
    let .isTrue _ := Shared.TermChecker.checkAgainst hE .nil f t ⟨u, ht⟩ | none
  let mut sorts := previous
  for ty in I.types do
    guard (ty.levelParams == lps && ty.numParams == first.numParams)
    let b ← table.names.find? ty.name
    check previous b ty.type
    sorts := sorts.insert ty.name b
  for c in I.ctors do
    check sorts (← table.names.find? c.name) c.type

end Metalean.Checker.Frontend.Intrinsic
