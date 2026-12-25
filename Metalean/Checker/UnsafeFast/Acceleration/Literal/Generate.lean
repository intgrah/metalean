/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Meta.Tactic.FunInd
public import Metalean.Checker.UnsafeFast.Acceleration.Literal.Simulate

public meta section

namespace Metalean.Checker.UnsafeFast.Simulation

open Lean Elab Term

set_option hygiene false

abbrev Checks := Array (Lean.Name × Term)

def checked (checks : Checks) (result : Term) : TermElabM Term := do
  checks.foldrM (init := result) fun (name, value) body => do
    let s := mkIdent (name.appendAfter "Schema")
    let h := mkIdent name
    if let `(Schema.mk $_ $_ $_ $_) := value then
      `(do
        let $s : Schema := $value
        let ⟨$h⟩ ← Schema.check F hints $s
        ($body))
    else
      `(do
        let ⟨$h⟩ ← Schema.check F hints $value
        ($body))

def rule (ctx : Array Term) (ty lhs : Term) (rhs : Option Term := none) : TermElabM Term :=
  `(Schema.mk #[$ctx,*] $ty $lhs $(rhs.getD lhs))

def free (i : Nat) : TermElabM Term := `(FExpr.fvar $(quote i))

def equations (fn : Lean.Name) : TermElabM (Array Lean.Name) := do
  let some eqns ← Meta.getEqnsFor? fn | throwError "missing equations for {fn}"
  return eqns

def literalNode (fn : Lean.Name) (p : Term) (vars : Array Term) (pattern : Bool)
    (visit : Lean.Expr → TermElabM Term) (e : Lean.Expr) : TermElabM Term := do
  if let .bvar i := e then
    let some x := vars.reverse[i]? | throwError "unexpected variable {i}"
    return x
  if e.isConstOf ``Nat.zero || (pattern && e.nat? == some 0) then return ← `(FExpr.zero $p)
  if let some i := e.nat? then return ← `(FExpr.natLit $p $(quote i))
  let e ← project e
  let some op := e.getAppFn.constName? | throwError "unsupported literal expression: {e}"
  let args ← e.getAppArgs.mapM visit
  if let .ctorInfo info ← getConstInfo op then
    return ← `(FExpr.ctor $p 0 $(quote info.cidx) #[] #[] #[] #[] #[$args,*])
  let pos ← if op == fn then `(pos) else `(($(mkIdent (.mkSimple op.getString!))).pos)
  `(FExpr.appList (.const $pos #[]) [$args,*])

partial def literal (fn : Lean.Name) (p : Term) (vars : Array Term) (pattern : Bool)
    (e : Lean.Expr) : TermElabM Term :=
  literalNode fn p vars pattern (literal fn p vars pattern) e

structure Shape where
  inputs : Array Lean.Name
  result : Lean.Name

def shape (fn : Lean.Name) : TermElabM Shape := do
  let mut t := (← getConstInfo fn).type
  let mut inputs := #[]
  while t.isForall do
    let some n := t.bindingDomain!.consumeMData.constName? |
      throwError "expected a literal input in {t}"
    inputs := inputs.push n
    t := t.bindingBody!
  let some result := t.constName? | throwError "expected a literal result in {t}"
  return ⟨inputs, result⟩

def localId (key : String) (n : Lean.Name) : Ident :=
  mkIdent (.mkSimple (key ++ n.toString))

def codec := localId "codec"

def litType (n : Lean.Name) : TermElabM Term :=
  `(Literal.type (α := $(mkIdent n)) $(codec n).pos)

def Shape.layout (s : Shape) : TermElabM Term := do
  s.inputs.foldrM (init := ← `($(codec s.result).pos)) fun n ps => `(($(codec n).pos, $ps))

def Shape.valid (s : Shape) : TermElabM Term := do
  s.inputs.foldrM (init := ← `(.result $(codec s.result).sig)) fun n h => `(.arg $(codec n).sig $h)

structure Program where
  types : Array Lean.Name := #[]
  deps : Array Lean.Name := #[]
  checks : Checks := #[]
  code : Code := #[]
  ihs : Array Ident := #[]

abbrev Compile := StateT Program TermElabM

def checkRule (id : Ident) (ctx : Array Lean.Name) (ty : Lean.Name) (lhs : Term)
    (rhs : Option Term := none) : Compile Unit := do
  if (← get).checks.any (·.1 == id.getId) then return
  let r ← rule (← ctx.mapM fun n => liftM (litType n)) (← litType ty) lhs rhs
  modify fun g => { g with checks := g.checks.push (id.getId, r) }

def instantiate (field : Ident) (args : Array Term) : Compile Term := do
  let h := mkIdent (.mkSimple s!"proof{(← get).code.size}")
  let t ← `(tactic| apply_schema $h := $field using $args,*)
  modify fun g => { g with code := g.code.push t }
  return h

structure Node extends Value where
  raw : Term

def variableNode (n : Lean.Name) (x : Term) (i : Nat) : TermElabM Node := do
  return { val := x, proof := ← `($(codec n).typed hF hE $x), raw := ← free i }

partial def visit (fn : Lean.Name) (vars : Array Node) (ty : Lean.Name) (expr : Lean.Expr)
    (lhs : Bool := false) : Compile Node := do
  let expr := expr.consumeMData
  if let .letE _ _ v b _ := expr then return ← visit fn vars ty (b.instantiate1 v) lhs
  if let .bvar i := expr then
    let some v := vars.reverse[i]? | throwError "unexpected variable {i}"
    return v
  let c := codec ty
  if let some i := expr.nat? then
    let x ← `(($(Syntax.mkNumLit (toString i)) : $(mkIdent ty)))
    return { val := x, proof := ← `(($c).typed hF hE $x), raw := ← `(Literal.encode ($c).pos $x) }
  unless expr.getAppFn.isConst do throwError "expected a literal application: {expr}"
  let e ← project expr
  let some op := e.getAppFn.constName? | throwError "expected a literal operation: {e}"
  let s ← shape op
  unless s.result == ty && s.inputs.size == e.getAppNumArgs do
    throwError "unexpected literal signature for {e}"
  modify fun g => { g with types := g.types ++ s.inputs }
  let args ← (s.inputs.zip e.getAppArgs).mapM fun (n, a) => visit fn vars n a
  let xs := args.map (·.val)
  let val ← `($(mkIdent op) $xs*)
  let dep := localId "dep" op
  let spec := localId "spec" op
  let build (as : Array Term) : Compile Term := do
    if let .ctorInfo info ← getConstInfo op then
      let fields := (s.inputs.zip as).filterMap fun (n, a) => if n == ty then none else some a
      let posFields := (s.inputs.zip as).filterMap fun (n, a) => if n == ty then some a else none
      return ← `(FExpr.ctor ($c).pos 0 $(quote info.cidx) #[] #[] #[] #[$fields,*] #[$posFields,*])
    let p ← if op == fn then `(pos) else `(($dep).pos)
    `(FExpr.appList (.const $p #[]) [$as,*])
  let raw ← build (args.map (·.raw))
  let congrArgProof : Compile Term := do
    let h := localId "congr" op
    let as ← (Array.range args.size).mapM fun i => liftM (free i)
    checkRule h s.inputs ty (← build as)
    instantiate h (args.map (·.proof))
  if lhs then return { val, raw, proof := ← congrArgProof }
  let mut proof ← if let .ctorInfo _ ← getConstInfo op then do
      let law := `Metalean.Checker.UnsafeFast.LiteralRec ++ op ++ `literalEq
      if (← getEnv).contains law then `($(mkIdent law) hF $c $xs*)
      else `(($c).typed hF hE $val)
    else if op == fn then do
      let ih := mkIdent (.mkSimple s!"ih{(← get).ihs.size}")
      modify fun g => { g with ihs := g.ihs.push ih }
      pure (ih : Term)
    else do
      modify fun g => { g with deps := g.deps.push op }
      `(($spec).eq hF hE $xs*)
  if e.getAppArgs.any (fun a => !a.isBVar && a.nat?.isNone) then
    proof ← `(FEq.trans $(← congrArgProof) $proof)
  return { val, raw, proof }

partial def patternVars (e : Lean.Expr) : Array Nat :=
  if let .bvar i := e then #[i] else e.getAppArgs.flatMap patternVars

def stuckParam? (fn eqn : Lean.Name) : MetaM (Option Nat) := do
  let t := (← getConstInfo eqn).type
  let defeq ← Meta.forallTelescope t fun _ target => do
    let some (_, l, r) := target.eq? | throwError "expected an equation for {fn}"
    Meta.isDefEq l r
  if defeq then return none
  let some v := (← getConstInfo fn).value? | return none
  let (xs, _, target) ← Meta.forallMetaTelescope t (kind := .syntheticOpaque)
  let some (_, l, _) := target.eq? | throwError "expected an equation for {fn}"
  let lhs := (mkAppN v l.getAppArgs).headBeta
  let some m ← Meta.getStuckMVar? (← Meta.whnf lhs) | return none
  return xs.findIdx? (· == mkMVar m)

def derive (fn eqn ty : Lean.Name) (ctx : Array (Lean.Name × Ident)) (l r : Lean.Expr) :
    Compile (TSyntax `tactic) := do
  modify fun g => { g with code := #[], ihs := #[] }
  let vars ← ctx.zipIdx.mapM fun ((n, x), i) => liftM (variableNode n x i)
  let left ← visit fn vars ty l true
  let right ← visit fn vars ty r
  let h := localId "equation" eqn
  checkRule h (ctx.map (·.1)) ty left.raw right.raw
  let step ← instantiate h (vars.map (·.proof))
  let last ← `(tactic| exact FEq.trans (FEq.symm $(left.proof)) (FEq.trans $step $(right.proof)))
  (← get).code.foldrM (fun t r => `(tactic| ($t:tactic; $r:tactic))) last

def branch (fn eqn : Lean.Name) (ty : Lean.Name) (fixed : Array (Nat × Ident))
    (caseTy : Option Lean.Expr := none) : Compile Term := do
  let (l, r) ← equation eqn
  let mut t := (← getConstInfo eqn).type
  let mut ctx := #[]
  let mut bindings := #[]
  for (j, x) in fixed do
    let some (.bvar i) := l.getAppArgs[j]? | throwError "expected a fixed parameter in {l}"
    bindings := bindings.push (i, x)
  let mut binders := #[]
  if let some target := caseTy then
    let patterns := l.getAppArgs.zipIdx.filterMap fun (a, i) =>
      if fixed.any (·.1 == i) then none else some a
    let is := patterns.flatMap patternVars
    let js := target.getForallBody.getAppArgs.flatMap patternVars
    unless is.size == js.size do throwError "incompatible patterns for {eqn} and {target}"
    for (i, j) in (is.zip js).qsort (·.2 > ·.2) do
      let x := mkIdent (.mkSimple s!"v{j}")
      binders := binders.push x
      bindings := bindings.push (i, x)
  while t.isForall do
    let some n := t.bindingDomain!.consumeMData.constName? |
      throwError "expected a literal binder in {t}"
    let some (_, x) := bindings.find? (·.1 == t.getForallArity - 1)
      | throwError "unbound pattern variable in {eqn}"
    ctx := ctx.push (n, x)
    t := t.bindingBody!
  let steps ← if let some i ← stuckParam? fn eqn then do
      let (n, x) := ctx[i]!
      let info ← getConstInfoInduct n
      let mut split ← `(tactic| cases $x:ident)
      for ctor in info.ctors do
        let fields := (← shape ctor).inputs
        let ys := fields.zipIdx.map fun (_, j) => mkIdent (.mkSimple s!"field{j}")
        let pat := mkAppN (mkConst ctor) ((Array.range ys.size).reverse.map mkBVar)
        let subst := (Array.range ctx.size).map fun j =>
          if j == i then pat else mkBVar (ctx.size - 1 - j + ys.size - (if j < i then 1 else 0))
        let branchCtx := ctx.eraseIdx! i ++ fields.zip ys
        let step ← derive fn (eqn ++ ctor) ty branchCtx (l.instantiateRev subst)
          (r.instantiateRev subst)
        let names ← ys.mapM fun y => `(binderIdent| $y:ident)
        split ← `(tactic| ($split:tactic; next $names* => $step:tactic))
      pure split
    else derive fn eqn ty ctx l r
  let body ← if caseTy.isSome then `(tactic| (rw [($(mkIdent eqn))]; $steps:tactic))
    else pure steps
  let args := binders ++ (← get).ihs
  if args.isEmpty then `(by $body:tactic) else `(fun $args:ident* => by $body:tactic)

def simulation (fn : Lean.Name) (s : Shape) : Compile Term := do
  let eqns ← equations fn
  let xs := (Array.range s.inputs.size).map fun i => mkIdent (.mkSimple s!"x{i}")
  let body ← if let #[eqn] := eqns then branch fn eqn s.result ((Array.range xs.size).zip xs)
    else do
      let info ← Meta.getFunIndInfo? false false fn
      let some info ← if info.isSome then pure info else Meta.getFunIndInfo? true false fn
        | throwError "missing induction principle for {fn}"
      let mut targets := #[]
      let mut params := #[]
      let mut fixed := #[]
      let mut args := #[]
      for x in xs, n in s.inputs, k in info.params, i in [:xs.size] do
        if let .target := k then targets := targets.push x
        else fixed := fixed.push (i, x)
        if let .param := k then params := params.push x
        args := args.push (← `(Literal.encode $(codec n).pos $x))
      let mut t := (← getConstInfo info.funIndName).type
      for _ in [:params.size + 1] do t := t.bindingBody!
      let mut cases := #[]
      for eqn in eqns do
        cases := cases.push (← branch fn eqn s.result fixed t.bindingDomain!)
        t := t.bindingBody!
      let result := codec s.result
      let motive ← `(fun $targets:ident* => FEq E (FExpr.appList (.const pos #[]) [$args,*])
        (Literal.encode ($result).pos ($(mkIdent fn) $xs*)) $(← litType s.result))
      `($(mkIdent info.funIndName) $params* $motive $cases* $targets*)
  `(fun _ E hF hE $xs:ident* => $body)

elab "literal_verifiers " ids:ident,* : command => do
  for id in ids.getElems do
    let cmd ← Command.liftTermElabM do
      let fn ← resolveGlobalConstNoOverload id
      let name := mkIdent (.mkSimple ("verify" ++ fn.getString!.capitalize))
      let s ← shape fn
      let (proof, g) ← (simulation fn s).run { types := s.inputs.push s.result }
      let mut body ← checked g.checks (← `(pure ⟨$(← s.layout), pos, $(← s.valid), hop, $proof⟩))
      let deps := g.deps.toList.eraseDups.toArray
      for op in deps.reverse do
        let spec := localId "spec" op
        let dep := localId "dep" op
        let layout ← (← shape op).layout
        body ← `(do
          let ⟨$spec⟩ ← ($dep).at F $layout
          ($body))
      for ty in g.types.toList.eraseDups.reverse do
        let c := codec ty
        body ← `(do
          let $c ← ResolveLiteral.resolve (α := $(mkIdent ty)) F hints t
          ($body))
      let ds := deps.map (localId "dep")
      let ops := deps.map mkIdent
      `(def $name:ident (F : FEnv) (hints : PArray Export.Hints) (t : Table) (pos :
        Nat)$[ ($ds : Op F $ops)]* :
          OptionT BaseIO (Op F $id) := do
        let ⟨hop⟩ ← constDef F pos
        ($body))
    Command.elabCommand cmd

elab "bitwise_verifier " id:ident c:ident op:ident : command => do
  let cmd ← Command.liftTermElabM do
    let n ← resolveGlobalConstNoOverload op
    let some e := (← getConstInfo n).value? | throwError "missing definition of {n}"
    unless e.isAppOfArity ``Nat.bitwise 1 do throwError "expected Nat.bitwise in {n}"
    let f ← Reflection.encode { table := ← `(C) } e.appArg!
    let fl ← PrettyPrinter.delab e.appArg!
    `(@[no_expose] def $id:ident (F : FEnv) (C : $c) (hints : PArray Export.Hints)
        (hd : Decide.DecEqNat F C)
        (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
        (beq : Op F Nat.beq) (mod : Op F Nat.mod) (div : Op F Nat.div)
        (add : Op F Nat.add) :
        OptionT BaseIO (Op F $op) :=
      verify F C hints $f $fl hd hdb hde pos beq mod div add)
  Command.elabCommand cmd

def branchChecks (side : String) (ctx : Array Term) (ty prop value : Term) :
    TermElabM Checks := do
  let lam ← `(FExpr.lam $prop $value)
  let app ← `(FExpr.app $lam $(← free ctx.size))
  return #[
    (.mkSimple (side ++ "Type"), ← rule ctx (← `(FExpr.forallE $prop $ty)) lam),
    (.mkSimple (side ++ "Beta"), ← rule (ctx.push prop) ty app value)]

elab "verify_guard% " id:ident recursor:ident : term <= expected => do
  let fn ← resolveGlobalConstNoOverload id
  let #[base, step] ← equations fn | throwError "expected two equations for {fn}"
  let (l, r) ← equation base
  let (lhs, rhs) ← equation step
  let #[pat, arg] := lhs.getAppArgs | throwError "expected a binary operation"
  let #[_, cond, _, yes, no] := rhs.getAppArgs | throwError "expected a conditional"
  unless rhs.isAppOf ``ite && cond.isAppOf ``LE.le && cond.appArg! == pat &&
      cond.appFn!.appArg! == arg do throwError "expected a comparison against the successor"
  let p ← `(C.Nat)
  let ty ← `(FExpr.nat $p)
  let x ← free 0
  let y ← free 1
  let branch (v : Term) (e : Lean.Expr) : TermElabM Term := do
    if e == pat then return v
    if e.isAppOf (fn.appendAfter "Core") && e.getAppArgs == #[pat, arg] then
      return ← Reflection.constant (← `(C)) (fn.appendAfter "Core") [] #[v, y]
    throwError "unsupported branch: {e}"
  let guardTerm (v : Term) : TermElabM Term := do
    let prop ← `(FExpr.Nat.le C $y $v)
    `(FExpr.dite C $ty $prop (FExpr.Nat.decLe C $y $v)
      (.lam $prop $(← branch v yes)) (.lam (FExpr.Not C $prop) $(← branch v no)))
  let prop ← `(FExpr.Nat.le C $y $x)
  let ctx := #[ty, ty]
  let checks := #[
    (.mkSimple ("h" ++ fn.getString! ++ "Congr"), ← rule ctx ty (← `(FExpr.op₂ pos $x $y))),
    (`hzeroUnfold, ← rule #[ty] ty (← literal fn p #[x] true l) (← literal fn p #[x] true r)),
    (`hsuccUnfold, ← rule ctx ty (← literal fn p #[y, x] true lhs)
      (← guardTerm (← `(FExpr.succ $p $x)))),
    (`hditeCongr, ← rule ctx ty (← guardTerm x))]
  let branches ← #[("honTrue", prop, yes), ("honFalse", ← `(FExpr.Not C $prop), no)].mapM
    fun (side, t, e) => do branchChecks side ctx ty t (← branch x e)
  let checks := checks ++ (branches.map (·[0]!)) ++ (branches.map (·[1]!))
  let proof ← guardProof fn r yes no
  let body ← checked checks (← `(pure ⟨(C.Nat, C.Nat, C.Nat), pos,
    .arg hr.natSpec.sig (.arg hr.natSpec.sig (.result hr.natSpec.sig)), hop, $proof⟩))
  let fuel ← fuelProof fn
  elabTerm (← `(fun F C hints hd pos sub => do
    let ⟨hop⟩ ← constDef F pos
    let ⟨hr⟩ ← Fuel.verify F C hints hd ($recursor C) sub (f := HMod.hMod) $fuel
    ($body))) expected

abbrev Ref := Nat → TermElabM Term

def bound (i : Nat) : Ref := fun d => `(FExpr.bvar $(quote (i + d)))

def decideEq (x y : Term) : TermElabM Term :=
  `(FExpr.Decidable.decide C (FExpr.Eq C (FExpr.nat C.Nat) $x $y)
    (FExpr.instDecidableEqNat C $x $y))

structure FixBody where
  fn : Lean.Name
  rhs : Lean.Expr
  call : Lean.Expr
  param : Bool

partial def recursiveCall (fn : Lean.Name) (e : Lean.Expr) : TermElabM Lean.Expr := do
  if let .letE _ _ v b _ := e then return ← recursiveCall fn (b.instantiate1 v)
  if e.isAppOf fn then return e
  if e.isAppOf ``ite then return ← recursiveCall fn e.appArg!
  let some call := e.find? (·.isAppOf fn) | throwError "missing recursive call: {e}"
  return call

def FixBody.decrease (b : FixBody) (x y h : Term) : TermElabM Term := do
  let call := fun name args => do Reflection.constant (← `(C)) name [] args
  match (← project b.call.appFn!.appArg!).getAppFn.constName? with
  | some ``Nat.mod => call ``Nat.mod_lt #[y, x, ← call ``Nat.zero_lt_of_ne_zero #[x, h]]
  | some ``Nat.div => call ``Nat.bitwise_rec_lemma #[x, h]
  | _ => throwError "unsupported recursive argument: {b.call}"

def FixBody.next (b : FixBody) (x y : Term) : TermElabM Term := do
  let arg := literal b.fn (← `(C.Nat)) #[x, y] false
  `(NatFix.pair C $(← arg b.call.appFn!.appArg!) $(← arg b.call.appArg!))

structure Scope where
  x : Ref
  y : Ref
  recFn : Ref
  proof : Ref
  param : Option Term

partial def FixBody.encode (b : FixBody) (s : Scope) (d : Nat) (e : Lean.Expr) :
    TermElabM Term := do
  if let .letE _ _ v body _ := e then return ← b.encode s d (body.instantiate1 v)
  let x ← s.x d
  let y ← s.y d
  let visit := b.encode s d
  if e.isAppOf b.fn then
    unless e == b.call do throwError "inconsistent recursive arguments: {e}"
    let h ← b.decrease x y (← s.proof d)
    return ← `(FExpr.appList $(← s.recFn d) [$(← b.next x y), $h])
  if e.isAppOf ``ite then
    let #[_, p, _, t, f] := e.getAppArgs | throwError "expected a conditional"
    let some (ty, a, c) := p.eq? | throwError "expected equality: {p}"
    let u ← b.encode s (d + 1) t
    let v ← b.encode s (d + 1) f
    if ty.isConstOf ``Bool then return ← `(NatFix.ifTrue C $(← visit a) $u $v)
    let m ← visit a
    let n ← visit c
    return ← `(NatFix.cdite C (FExpr.Eq C (FExpr.nat C.Nat) $m $n)
      (FExpr.instDecidableEqNat C $m $n) $u $v)
  if e.getAppFn.isBVar && e.isApp then
    let some f := s.param | throwError "missing function parameter"
    return ← `(FExpr.appList $f [$(← e.getAppArgs.mapM visit),*])
  if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then
    return ← `(FExpr.boolLit C.Bool $(mkIdent e.constName!))
  if e.isAppOf ``Decidable.decide then
    let some (_, a, c) := e.appFn!.appArg!.eq? | throwError "expected decidable equality"
    return ← decideEq (← visit a) (← visit c)
  literalNode b.fn (← `(C.Nat)) #[x, y] false visit e

def FixBody.checks (b : FixBody) (ctx : Array Term) (param : Option Term) :
    TermElabM Checks := do
  let ty ← `(FExpr.nat C.Nat)
  let x ← free ctx.size
  let y ← free (ctx.size + 1)
  let r ← free (ctx.size + 2)
  let s : Scope := ⟨fun _ => pure x, fun _ => pure y, fun _ => pure r,
    fun d => bound 0 (d - 1), param⟩
  let ctx := ctx ++ #[ty, ty, ← `(NatFix.recTy C (NatFix.pair C $x $y))]
  let app ← `(FExpr.appList stepFn [NatFix.pair C $x $y, $r])
  let actual ← if b.param then some <$> `(f) else pure none
  let body ← b.encode {s with param := actual} 0 b.rhs
  let neg (v : Term) := `(FExpr.Not C (FExpr.Eq C $ty $v (.natLit C.Nat 0)))
  let prop ← neg x
  let lam ← `(FExpr.lam $prop $(← b.encode s 1 b.rhs.appArg!))
  let h ← free ctx.size
  let value ← b.encode {s with proof := fun _ => pure h} 0 b.rhs.appArg!
  let m ← free 0
  let n ← free 1
  let lt ← `(NatFix.lt C (NatFix.μ C $(← b.next m n)) (NatFix.μ C (NatFix.pair C $m $n)))
  return #[
    (`hbodyBeta, ← rule ctx ty app body),
    (`honFalseType, ← rule ctx (← `(FExpr.forallE $prop $ty)) lam),
    (`honFalseBeta, ← rule (ctx.push prop) ty (← `(FExpr.app $lam $h)) value),
    (`hrecLemmaType, ← rule #[ty, ty, ← neg m] lt (← b.decrease m n (← free 2)))]

def boolFunction (body : Term) : TermElabM Term := do
  let ty ← `(FExpr.bool C.Bool)
  let eval (x y : Term) := do
    let lhs ← `(FExpr.appList f [.boolLit C.Bool $x, .boolLit C.Bool $y])
    rule #[] ty lhs (← `(FExpr.boolLit C.Bool (fl $x $y)))
  let mut table := #[]
  for x in #[false, true] do
    for y in #[false, true] do
      table := table.push (Lean.Name.mkSimple s!"h{x}{y}", ← eval (quote x) (quote y))
  let eqn ← eval (← `(β)) (← `(γ))
  checked table (← `(do
    have hfEval : ∀ β γ, Schema.Spec F ($eqn)
      | false, false => hfalsefalse
      | false, true => hfalsetrue
      | true, false => htruefalse
      | true, true => htruetrue
    ($body)))

elab "verify_fix% " id:ident : term <= expected => do
  let fn ← resolveGlobalConstNoOverload id
  let eqn ← withoutExporting do definingEquation fn
  let (lhs, rhs) ← withoutExporting do equation eqn
  unless rhs.isAppOf ``ite do throwError "expected a zero test: {rhs}"
  let b : FixBody := ⟨fn, rhs, ← recursiveCall fn rhs, lhs.getAppNumArgs == 3⟩
  let ty ← `(FExpr.bool C.Bool)
  let arr ← `(FExpr.forallE $ty (.forallE $ty $ty))
  let param ← if b.param then some <$> free 0 else pure none
  let mut checks ← b.checks (if b.param then #[arr] else #[]) param
  let proof ← fixProof fn eqn lhs rhs
  let mut result ← `(pure ⟨(C.Nat, C.Nat, C.Nat), pos,
    .arg hn.sig (.arg hn.sig (.result hn.sig)), hop, fun _ _ hF hE =>
    hfix.fixEval hF hE hn hf hdb hbeq fix $proof⟩)
  if b.param then
    let nat ← `(FExpr.nat C.Nat)
    let x ← free 0
    let y ← free 1
    checks := checks ++ #[
      (`hfApp, ← rule #[arr, ty, ty] ty (← `(FExpr.appList $x [$y, .fvar 2]))),
      (`hdecideCongr, ← rule #[nat, nat] ty (← decideEq x y)),
      (`haddCongr, ← rule #[nat, nat] nat (← `(FExpr.op₂ add.pos $x $y))),
      (`hfType, ← rule #[] arr (← `(f)))]
    result ← boolFunction result
  let body ← checked checks result
  let unary := Reflection.keyIdent (fn ++ `_unary)
  let pat ← `(FExpr.appList (.const _ _) [_, _, _, G])
  let pat ← if b.param then `(FExpr.lam t $pat) else pure pat
  let g ← if b.param then `(FExpr.app (.lam t G) f) else `(G)
  let mut deps := #[]
  let mut ty := expected
  while ty.isForall do
    let t := ty.bindingDomain!
    if t.isAppOf ``Op then
      let op := t.appArg!.constName!
      if op != ``Nat.beq then deps := deps.push (mkIdent (.mkSimple op.getString!))
    ty := ty.bindingBody!
  let proofs := deps.map fun d => mkIdent (d.getId.appendBefore "h")
  let params := if b.param then #[mkIdent `f, mkIdent `fl] else #[]
  let dec := if b.param then #[mkIdent `hde] else #[]
  elabTerm (← `(fun F C hints $params:ident* hd hdb $dec:ident* pos beq $deps:ident* => do
    let ⟨hn⟩ ← natAt F C.Nat
    let ⟨hbeq⟩ ← beq.at F (C.Nat, C.Nat, C.Bool)
    $[let ⟨$proofs⟩ ← ($deps).at F (C.Nat, C.Nat, C.Nat)]*
    let ⟨hop⟩ ← constDef F pos
    let ⟨hf⟩ ← Fuel.check F C hints
    let ⟨hfix⟩ ← NatFix.check F C hints beq.pos
    let some (.def 0 _ $pat) := F[C.$unary:ident]? | failure
    let stepFn := $g
    let ⟨fix⟩ ← NatFix.checkFix F C hints pos stepFn
    ($body))) expected

end Metalean.Checker.UnsafeFast.Simulation
