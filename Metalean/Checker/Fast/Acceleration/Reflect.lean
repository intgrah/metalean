/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.PreDefinition.Main
public import Metalean.Checker.Fast.Acceleration.Base
public import Metalean.Frontend.Table

public meta section

namespace Metalean.Checker.Fast.Reflection

open Lean Meta Elab Term Command

def keyIdent (n : Name) : Ident := mkIdent (.mkSimple (n.toString (escape := false)))

partial def level : Lean.Level → TermElabM Term
  | .zero => `(FLevel.zero)
  | .succ u => do `(FLevel.succ $(← level u))
  | .max u v => do `(FLevel.max $(← level u) $(← level v))
  | .imax u v => do `(FLevel.imax $(← level u) $(← level v))
  | u => throwError "expected a closed universe: {u}"

def constant (c : Term) (n : Name) (ls : List Lean.Level) (args : Array Term) :
    TermElabM Term := do
  let us ← ls.toArray.mapM level
  let info ← getConstInfo n
  let key := if let .ctorInfo v := info then v.induct else n
  let p ← `(($c).$(keyIdent key):ident)
  match info with
  | .inductInfo v =>
    unless v.numParams + v.numIndices == args.size && v.all.length == 1 do
      throwError "expected a fully applied single inductive: {n}"
    let ps := args.take v.numParams
    let is := args.extract v.numParams args.size
    `(FExpr.ind $p 0 #[$us,*] #[$ps,*] #[] #[$is,*])
  | .ctorInfo v =>
    unless v.numParams + v.numFields == args.size do throwError "partial constructor: {n}"
    let info ← getConstInfoInduct v.induct
    unless info.all.length == 1 && (!info.isRec || v.numFields == 0) do
      throwError "unsupported recursive constructor: {n}"
    let ps := args.take v.numParams
    let fs := args.extract v.numParams args.size
    `(FExpr.ctor $p 0 $(quote v.cidx) #[$us,*] #[$ps,*] #[] #[$fs,*] #[])
  | .recInfo _ => throwError "unsupported recursor: {n}"
  | .quotInfo _ => throwError "unsupported quotient: {n}"
  | _ => `(FExpr.appList (.const $p #[$us,*]) [$args,*])

structure Encoding where
  table : Term
  vars : Array (Lean.Expr × Term) := #[]
  overrides : NameMap Term := {}

partial def encode (ctx : Encoding) (e : Lean.Expr) : TermElabM Term := do
  let go := encode ctx
  let c := ctx.table
  if let some (_, t) := ctx.vars.find? (·.1 == e) then return t
  if let some i := e.nat? then return ← `(FExpr.natLit ($c).Nat $(quote i))
  match e with
  | .bvar i => `(FExpr.bvar $(quote i))
  | .sort u => `(FExpr.sort $(← level u))
  | .lam _ t b _ => `(FExpr.lam $(← go t) $(← go b))
  | .forallE _ t b _ => `(FExpr.forallE $(← go t) $(← go b))
  | .letE _ t v b _ => `(FExpr.letE $(← go t) $(← go v) $(← go b))
  | .mdata _ v => go v
  | .app .. | .const .. =>
    let args := e.getAppArgs
    let .const n us := e.getAppFn | do
      let f ← go e.getAppFn
      let xs ← args.mapM go
      return ← `(FExpr.appList $f [$xs,*])
    if let some f := ctx.overrides.find? n then
      let xs ← args.mapM go
      return ← `($f $xs*)
    match (n, args) with
    | (``PSigma, #[α, β]) => do
      let ls ← us.toArray.mapM level
      let b ← go (β.liftLooseBVars 0 1)
      `(FExpr.ind ($c).PSigma 0 #[$ls,*] #[$(← go α)] #[(1, .app $b (.bvar 0))] #[])
    | (``PSigma.mk, #[α, β, a, b]) => do
      let ls ← us.toArray.mapM level
      let f ← go (β.liftLooseBVars 0 1)
      `(FExpr.ctor ($c).PSigma 0 0 #[$ls,*] #[$(← go α)] #[(1, .app $f (.bvar 0))]
        #[$(← go a)] #[$(← go b)])
    | (``Not, #[p]) => `(FExpr.forallE $(← go p) $(← go (mkConst ``False)))
    | (``Nat.succ, #[a]) => `(FExpr.succ ($c).Nat $(← go a))
    | (``Nat.zero, #[]) => `(FExpr.zero ($c).Nat)
    | (``LE.le, #[_, _, a, b]) => constant c ``Nat.le [] #[← go a, ← go b]
    | (``LT.lt, #[_, _, a, b]) | (``Nat.lt, #[a, b]) | (``Nat.decLt, #[a, b]) =>
      let x ← if a.nat? == some 0 then `(FExpr.natLit ($c).Nat 1)
        else `(FExpr.succ ($c).Nat $(← go a))
      constant c (if n == ``Nat.decLt then ``Nat.decLe else ``Nat.le) [] #[x, ← go b]
    | (``HSub.hSub, #[_, _, _, _, a, b]) => constant c ``Nat.sub [] #[← go a, ← go b]
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      if b.nat? == some 1 then `(FExpr.succ ($c).Nat $(← go a))
      else constant c ``Nat.add [] #[← go a, ← go b]
    | (``Bool.true, #[]) => `(FExpr.boolLit ($c).Bool true)
    | (``Bool.false, #[]) => `(FExpr.boolLit ($c).Bool false)
    | _ => constant c n us (← args.mapM go)
  | _ => throwError "unsupported acceleration expression: {e}"

def Encoding.bind (ctx : Encoding) (xs : Array Lean.Expr) :
    TermElabM (Encoding × Array Term) := do
  let mut env := ctx
  let mut ts := #[]
  for x in xs do
    ts := ts.push (← encode env (← inferType x))
    let i := env.vars.size
    env := {env with vars := env.vars.push (x, ← `(FExpr.fvar $(quote i)))}
  return (env, ts)

def mkRule (ctx : Encoding) (ts : Array Term) (lhs rhs ty : Lean.Expr) : TermElabM Term := do
  `(Schema.mk #[$ts,*] $(← encode ctx ty) $(← encode ctx lhs) $(← encode ctx rhs))

def native (t : Term) : TermElabM Lean.Expr := do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

elab "accel_rule% " c:ident ppSpace t:term:max : term => do
  let rule ← lambdaTelescope (← native t) fun xs e => do
    let (ctx, ts) ← Encoding.bind {table := c} xs
    mkRule ctx ts e e (← inferType e)
  elabTerm rule (some (mkConst ``Schema))

elab "accel_eq% " c:ident ppSpace t:term:max : term => do
  let rule ← lambdaTelescope (← native t) fun xs e => do
    let (ctx, ts) ← Encoding.bind {table := c} xs
    let some (ty, l, r) := e.eq? | throwError "expected an equation: {e}"
    mkRule ctx ts l r ty
  elabTerm rule (some (mkConst ``Schema))

elab "accel_expr% " c:ident ppSpace t:term:max : term => do
  let v ← encode {table := c} (← native t)
  elabTerm v (some (mkConst ``FExpr))

elab "fuel_rules " c:ident r:ident eqn:ident name:ident yes:ident no:ident : command => do
  let rules ← liftTermElabM do
    let fn ← resolveGlobalConstNoOverload eqn
    let some #[eq] ← getEqnsFor? fn | throwError "expected one equation for {fn}"
    let info ← getConstInfo eq
    forallTelescope info.type fun xs e => do
      let some (ty, l, rhs) := e.eq? | throwError "expected a fuel equation: {e}"
      let #[_, _, _, t, f] := rhs.getAppArgs | throwError "expected a conditional: {rhs}"
      let step := l.isAppOf ``Nat.modCore.go
      let overrides := (({} : NameMap Term).insert ``Nat.modCore (← `(($r).entry))).insert
        ``Nat.modCore.go (← `(($r).go))
      let binders ← if step then do
          let #[y, hy, x, k, h] := xs | throwError "expected a fuel step: {e}"
          pure #[y, hy, k, x, h]
        else pure xs
      let (ctx, ts) ← Encoding.bind { table := c, overrides } binders
      let mut env := ctx
      let mut rules := #[]
      for (id, b) in [(yes, t), (no, f)] do
        let (localCtx, ds) ← if step && id == no then
            Encoding.bind { table := c, overrides } #[xs[0]!, xs[2]!]
          else pure (ctx, ts)
        let wrap (v : Term) : TermElabM Term :=
          if id == no then `(($r).base $v) else if step then `(($r).step $v) else pure v
        let branch (enc : Encoding) : TermElabM Term := do
          `(FExpr.lam $(← encode enc b.bindingDomain!) $(← wrap (← encode enc b.bindingBody!)))
        env := { env with vars := env.vars.push (b, ← branch ctx) }
        let lam ← branch localCtx
        let fnTy ← encode localCtx (← inferType b)
        let d ← encode localCtx b.bindingDomain!
        let i := quote ds.size
        let vars := localCtx.vars.push (mkBVar 0, ← `(FExpr.fvar $i))
        let v ← wrap (← encode { localCtx with vars } b.bindingBody!)
        let rt ← encode localCtx ty
        rules := rules.push (mkIdent (id.getId.appendAfter "Type"),
          ← `(Schema.mk #[$ds,*] $fnTy $lam $lam))
        rules := rules.push (mkIdent (id.getId.appendAfter "Beta"),
          ← `(Schema.mk #[$ds,*, $d] $rt (.app $lam (.fvar $i)) $v))
      return rules.push (name, ← mkRule env ts l rhs ty)
  for (id, rule) in rules do
    elabCommand (← `(def $id:ident : Schema := $rule:term))

elab "recursion_rules " c:ident ppSpace t:term:max : command => do
  let rules ← liftTermElabM do
    lambdaTelescope (← native t) fun xs eq => do
      let some (ty, l, r) := eq.eq? | throwError "expected a recursion equation: {eq}"
      let recArg := r.appArg!
      let (ctx, ts) ← Encoding.bind { table := c } xs
      let step ← mkRule ctx ts l r ty
      let recTy ← mkRule ctx ts recArg recArg (← inferType recArg)
      lambdaTelescope recArg fun ys call => do
        let (env, ds) ← ctx.bind ys
        let beta ← mkRule env (ts ++ ds) (mkAppN recArg ys) call ty
        let proof := call.appArg!
        let (env, ds) ← Encoding.bind { table := c } (xs.extract 1 xs.size ++ ys)
        let decreasing ← mkRule env ds proof proof (← inferType proof)
        return #[(`goStep, step), (`recursionType, recTy), (`recursionBeta, beta),
          (`recProofType, decreasing)]
  for (id, rule) in rules do
    elabCommand (← `(def $(mkIdent id) : Schema := $rule))

end Metalean.Checker.Fast.Reflection
