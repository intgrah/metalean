/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Base
public import Metalean.Frontend.Table
public meta import Lean.Elab.PreDefinition.Main

public meta section

namespace Metalean.Checker.Fast.Reflection

open Lean Meta Elab Term Command

def keyIdent (n : Name) : Ident := mkIdent (.mkSimple (n.toString (escape := false)))

def index (n : Name) : CoreM (Name × Bool) := do
  match (← getEnv).find? n with
  | some (.ctorInfo v) => return (v.induct, true)
  | some (.inductInfo _) => return (n, true)
  | some _ => return (n, false)
  | none => throwError "unknown declaration {n}"

def constants (id : Ident) (parents bases : Array Ident) (names : Array Ident)
    (inherited : Option (Array Ident)) : CommandElabM Unit := do
  let mut fields : Array Ident := #[]
  let mut values : Array Term := #[]
  for name in names do
    let (n, ind) ← liftCoreM <| index name.getId
    let f := keyIdent n
    unless fields.any (·.getId == f.getId) do
      fields := fields.push f
      values := values.push (← if ind then `((← t.ind $(quote n))) else `((← t.const $(quote n))))
  if !parents.isEmpty then
    elabCommand (← `(structure $id extends $[$parents:ident : $bases:ident],* where
      $[protected $fields:ident : ℕ]*))
  else
    elabCommand (← `(structure $id where $[protected $fields:ident : ℕ]*))
  if let some extra := inherited then
    let mut keys : Array Ident := #[]
    let mut vals : Array Term := #[]
    if !parents.isEmpty then
      let some parent := parents[0]? | throwUnsupportedSyntax
      let some base := bases[0]? | throwUnsupportedSyntax
      keys := keys.push parent
      vals := vals.push (← `((← ($(mkIdent (base.getId ++ `resolve)) t))))
    for e in extra do
      let (n, ind) ← liftCoreM <| index e.getId
      keys := keys.push (keyIdent n)
      vals := vals.push (← if ind then `((← t.ind $(quote n))) else `((← t.const $(quote n))))
    let allKeys := keys ++ fields
    let allVals := vals ++ values
    let resolve := mkIdent (id.getId ++ `resolve)
    let body ← `(do pure { $[$allKeys:ident := $allVals],* })
    elabCommand (← `(def $resolve:ident (t : Frontend.Table) : Except Frontend.Failure $id := $body))

syntax "accel_constants " ident (" extends " (ident " : " ident),+)? " [" ident,* "]"
  (" resolving " "[" ident,* "]")? : command

elab_rules : command
  | `(accel_constants $id $[extends $[$ps:ident : $bs:ident],*]? [$ns,*] $[resolving [$es,*]]?) =>
    constants id (ps.getD #[]) (bs.getD #[]) ns.getElems (es.map (·.getElems))

partial def level : Lean.Level → TermElabM Term
  | .zero => `(FLevel.zero)
  | .succ u => do `(FLevel.succ $(← level u))
  | .max u v => do `(FLevel.max $(← level u) $(← level v))
  | .imax u v => do `(FLevel.imax $(← level u) $(← level v))
  | u => throwError "expected a closed universe: {u}"

def constant (c : Term) (n : Name) (ls : List Lean.Level) (args : Array Term) :
    TermElabM Term := do
  let us ← ls.toArray.mapM level
  let (key, _) ← index n
  let p ← `(($c).$(keyIdent key):ident)
  match ← getConstInfo n with
  | .inductInfo v =>
    unless v.numParams + v.numIndices == args.size && v.all.length == 1 do
      throwError "expected a fully applied single inductive: {n}"
    let ps := args.take v.numParams
    let is := args.extract v.numParams args.size
    `(FExpr.ind $p 0 #[$us,*] #[$ps,*] #[$is,*])
  | .ctorInfo v =>
    unless v.numParams + v.numFields == args.size do throwError "partial constructor: {n}"
    let info ← getConstInfoInduct v.induct
    unless info.all.length == 1 && (!info.isRec || v.numFields == 0) do
      throwError "unsupported recursive constructor: {n}"
    let ps := args.take v.numParams
    let fs := args.extract v.numParams args.size
    `(FExpr.ctor $p 0 $(quote v.cidx) #[$us,*] #[$ps,*] #[$fs,*] #[])
  | .recInfo _ => throwError "unsupported recursor: {n}"
  | .quotInfo _ => throwError "unsupported quotient: {n}"
  | _ => `(FExpr.appList (.const $p #[$us,*]) [$args,*])

elab "accel_builder " id:ident " in " c:ident " (" args:ident* ")" : command => do
  let n := id.getId
  let xs := args
  let body ← liftTermElabM do
    let info ← getConstInfo n
    constant c n (info.levelParams.map fun _ => .succ .zero) (xs.map (fun a => (a : Term)))
  if xs.isEmpty then
    elabCommand (← `(@[fexpr_unfold] protected def $id : FExpr := $body))
  else
    elabCommand (← `(@[fexpr_unfold] protected def $id ($xs:ident* : FExpr) : FExpr := $body))

syntax "schema_bundle " ident ident "[" ident,* "]" (" (" ident " : " term ")")*
  " [" term,* "]" : command

set_option hygiene false in
elab_rules : command
  | `(schema_bundle $spec:ident $check:ident [$vs,*] $[($xs:ident : $tys)]* [$rules,*]) => do
    let mut names : Array Ident := #[]
    let mut props := #[]
    let mut tests := #[]
    for t in rules.getElems do
      let mut r := t
      let mut bs := #[]
      if let `(fun $ys:ident* => $body) := t then
        bs := ys
        r := body
      let `($name:ident $_*) := r | throwErrorAt r "expected a schema application"
      names := names.push name
      let mut prop ← `(Schema.Spec F $r)
      let mut test ← `(Schema.check F hints $r)
      for b in bs.reverse do
        prop ← `(∀ $b:ident : Bool, $prop)
        test ← `(checkBools fun $b:ident => $test)
      props := props.push prop
      tests := tests.push test
    elabCommand (← `(structure $spec $[($xs:ident : $tys)]* : Prop where
      $[$names:ident : $props]*))
    let params := vs.getElems ++ xs
    let result ← `(do
      $[let ⟨$names:ident⟩ ← ($tests:term)]*
      pure ⟨⟨$names,*⟩⟩)
    elabCommand (← `(def $check:ident $[($xs:ident : $tys)]* :
        EIO Frontend.Failure (PLift ($spec F $params*)) := $result))

syntax "register_verifiers " (ident (" checking " term:max)?),+ : command

set_option hygiene false in
elab_rules : command
  | `(register_verifiers $[$ids:ident $[checking $guards]?],*) => do
    let mut dependencies : Array Name := #[]
    let mut branches := #[]
    for id in ids, bound in guards do
      let info ← getConstInfo (← resolveGlobalConstNoOverload id)
      let op := info.type.getForallBody.appArg!.appArg!.constName!
      let mut args := #[]
      let mut resolver := none
      let mut ty := info.type
      while ty.isForall do
        let t := ty.bindingDomain!
        let key := ty.bindingName!
        let arg ← match key with
          | `C =>
            resolver := some (mkIdent (t.constName! ++ `resolve))
            `(C)
          | `t => `(table)
          | `F | `hints | `pos => pure (mkIdent key : Term)
          | _ =>
            let n := t.getAppFn.constName!
            if n == ``Op then
              let dep := t.appArg!.constName!
              dependencies := dependencies.push dep
              `((← need accel.$(keyIdent dep):ident))
            else
              let verify := n.getPrefix ++ .mkSimple ("verify" ++ n.getString!)
              let mut vt := (← getConstInfo verify).type
              let mut deps := #[]
              while vt.isForall do
                if vt.bindingDomain!.isAppOf ``Op then
                  let dep := vt.bindingDomain!.appArg!.constName!
                  dependencies := dependencies.push dep
                  deps := deps.push (← `((← need accel.$(keyIdent dep):ident)))
                vt := vt.bindingBody!
              `((← ($(mkIdent verify) F hints C table $deps*)).down)
        args := args.push arg
        ty := ty.bindingBody!
      let mut call ← `($id $args*)
      if let some resolve := resolver then
        call ← `(do
          let C ← ($resolve table)
          ($call))
      branches := branches.push (op, call, bound)
    let deps := dependencies.toList.eraseDups.toArray
    let fields := deps.map keyIdent
    let ops := deps.map mkIdent
    elabCommand (← `(structure Registry extends Accel F where
      $[protected $fields:ident : Option (Op F $ops) := none]*))
    elabCommand (← `(instance : CoeOut (Registry F) (Accel F) := ⟨Registry.toAccel⟩))
    let values ← fields.mapM fun field => `((accel.$(field):ident).map (·.push fe))
    elabCommand (← `(def Registry.push {F : FEnv} (accel : Registry F) (fe : FEntry) :
        Registry (F.push fe) := { toAccel := accel.toAccel.push fe, $[$fields:ident := $values],* }))
    let mut body ← `(pure accel)
    for (op, call, bound) in branches.reverse do
      let update ← if deps.contains op then
          `({ accel with toAccel := table', $(keyIdent op):ident := some verified })
        else `({ accel with toAccel := table' })
      let checks := bound.toArray
      let branch ← `(do
        let verified ← ($call)
        let table' := accel.toAccel.register verified $checks*
        pure $update)
      body ← `(if name == $(quote op) then $branch else $body)
    elabCommand (← `(def verifyOp (accel : Registry F) (pos : Nat) (name : Name) :
        EIO Failure (Registry F) := $body))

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

syntax "decision_rules " (&"literals ")? term:max ppSpace term:max ppSpace term:max
  (" via " ident ident ident)? : command

set_option hygiene false in
def decisionRules (literals : Bool) (p d b : Term) (branch : Option (Ident × Ident × Ident)) :
    CommandElabM Unit := do
  let ctx ← if literals then pure #[] else
    pure #[← `(schemaBinder| (y : nat C.Nat)), ← `(schemaBinder| (x : nat C.Nat))]
  let params := if literals then #[mkIdent `β, mkIdent `γ] else #[]
  let declare (id : Name) (rule : Term) : CommandElabM Unit := do
    if params.isEmpty then elabCommand (← `(def $(mkIdent id) : Schema := $rule))
    else elabCommand (← `(def $(mkIdent id) ($params:ident* : Bool) : Schema := $rule))
  declare `propType (← `(schema% $ctx:schemaBinder* ⊢ $p : prop))
  if let some (reduce, yes, no) := branch then
    declare `unfold (← `(schema% $ctx:schemaBinder* ⊢ $d ≡
      $reduce C $p $b ($yes C y x) ($no C y x) : FExpr.Decidable C $p))
    for (proof, ty, label) in [(yes, mkIdent `yesTy, "yes"), (no, mkIdent `noTy, "no")] do
      declare (.mkSimple (label ++ "Type")) (← `(schema% $ctx:schemaBinder* ⊢
        $proof C y x : $ty C $p $b))
      declare (.mkSimple (label ++ "Congr")) (← `(schema% $ctx:schemaBinder* (β : bool C.Bool) ⊢
        $ty C $p β : prop))
    declare `decideCongr (← `(schema% (P : prop) (β : bool C.Bool)
      (yes : yesTy C P β) (no : noTy C P β) ⊢ $reduce C P β yes no : FExpr.Decidable C P))
  else
    let r ← `(FExpr.Decidable.reflects_decide C $p $d)
    declare `unfold (← `(schema% $ctx:schemaBinder* ⊢
      $d ≡ FExpr.Decidable.intro C $p $b $r : FExpr.Decidable C $p))
    declare `reflects (← `(schema% $ctx:schemaBinder* ⊢ $r : FExpr.Bool.Reflects C $b $p))

elab_rules : command
  | `(decision_rules literals $p $d $b) => decisionRules true p d b none
  | `(decision_rules $p $d $b) => decisionRules false p d b none
  | `(decision_rules $p $d $b via $r $y $n) => decisionRules false p d b (some (r, y, n))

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
