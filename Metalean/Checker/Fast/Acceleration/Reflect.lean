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

def opField (n : Name) : Ident := mkIdent (.mkSimple ("Nat_" ++ n.getString! ++ "?"))

set_option hygiene false in
elab "dispatch% " ids:ident,* : term <= expected => do
  let mut body ← `(pure accel)
  for id in ids.getElems.reverse do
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
          if n.getPrefix == `Metalean.Checker.Fast.Decide then
            let verify := mkIdent (n.getPrefix ++ .mkSimple ("verify" ++ n.getString!))
            let deps ← match n.getString! with
              | "DecEqBool" => pure #[]
              | "DecLe" => pure #[← `((← need accel.Nat_ble?))]
              | _ => pure #[← `((← need accel.Nat_beq?))]
            `((← ($verify F hints C table $deps*)).down)
          else
            `((← need accel.$(opField t.appArg!.constName!):ident))
      args := args.push arg
      ty := ty.bindingBody!
    let mut branch ← `(do pure { accel with $(opField op):ident := some (← ($id $args*)) })
    if let some resolve := resolver then
      branch ← `(do
        let C ← ($resolve table)
        ($branch))
    body ← `(if name == $(quote op) then $branch else $body)
  elabTerm body expected

end Metalean.Checker.Fast.Reflection
