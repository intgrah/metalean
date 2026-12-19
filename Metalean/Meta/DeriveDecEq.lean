/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util
public meta import Lean.Meta.Constructions.CasesOnSameCtor
public meta import Lean.Meta.Constructions.CtorIdx

public meta section

namespace Metalean.Meta.DeriveDecEq

open Lean Meta Elab Deriving

def recursiveField (names : List Name) : Expr → Option (Name × Nat)
  | .forallE _ domain body _ => do
    guard (domain.isAppOf ``Fin)
    let (name, n) ← recursiveField names body
    pure (name, n + 1)
  | type => do
    let name ← names.find? type.isAppOf
    pure (name, 0)

def comparison (fn : Ident) (a b : Term) : Nat → TermElabM Term
  | 0 => `($fn $a $b)
  | n + 1 => withFreshMacroScope do
    let i := mkIdent (← mkFreshUserName `i)
    let body ← comparison fn (← `($a $i)) (← `($b $i)) n
    `(letI : DecidablePred (fun $i => $a $i = $b $i) := fun $i => $body
      decidable_of_iff (∀ $i, $a $i = $b $i) funext_iff.symm)

def branch (names : List Name) (ctor : ConstructorVal) : TermElabM Term :=
  forallTelescopeReducing ctor.type fun xs result => do
    let result ← Core.betaReduce result
    let mut left : Array Term := #[]
    let mut right : Array Term := #[]
    let mut fields := #[]
    for x in xs[ctor.numParams...*] do
      if result.containsFVar x.fvarId! then
        left := left.push (← `(_))
      else
        let a := mkIdent (← mkFreshUserName `a)
        let b := mkIdent (← mkFreshUserName `b)
        left := left.push a
        right := right.push b
        let type ← inferType x
        fields := fields.push (a, b, recursiveField names type, ← isProp type)
    if left.isEmpty then left := left.push (← `(()))
    let mut body ← `(isTrue rfl)
    for (a, b, arity, proof) in fields.reverse do
      body ← withFreshMacroScope do
        if proof then
          return ← `(have h : @$a = @$b := rfl; by subst h; exact $body)
        let test ← `(if h : @$a = @$b then by subst h; exact $body
          else isFalse (by intro e; injection e; apply h; assumption))
        let some (name, n) := arity | return test
        let fn := mkIdent (← mkInstName `DecidableEq name)
        let d ← comparison fn (← `(@$a)) (← `(@$b)) n
        `(letI := $d; $test)
    `(@fun $left:term* $right:term* => $body)

def derive (ind : InductiveVal) : TermElabM Command := do
  let fn := mkIdent (← mkInstName `DecidableEq ind.name)
  let header ← mkHeader `DecidableEq 0 ind
  let x := mkIdent (← mkFreshUserName `x)
  let y := mkIdent (← mkFreshUserName `y)
  let cases ← mkFreshUserName (ind.name ++ `match_on_same_ctor)
  mkCasesOnSameCtor cases ind.name
  let branches ← ind.ctors.toArray.mapM fun c => do branch ind.all (← getConstInfoCtor c)
  let body ← if ind.numCtors = 1 then
    `($(mkCIdent cases) $x $y rfl $branches:term*)
  else
    let tag := mkCIdent (mkCtorIdxName ind.name)
    `(match decEq ($tag $x) ($tag $y) with
      | isTrue h => $(mkCIdent cases) $x $y h $branches:term*
      | isFalse h => isFalse fun e => h (congrArg $tag e))
  let binders := header.binders
  let target := header.targetType
  `(instance $fn:ident $binders:bracketedBinder* : DecidableEq $target :=
    fun $x $y => $body
    termination_by structural $x _ => $x)

initialize registerDerivingHandler ``DecidableEq fun names => do
  let some name := names[0]? | return false
  let .inductInfo ind ← getConstInfo name | return false
  unless ind.isRec && !ind.isNested && ind.all == names.toList do return false
  let applies ← Command.liftTermElabM <| ind.ctors.anyM fun c => do
    let ctor ← getConstInfoCtor c
    forallTelescopeReducing ctor.type fun xs _ =>
      xs[ctor.numParams...*].toArray.anyM fun x => do
        return recursiveField ind.all (← inferType x) matches some (_, _ + 1)
  unless applies do return false
  let cmds ← Command.liftTermElabM <| names.mapM fun n => do derive (← getConstInfoInduct n)
  let cmd ← `(command| mutual $[$cmds:command]* end)
  withEnableInfoTree false <| Command.elabCommand cmd
  return true

end Metalean.Meta.DeriveDecEq
