/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.Tactic.Induction

public meta section

namespace Metalean.Meta

open Lean Elab.Tactic Meta

/-- Structural induction with the actual constructor available as a local definition in each branch -/
syntax (name := inductionCases) "induction_cases " ident
  (" generalizing " ident+)? " with " ident " => " tacticSeq
  (ppDedent(colGe Lean.Parser.Tactic.inductionAlt))* : tactic

elab_rules : tactic
| `(tactic| induction_cases $h:ident $[generalizing $vars:ident*]?
    with $ctor:ident => $body:tacticSeq $special:inductionAlt*) => withMainContext do
  let major ← getFVarId h
  let type ← whnf (← major.getType)
  let info ← getConstInfoInduct type.getAppFn.constName!
  let recInfo ← getConstInfoRec (mkRecName info.name)
  unless recInfo.numMotives == 1 do
    throwError "induction_cases requires a single-motive structural recursor"
  let names ← special.mapM fun alt => do
    let `(Parser.Tactic.inductionAlt| | $[@]? $name:ident $_args* => $_seq:tacticSeq) := alt
      | throwErrorAt alt "expected a named induction case"
    pure name.getId.eraseMacroScopes
  let rules := recInfo.rules.toArray.filter fun rule =>
    !names.contains (.mkSimple rule.ctor.getString!)
  let alts ← rules.mapM fun rule => do
    let alt := mkIdent (.mkSimple rule.ctor.getString!)
    let ref ← Elab.Term.exprToSyntax (mkConst rule.ctor type.getAppFn.constLevels!)
    `(Parser.Tactic.inductionAlt| | $alt:ident =>
      let $ctor:ident := $ref
      ($body:tacticSeq))
  let recursor := mkIdent recInfo.name
  evalTactic (← `(tactic| induction $h:ident using $recursor:ident
    $[generalizing $vars:ident*]? with $special:inductionAlt* $alts:inductionAlt*))

end Metalean.Meta
