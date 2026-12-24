/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Meta.AppBuilder

/-!
# Projections
Derive projections for indexed inductives when Lean cannot
-/

public meta section

namespace Metalean.Meta

open Lean Meta Elab Command

elab "generate_projections " pred:ident names:ident+ : command => do
  let ind ← getConstInfoInduct (← resolveGlobalConstNoOverload pred)
  let [ctor] := ind.ctors | throwErrorAt pred "expected a single constructor"
  let ctor ← getConstInfoCtor ctor
  liftTermElabM do
    forallTelescope ctor.type fun xs result => do
      let args := result.getAppArgs
      unless (← isProp result) && args == xs.take args.size do
        throwErrorAt pred "expected a predicate with its parameters and indices first"
      let fields := xs.drop args.size
      unless fields.size == names.size do
        throwErrorAt pred "expected {fields.size} projection names"
      let indices := args.drop ind.numParams
      withLocalDeclD `h result fun h => do
        for field in fields, name in names do
          let target ← inferType field
          unless (← isProp target) && !fields.any (target.containsFVar ·.fvarId!) do
            throwErrorAt name "expected a proof independent of the other premises"
          let motive ← mkLambdaFVars (indices.push h) target
          let branch ← mkLambdaFVars (indices ++ fields) field
          let cases := (args.take ind.numParams).push motive ++ indices ++ #[h, branch]
          let proof ← mkAppOptM (mkCasesOnName ind.name) (cases.map some)
          let type ← mkForallFVars (args.push h) target
          addDecl <| .thmDecl {
            name := ind.name ++ name.getId
            levelParams := ctor.levelParams
            type := type.inferImplicit args.size (considerRange := true)
            value := ← mkLambdaFVars (args.push h) proof
          }
