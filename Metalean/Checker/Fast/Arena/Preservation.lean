/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Assert
public meta import Lean.Meta.Tactic.Clear
public import Metalean.Checker.Fast.Cache.State
public import Mathlib.Data.List.Forall2

public meta section

namespace Lean.Elab.Tactic

open Lean.Meta
open Metalean.Checker.Fast (LocalArena Caches Subst Translation ExprId)

namespace ArenaMono

structure Edge where
  dst : Expr
  src : Expr
  proof : Expr

def arena (s : Expr) : Expr :=
  mkApp (mkConst ``Caches.arena) s

def edges (rel : Name) : MetaM (Array Edge) := do
  let mut result := #[]
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData.headBeta
    let some n := t.getAppFn.constName? | continue
    if n == rel then
      result := result.push ⟨t.appFn!.appArg!, t.appArg!, d.toExpr⟩
    else if rel == ``LocalArena.Extends then
      let h ←
        if n == ``Caches.Extends then pure d.toExpr
        else if n == (``Subst).str "Extends" || n == (``Translation).str "Extends" then
          mkAppM (n.str "caches") #[d.toExpr]
        else continue
      result := result.push ⟨arena t.appFn!.appArg!, arena t.appArg!,
        ← mkAppM ``Caches.Extends.arena #[h]⟩
  return result

def paths (rel : Name) (dst : Expr) : MetaM (Array (Expr × Expr)) := do
  let es ← edges rel
  let mut ps := #[(dst, ← mkAppM (rel.str "refl") #[dst])]
  let mut i := 0
  while h : i < ps.size do
    let (b, hb) := ps[i]
    i := i + 1
    for e in es do
      unless ← isDefEq b e.dst do continue
      if ps.any (·.1 == e.src) then continue
      let he ← if i == 1 then pure e.proof else mkAppM (rel.str "trans") #[hb, e.proof]
      ps := ps.push (e.src, he)
  return ps

def extension? (ps : Array (Expr × Expr)) (a : Expr) : MetaM (Option Expr) := do
  for (b, h) in ps do
    if ← isDefEq a b then return some h
  return none

def extension (ps : Array (Expr × Expr)) (a : Expr) : MetaM Expr := do
  let some h ← extension? ps a
    | throwError "No extension of {a} to {ps[0]!.1} in the local context"
  return h

def info (a i : Expr) : MetaM Expr := do
  let ps ← paths ``LocalArena.Extends a
  for d in ← getLCtx do
    let_expr Eq _ lhs rhs := (← instantiateMVars d.type).consumeMData | continue
    let_expr LocalArena.info b j := lhs | continue
    unless rhs.isAppOf ``some && (← isDefEq i j) do continue
    let some he ← extension? ps b | continue
    return ← mkAppM ``LocalArena.Extends.info #[he, d.toExpr]
  throwError "Freshness requires a successful info lookup for {i} in {a}"

def rule (n : Name) (t : Expr) : MetaM Name := do
  if n == (``Translation).str "Valid" then return n.str "arena"
  if n != (``Caches).str "Realized" then return n.str "mono"
  let some p := t.appArg!.getLambdaBody.getAppFn.constName?
    | throwError "Expected a named cache claim, got {t.appArg!}"
  if p == (``ExprId).str "Typable" then return n.str "typable_mono"
  if p == (``ExprId).str "IsType" then return n.str "isType_mono"
  return p.str "mono"

def preserve (ps : Array (Expr × Expr)) (h t : Expr) : MetaM Expr := do
  if t.isAppOfArity ``Eq 3 && t.appArg!.isAppOf ``some then
    let lhs := t.appFn!.appArg!
    if lhs.isAppOf ``LocalArena.node? || lhs.isAppOf ``LocalArena.info then
      let he ← extension ps lhs.appFn!.appArg!
      let n := if lhs.isAppOf ``LocalArena.node? then ``LocalArena.Extends.node
        else ``LocalArena.Extends.info
      return ← mkAppM n #[he, h]
    if lhs.isAppOf ``LocalArena.level? || lhs.isAppOf ``LocalArena.get? then
      let he ← extension ps lhs.appFn!.appArg!
      let n := if lhs.isAppOf ``LocalArena.level? then ``LocalArena.Extends.levels
        else ``LocalArena.Extends.nodes
      return ← mkAppM n #[he, lhs.appArg!, t.appArg!.appArg!, h]
  else if let some n := t.getAppFn.constName? then
    for arg in t.getAppArgs do
      let a := if arg.isAppOf ``LocalArena.level? then arg.appArg! else arg
      let ty ← inferType a
      let he ←
        if ty.isConstOf ``LocalArena then extension ps a
        else if ty.isConstOf ``Caches && ps[0]!.1.isAppOf ``Caches.arena then
          extension (← paths ``Caches.Extends ps[0]!.1.appArg!) a
        else continue
      if n == ``ExprId.FreshFor then
        return ← mkAppM (n.str "mono") #[h, he, ← info a t.appArg!]
      let p ← mkAppM (← rule n t) #[h, he]
      if (← inferType p).isForall then
        throwError "Preserving {t} requires additional premises: {← inferType p}"
      return p
  throwError "No arena preservation rule for {t}"

def lift (ps : Array (Expr × Expr)) (h t : Expr) : MetaM Expr := do
  let imp (p : Expr) := withLocalDeclD `h p fun x => do
    mkLambdaFVars #[x] (← preserve ps x p.headBeta)
  match_expr t with
  | Or p q => mkAppM ``Or.imp #[← imp p, ← imp q, h]
  | List.Forall₂ α β r _ _ =>
    let f ← withLocalDeclD `a α fun a => withLocalDeclD `b β fun b => do
      mkLambdaFVars #[a, b] (← imp (mkApp2 r a b))
    mkAppM ``List.Forall₂.imp #[f, h]
  | _ => preserve ps h t

end ArenaMono

open ArenaMono in
/--
`arena_mono` proves `b.Extends a` for arenas or caches by composing extension
hypotheses in the local context. For example, given `b.Extends a` and
`c.Extends b`, it proves `c.Extends a`.

To carry hypotheses forward to a later state, use `arena_mono s at h₁ h₂`.
-/
elab "arena_mono" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``LocalArena.Extends || t.isAppOf ``Caches.Extends do
    throwError "Expected an arena or cache extension, got {t}"
  if t.hasExprMVar then throwError "Unresolved extension endpoints: {t}"
  let ps ← paths t.getAppFn.constName! t.appFn!.appArg!
  g.assign (← extension ps t.appArg!)
  replaceMainGoal []

open ArenaMono in
/--
`arena_mono s at h₁ h₂` carries the named hypotheses forward to the arena
or cache state `s`, keeping their names. Each hypothesis can start at a
different state.

For example, given `s₂.arena.Extends s₁.arena` and `hn : s₁.arena.node? i = some n`,
`arena_mono s₂ at hn` gives `hn : s₂.arena.node? i = some n`.

Use `arena_mono` alone to prove an extension goal.
-/
elab "arena_mono " colGt s:ident " at" hs:(ppSpace colGt ident)+ : tactic => withMainContext do
  let dst := mkFVar (← getFVarId s)
  let a := if (← inferType dst).isConstOf ``Caches then arena dst else dst
  let ps ← paths ``LocalArena.Extends a
  let fs ← hs.mapM fun id => getFVarId id
  let facts ← hs.zipWithM (bs := fs) fun id f => withRef id do
    let t := (← instantiateMVars (← f.getType)).consumeMData.headBeta
    let value ← forallTelescope t fun xs body => do
      mkLambdaFVars xs (← ArenaMono.lift ps (mkAppN (mkFVar f) xs) body.headBeta)
    pure ({ userName := ← f.getUserName, type := ← inferType value, value } : Hypothesis)
  let (_, g) ← (← getMainGoal).assertHypotheses facts
  replaceMainGoal [← g.tryClearMany fs]

end Lean.Elab.Tactic
