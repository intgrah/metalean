/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.Tactic.Simp
public meta import Lean.LabelAttribute
public meta import Mathlib.Tactic.FinCases
public import Metalean.Typing.Substitution

public meta section

namespace Lean.Elab.Tactic

open Lean.Meta
open Metalean (Defeq IsType SubstCongr)

namespace Typing

register_label_attr typing_rule

structure Context where
  simp : Simp.Context
  subst : Simp.Context
  procs : Simp.SimprocsArray
  hyps : Array Expr
  rules : NameMap (Array Name)

def subject? (j : Expr) : Option Expr := do
  if j.isAppOf ``IsType then return j.appArg!
  if j.isAppOf ``Exists then
    let .lam _ _ body _ := j.appArg! | none
    let_expr Defeq _ _ _ _ _ e _ _ := body | none
    return e
  let_expr Defeq _ _ _ _ _ e _ _ := j | none
  return e

open Metalean in
def context : TacticM Context := do
  let stx ← `(tactic| simp [Level.imax_zero, Expr.prop,
    Quot.relType, Quot.motiveType, Expr.wk,
    Expr.inst, -Expr.rename_rename,
    Ctor.ordinaryFieldExpr, Ctor.fieldType,
    Ctor.positiveFieldExpr, PosField.instantiatedType,
    ↓PosField.inst_eq, PosField.instL, PosField.subst,
    PosField.type, IndArgs.ind,
    Matrix.empty_eq, Fin.const_fin_one,
    Inductive.paramType, Inductive.indexType, Ctx.proj])
  let s ← mkSimpContext stx false
  let some wk ← getUnfoldEqnFor? ``Expr.wk (nonRec := true)
    | throwError "missing equation for Expr.wk"
  let subst ← mkSimpContext (← `(tactic| simp only [← $(mkIdent wk):ident,
    Expr.wk_subst_extend, Expr.subst_id])) false
  let mut thms := s.ctx.simpTheorems
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnf d.type).isAppOf ``Defeq then
      hyps := hyps.push d.toExpr
    if d.type.isAppOf ``Eq then
      thms ← thms.addTheorem (.fvar d.fvarId) d.toExpr
  let mut rules : NameMap (Array Name) := {}
  for r in ← labelled `typing_rule do
    let some lhs := subject? (← getConstInfo r).type.getForallBody
      | throwError "expected a typing judgment in the conclusion of {r}"
    let some head := lhs.getAppFn.constName?
      | throwError "expected a fixed head in the conclusion of {r}"
    rules := rules.insert head ((rules.getD head #[]).push r)
  return ⟨s.ctx.setSimpTheorems thms, subst.ctx, s.simprocs, hyps, rules⟩

def Context.reduce (ctx : Context) (e : Expr) : MetaM Simp.Result := do
  let (r, _) ← Meta.simp e ctx.simp ctx.procs
  r.mkEqTrans (← Meta.simp r.expr ctx.subst).1

def sameContext (j₁ j₂ : Expr) : MetaM Bool :=
  isDefEq (j₁.getBoundedAppFn 3) (j₂.getBoundedAppFn 3)

def Context.lookup (ctx : Context) (target : Expr) : MetaM (Option Expr) := do
  let_expr Defeq _ _ _ _ _ lhs rhs _ := target | return none
  for h in ctx.hyps do
    let p ← whnf (← inferType h)
    let_expr Defeq _ _ _ _ _ a b _ := p | continue
    unless ← sameContext p target do continue
    if ← isDefEq lhs a then
      if ← isDefEq rhs b then return some h
      if ← isDefEq rhs a then return some (← mkAppM ``Defeq.left #[h])
    if ← isDefEq lhs b then
      if ← isDefEq rhs b then return some (← mkAppM ``Defeq.right #[h])
      if ← isDefEq rhs a then return some (← mkAppM ``Defeq.symm #[h])
  return none

def Context.snoc (ctx : Context) (ha : MVarId) : MetaM Context := do
  let j ← instantiateMVars (← ha.getType)
  let_expr Defeq _ _ _ _ _ a _ _ := j | throwError "expected a binder type"
  let mut hyps := #[]
  for h in ctx.hyps do
    if ← sameContext (← whnf (← inferType h)) j then
      hyps := hyps.push (← mkAppM ``Defeq.wk #[a, h])
  return { ctx with hyps }

def Context.finish (ctx : Context) (g : MVarId) (h : Expr) : MetaM Unit := do
  let p ← whnf (← instantiateMVars (← inferType h))
  let q := (← instantiateMVars (← g.getType)).consumeMData
  unless q.hasExprMVar do
    if ← isDefEq p q then
      g.assign h
      return
  let .app j₁ t₁ := p | throwError "expected a judgment, got {p}"
  let .app j₂ t₂ := q | throwError "expected a judgment, got {q}"
  let a ← ctx.reduce t₁
  let b ← ctx.reduce t₂
  unless ← isDefEq (mkApp j₁ a.expr) (mkApp j₂ b.expr) do
    throwError
      "typing inferred{indentExpr a.expr}\nbut expected{indentExpr b.expr}\nfor{indentExpr q}"
  let h ← if let some e := a.proof? then mkEqMP (← mkCongrArg j₁ e) h else pure h
  let h ← if let some e := b.proof? then mkEqMPR (← mkCongrArg j₂ e) h else pure h
  g.assign h

def rule : Name → MetaM Name
  | ``Metalean.Expr.sort => pure ``Defeq.sortDF
  | ``Metalean.Expr.var => pure ``Defeq.var
  | ``Metalean.Expr.forallE => pure ``Defeq.forallEDF
  | ``Metalean.Expr.lam => pure ``Defeq.lamDF
  | ``Metalean.Expr.app => pure ``Defeq.appDF
  | ``Metalean.Expr.quot => pure ``Defeq.quotDF
  | ``Metalean.Expr.quotMk => pure ``Defeq.quotMkDF
  | ``Metalean.Expr.quotLift => pure ``Defeq.quotLiftDF
  | ``Metalean.Expr.quotInd => pure ``Defeq.quotIndDF
  | ``Metalean.Expr.ind => pure ``Defeq.indDF
  | ``Metalean.Expr.ctor => pure ``Defeq.ctorDF
  | ``Metalean.Expr.recr => pure ``Defeq.recrDF
  | ``Metalean.Expr.letE => pure ``Defeq.zeta
  | ``Metalean.Expr.const => pure ``Defeq.constDF
  | n => throwError "typing has no rule for {n}"

def fieldTypes (fields types : MVarId) : MetaM Unit := do
  let h ← forallTelescope (← fields.getType) fun xs _ => do
    let h ← mkAppM ``Defeq.regular #[mkAppN (mkMVar fields) xs]
    mkLambdaFVars xs (← mkAppM ``Exists.choose_spec #[h])
  unless ← isDefEq (← types.getType) (← inferType h) do
    throwError "typing needs field type congruence for{indentExpr (← types.getType)}"
  types.assign h

def inductiveArgs (e : Expr) : MetaM Expr := do
  let e ← whnf e
  let_expr Metalean.Expr.ind _ _ _ _ η _ ls ps as _ := e
    | let_expr Metalean.Expr.ctor _ _ _ _ η _ _ ls ps as _ _ := e
        | let_expr Metalean.Expr.recr _ _ _ _ η _ ls ps as vs preds sections b _ _ := e
            | throwError "expected an inductive expression, got {e}"
          let_expr Metalean.BlockElim.mk _ _ _ _ u ms mins qs := (← whnf b)
            | throwError "expected a block eliminator, got {b}"
          let a ← mkAppM ``Metalean.IndArgs.mk #[η, ls, ps, as]
          return ← mkAppM ``Metalean.Eliminator.mk #[a, vs, preds, sections, u, ms, mins, qs]
      return ← mkAppM ``Metalean.IndArgs.mk #[η, ls, ps, as]
  mkAppM ``Metalean.IndArgs.mk #[η, ls, ps, as]

def premises (r : Name) (lhs rhs : Expr) (g : MVarId) : MetaM (List MVarId) := do
  let cfg : ApplyConfig := { newGoals := .nonDependentOnly }
  if r == ``Defeq.indDF || r == ``Defeq.ctorDF || r == ``Defeq.recrDF then
    let_expr Defeq _ env _ _ ctx _ _ _ := (← g.getType)
      | throwError "expected a typing judgment"
    let h ← mkAppOptM r #[none, some env, none, none, some ctx, none,
      some (← inductiveArgs lhs), some (← inductiveArgs rhs)]
    return ← g.apply h cfg
  if r == ``Defeq.zeta then
    if ← isDefEq lhs rhs then
      let [body] ← g.applyConst ``Defeq.left cfg
        | throwError "typing expected a let expression"
      return ← body.applyConst r cfg
  g.applyConst r cfg

partial def check (ctx : Context) (g : MVarId) : MetaM Unit := g.withContext do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  if ← g.assumptionCore then return
  if target.isAppOf ``Metalean.ChoiceEq || target.isAppOf ``Metalean.IndArgsEq then
    return ← (← g.constructor).forM (check ctx)
  if target.isAppOf ``Eq then return ← g.refl
  if target.isForall then
    let_expr Fin n := (← whnf target.bindingDomain!)
      | throwError "typing expected a finite family{indentExpr target}"
    unless (← getNatValue? (← whnf n)).isSome do
      throwError "typing needs a derivation for the family{indentExpr target}"
    let (i, body) ← g.intro1P
    for branch in ← finCasesAt body i do
      check ctx branch
    return
  if let some h ← ctx.lookup target then
    ctx.finish g h
    return
  let some lhs := subject? target
    | throwError "typing needs a proof of{indentExpr target}"
  let head ← whnfHeadPred lhs fun e => pure (!e.getAppFn.constName?.any ctx.rules.contains)
  if let some rs := head.getAppFn.constName?.bind ctx.rules.get? then
    for r in rs do
      if let some _ ← observing? do
        let goals ← g.applyConst r
        for goal in goals do
          unless ← goal.isAssigned do check ctx goal
      then return
  if target.isAppOf ``IsType then
    let [body] ← g.applyConst ``Exists.intro { newGoals := .nonDependentOnly }
      | throwError "typing expected a type formation goal"
    check ctx body
    return
  let_expr Defeq _ _ _ _ _ _ rhs expected := target
    | throwError "typing expected a judgment{indentExpr target}"
  let e ← whnf lhs
  unless ← isConstructorApp e do
    throwError "typing found no hypothesis for{indentExpr target}"
  let r ← rule e.getAppFn.constName!
  let t ← mkFreshExprMVar (← inferType expected)
  let h ← mkFreshExprMVar (mkApp (target.getBoundedAppFn 1) t)
  let goals ← premises r lhs rhs h.mvarId!
  match (r, goals) with
  | (``Defeq.var, [ht]) =>
    if let some ht := (← simpTarget ht ctx.simp ctx.procs).1 then check ctx ht
  | (``Defeq.forallEDF, [ha, hb, hb']) =>
    check ctx ha
    check (← ctx.snoc ha) hb
    hb'.assign (← mkAppM ``Defeq.snocConv #[mkMVar ha, mkMVar hb])
  | (``Defeq.lamDF, [ha, hb, hb', he, he']) =>
    check ctx ha
    let inner ← ctx.snoc ha
    check inner he
    check inner hb
    hb'.assign (← mkAppM ``Defeq.snocConv #[mkMVar ha, mkMVar hb])
    he'.assign (← mkAppM ``Defeq.snocConv #[mkMVar ha, mkMVar he])
  | (``Defeq.appDF, [ha, hb, hf, hx, hi]) =>
    check ctx hf
    check ctx hx
    check ctx ha
    check (← ctx.snoc ha) hb
    let j ← instantiateMVars (← hx.getType)
    let_expr Defeq _ env _ _ Γ _ _ a := j
      | throwError "expected an argument typing judgement"
    let id ← mkAppOptM ``SubstCongr.id #[none, none, none, some env, some Γ]
    let ty ← mkAppM ``Metalean.Expr.subst_id #[a]
    let arg ← mkEqMPR (← mkCongrArg j.appFn! ty) (mkMVar hx)
    let σ ← mkAppM ``SubstCongr.extend #[id, ← mkAppM ``Defeq.regular #[mkMVar hx], arg]
    hi.assign (← mkAppM ``Defeq.substitution_congr #[σ, mkMVar hb])
  | (``Defeq.ctorDF, [hη, hl, hp, has, hf, hr, hft, hrt, hi]) =>
    check ctx hη
    check ctx hl
    check ctx hp
    check ctx has
    check ctx hf
    check ctx hr
    fieldTypes hf hft
    fieldTypes hr hrt
    check ctx hi
  | (``Defeq.zeta, [ht, hv, hr, hb]) =>
    check ctx ht
    check ctx hv
    if let some hb := (← simpTarget hb ctx.simp ctx.procs).1 then check ctx hb
    check ctx hr
  | _ => goals.forM (check ctx)
  ctx.finish g (← instantiateMVars h)

end Typing

elab "typing" : tactic => withMainContext do
  let ctx ← Typing.context
  liftMetaFinishingTactic (Typing.check ctx)

end Lean.Elab.Tactic
