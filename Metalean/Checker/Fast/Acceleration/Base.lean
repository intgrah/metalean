/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Operations
public import Metalean.Checker.Fast.Acceleration.Schema
public meta import Lean.Elab.PreDefinition.Main

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration

namespace FExpr

/-- `Prop` -/
@[fexpr_unfold]
def prop : FExpr :=
  .sort .zero

end FExpr

syntax "fexpr_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| fexpr_simp $[[$ls,*]]? $[$loc]?) => do
    let ls := (ls.map (·.getElems)).getD #[]
    `(tactic| simp [fexpr_unfold, FExpr.instFVars, FExpr.instFVarsStep, FExpr.rewrite,
      FExpr.rewriteCore, FExpr.nat, FExpr.bool,
      FExpr.succ, FExpr.zero, FExpr.boolLit, FExpr.op₂, FExpr.natArrow, FExpr.natArrow₂,
      $ls,*] $[$loc]?)

syntax "schema_args " ident " using " term,* : tactic

macro_rules
  | `(tactic| schema_args $s:ident using $hs,*) => do
    let mut split ← `(tactic| (simp [$s:ident] at hi <;> omega))
    for h in hs.getElems.reverse do
      split ← `(tactic| (
        cases i with
        | zero => fexpr_simp [$s:ident]; exact $h
        | succ i => $split:tactic))
    `(tactic| (intro i hi; $split:tactic))

syntax "schema_inst " term:max ident term:max term:max " using " term,* : tactic

set_option hygiene false in
macro_rules
  | `(tactic| schema_inst $h $s:ident $as $bs using $hs,*) =>
    `(tactic| (
      have this := ($h).inst hF hE (as := $as) (bs := $bs) rfl rfl
        (by schema_args $s using $hs,*)
      fexpr_simp [$s:ident] at this ⊢
      exact this))

syntax "apply_schema " ident " := " term:max " using " term,* (" unfolding " ident,*)? : tactic

open Lean Meta Elab Tactic in
set_option hygiene false in
elab_rules : tactic
  | `(tactic| apply_schema $c := $h using $hs,* $[unfolding $us,*]?) => withMainContext do
    let spec ← inferType (← elabTerm h none)
    let some s := spec.getAppArgs.back? | throwError "expected a schema: {spec}"
    let name ← if s.isFVar then pure (← s.fvarId!.getDecl).userName
      else if let some n := s.getAppFn.constName? then pure n
      else throwError "expected a schema binding: {s}"
    let mut as := #[]
    let mut bs := #[]
    for arg in hs.getElems do
      let t ← Lean.Meta.whnf (← instantiateMVars (← inferType (← elabTerm arg none)))
      unless t.isAppOfArity ``FEq 5 do throwErrorAt arg "expected FEq: {t}"
      as := as.push (← Term.exprToSyntax t.getAppArgs[2]!)
      bs := bs.push (← Term.exprToSyntax t.getAppArgs[3]!)
    if as.isEmpty then
      evalTactic (← `(tactic| have $c := Schema.Spec.closed $h hF hE))
    else
      let id := mkIdent name
      let extra := (us.map (·.getElems)).getD #[]
      evalTactic (← `(tactic| (
        have $c := ($h).inst hF hE (as := #[$as,*]) (bs := #[$bs,*]) rfl rfl
          (by schema_args $id using $hs,*)
        fexpr_simp [$id:ident, $[$extra:ident],*] at $c:ident)))

variable {F : FEnv} {ζ : Sigs} {E : Env ζ} {p : Nat}

theorem FExpr.NoProj.nat (p : Nat) : (FExpr.nat p).NoProj :=
  .ind (by simp) (by simp)

theorem FExpr.NoProj.bool (b : Nat) : (FExpr.bool b).NoProj :=
  .ind (by simp) (by simp)

theorem FExpr.NoProj.boolLit (b : Nat) (v : Bool) : (FExpr.boolLit b v).NoProj := by
  cases v <;> exact .ctor (by simp) (by simp) (by simp)

theorem FExpr.NoProj.zero (p : Nat) : (FExpr.zero p).NoProj :=
  .ctor (by simp) (by simp) (by simp)

theorem FExpr.NoProj.succ (p : Nat) {fe : FExpr} (h : fe.NoProj) : (FExpr.succ p fe).NoProj :=
  .ctor (by simp) (by simp) (by simp [h])

theorem FEq.left {a b t : FExpr} :
    FEq E a b t →
    FEq E a a t :=
  fun h => h.trans h.symm

theorem FEq.natLit (hF : FEnv.Denotes F E) (hn : NatSpec F p) (a : Nat) :
    FEq E (.natLit p a) (.natLit p a) (FExpr.nat p) :=
  have ⟨_, hnat⟩ := hn.sig
  have ⟨η, hη, _⟩ := hF.inductive hnat
  ⟨.natLit p a, .natLit p a, .nat p, fun _ _ _ =>
    ⟨_, _, _, .natLit hη, .natLit hη, .nat hη, Expr.natLit_typed η a⟩⟩

theorem FEq.zeroLit (hF : FEnv.Denotes F E) (hn : NatSpec F p) :
    FEq E (FExpr.zero p) (.natLit p 0) (FExpr.nat p) :=
  have ⟨_, hnat⟩ := hn.sig
  have ⟨η, hη, _⟩ := hF.inductive hnat
  ⟨.zero p, .natLit p 0, .nat p, fun _ _ _ =>
    ⟨_, _, _, .zero hη, .natLit hη, .nat hη, Expr.natLit_typed η 0⟩⟩

theorem FEq.succLit (hF : FEnv.Denotes F E) (hn : NatSpec F p) (a : Nat) :
    FEq E (FExpr.succ p (.natLit p a)) (.natLit p (a + 1)) (FExpr.nat p) :=
  have ⟨_, hnat⟩ := hn.sig
  have ⟨η, hη, _⟩ := hF.inductive hnat
  ⟨.succ p (.natLit p a), .natLit _ _, .nat p,
    fun _ _ _ => ⟨_, _, _, .succLit hη, .natLit hη, .nat hη,
      Expr.natLit_typed η (a + 1)⟩⟩

end Metalean.Checker.Fast
