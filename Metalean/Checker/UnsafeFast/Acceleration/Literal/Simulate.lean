/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public meta import Lean.Elab.PreDefinition.Main
public import Metalean.Checker.UnsafeFast.Acceleration.Literal.LiteralRec

public meta section

namespace Metalean.Checker.UnsafeFast.Simulation

open Lean Meta Elab Term

set_option hygiene false

def definingEquation (fn : Lean.Name) : MetaM Lean.Name := do
  let name := fn.appendAfter "_def"
  if (← getEnv).contains name then return name
  let some #[eqn] ← getEqnsFor? fn | throwError "expected a defining equation for {fn}"
  return eqn

def equation (name : Lean.Name) : MetaM (Lean.Expr × Lean.Expr) := do
  let t := (← getConstInfo name).type
  let some (_, lhs, rhs) := t.getForallBody.eq? | throwError "expected an equation: {t}"
  return (lhs, rhs)

abbrev Code := Array (TSyntax `tactic)

def seq (ts : Code) (last : TSyntax `tactic) : TermElabM (TSyntax `tactic) := do
  ts.foldrM (fun t r => `(tactic| ($t:tactic; $r:tactic))) last

def schema (field : Term) (args : Array Term) : StateT Code TermElabM Term := do
  let id := mkIdent (.mkSimple s!"inst{(← get).size}")
  modify (·.push (← `(tactic| apply_schema $id := $field using $args,*)))
  return id

def transChain (hs : Array Term) (tail : Term) : TermElabM Term :=
  hs.foldrM (fun h r => `(FEq.trans $h $r)) tail

def project (expr : Lean.Expr) : MetaM Lean.Expr := do
  let mut e := expr
  while let some n := e.getAppFn.constName? do
    unless (← getEnv).isProjectionFn n do break
    let some d ← unfoldDefinition? e | throwError "cannot unfold {e}"
    if d.getAppFn.hasLooseBVars then throwError "dependent instance in {e}"
    let some f ← reduceProj? d.getAppFn | throwError "cannot reduce {d}"
    e := (mkAppN f d.getAppArgs).headBeta
  return e

structure Value where
  val : Term
  proof : Term

def emitTest (visit : Lean.Expr → StateT Code TermElabM Value) (e : Lean.Expr) :
    StateT Code TermElabM Value := do
  let args := e.getAppArgs
  if args.all (·.isConst) then
    let xs := args.map fun x => mkIdent x.constName!
    return ⟨← `(fl $xs*), ← `(hfl $xs*)⟩
  let mut hs := #[← `(hf)]
  let mut vs := #[]
  for t in args do
    let #[p, _] := t.getAppArgs | throwError "expected a decision: {t}"
    let some (_, m, n) := p.eq? | throwError "expected decidable equality"
    let u ← visit m
    let v ← visit n
    let c ← schema (← `(hdecideCongr)) #[u.proof, v.proof]
    hs := hs.push (← `(FEq.trans $c (hde hF hE $(u.val) $(v.val))))
    vs := vs.push (← `($(u.val) == $(v.val)))
  let d ← schema (← `(hfApp)) hs
  return ⟨← `(fl $vs*), ← `(FEq.trans $d (hfl $vs*))⟩

partial def emitFix (fn : Lean.Name) (e : Lean.Expr) : StateT Code TermElabM Value := do
  if let .letE _ _ v b _ := e then return ← emitFix fn (b.instantiate1 v)
  let visit := emitFix fn
  if let .bvar i := e then
    let some x := #[← `(b), ← `(a)][i]? | throwError "unbound index {i}"
    return ⟨x, ← `(FEq.natLit hF hn $x)⟩
  if let some i := e.nat? then
    let x := Syntax.mkNumLit (toString i)
    return ⟨x, ← `(FEq.natLit hF hn $x)⟩
  if let #[_, p, _, x, y] := e.getAppArgs then
    if e.isAppOf ``ite then
      let some (ty, test, _) := p.eq? | throwError "expected equality"
      let u ← visit x
      let v ← visit y
      if ty.isConstOf ``Nat then
        let t ← visit test
        return ⟨← `(if $(t.val) = 0 then $(u.val) else $(v.val)),
          ← `(hfix.ifZeroEval hF hE hn hd $(t.val) $(u.proof) $(v.proof))⟩
      let t ← emitTest visit test
      let id := mkIdent (.mkSimple s!"cond{(← get).size}")
      modify (·.push (← `(tactic| (
        have $id := hfix.ifTrueEval hF hE hdb $(t.proof) $(u.proof) $(v.proof)
        rw [Bool.cond_eq_ite] at $id:ident))))
      return ⟨← `(if $(t.val) then $(u.val) else $(v.val)), id⟩
  if e.isAppOf fn then
    let args := e.getAppArgs
    let some x := args.pop.back? | throwError "expected a binary recursive call: {e}"
    let some y := args.back? | throwError "expected a binary recursive call: {e}"
    let u ← visit x
    let v ← visit y
    let pair ← schema (← `(hfix.pairCongr)) #[u.proof, v.proof]
    let lt ← schema (← `(hrecLemmaType)) #[← `(ha), ← `(hb), ← `(hp)]
    let decrease ← match (← project x).getAppFn.constName? with
      | some ``Nat.mod => `(Nat.mod_lt _ (Nat.pos_of_ne_zero ha₀))
      | some ``Nat.div => `(Nat.div_lt_self (Nat.pos_of_ne_zero ha₀) (by decide))
      | _ => throwError "unsupported decreasing argument for {fn}"
    let op ← if args.size == 3 then `($(mkIdent fn) fl) else `($(mkIdent fn))
    return ⟨← `($op $(u.val) $(v.val)), ← `(hrec $decrease $pair $lt)⟩
  let e ← project e
  let some (.str _ key) := e.getAppFn.constName? | throwError "expected a named operation: {e}"
  let mut args : Array Value := #[]
  for a in e.getAppArgs do
    let v ← match args[e.getAppArgs.idxOf a]? with
      | some v => pure v
      | none => visit a
    args := args.push v
  let xs := args.map (·.val)
  let val ← `($(mkIdent e.getAppFn.constName!) $xs*)
  let h := mkIdent (.mkSimple ("h" ++ key))
  let proof ← `(($h).eq hF hE $xs*)
  if e.getAppArgs.all (fun a => a.isBVar || a.nat?.isSome) then return ⟨val, proof⟩
  let c ← schema (mkIdent (h.getId.appendAfter "Congr")) (args.map (·.proof))
  return ⟨val, ← `(FEq.trans $c $proof)⟩

def fixProof (fn eqn : Lean.Name) (lhs rhs : Lean.Expr) : TermElabM Term := do
  let #[_, _, _, x, y] := rhs.getAppArgs | throwError "expected a conditional: {rhs}"
  let mut args := #[]
  let mut ts := #[]
  let mut closed := #[mkIdent `hG]
  if lhs.getAppNumArgs == 3 then
    ts := ts.push (← `(tactic| have hf := Schema.Spec.closed hfType hF hE))
    ts := ts.push (← `(tactic| have hfClosed := hf.instFVars))
    closed := closed.push (mkIdent `hfClosed)
    ts := ts.push (← `(tactic| have hfl (β γ : Bool) := Schema.Spec.closed (hfEval β γ) hF hE))
    args := args.push (← `(hf))
  args := args ++ #[← `(ha), ← `(hb), ← `(hr)]
  let (u, start) ← (emitFix fn x).run ts
  let (v, rest) ← (emitFix fn y).run #[]
  let chain := #[← `(c₁), ← `(c₂), ← `(c₃)]
  let finish ← seq rest (← `(tactic| exact $(← transChain chain v.proof)))
  let main ← seq start (← `(tactic| (
    apply_schema c₁ := hbodyBeta using $args,* unfolding $closed,*
    apply_schema heq := hfix.eqNatType using ha, FEq.natLit hF hn 0
    apply_schema ht := hfix.constLamType using heq, FEq.left $(u.proof)
    apply_schema he := honFalseType using $args,*
    have ⟨p, hp, c₂⟩ := hd a 0 hF hE ht he
    rw [($(mkIdent eqn))]
    by_cases ha₀ : a = 0
    · rw [ite_eq_left ha₀]
      rw [beq_iff_eq.mpr ha₀, Bool.cond_true] at hp c₂
      apply_schema c₃ := hfix.constBeta using heq, FEq.left $(u.proof), hp
      exact $(← transChain chain u.proof)
    · rw [ite_eq_right ha₀]
      rw [beq_eq_false_iff_ne.mpr ha₀, Bool.cond_false] at hp c₂
      apply_schema c₃ := honFalseBeta using $args,*, hp
      $finish:tactic)))
  `(by
    intro hg a b R hr hrec
    have hG := hg.instFVars
    have ha := FEq.natLit hF hn a
    have hb := FEq.natLit hF hn b
    $main:tactic)

def litProof (rhs : Lean.Expr) : TermElabM Term := do
  if rhs.nat? == some 0 then return ← `(FEq.zeroLit hF hn)
  if (← project rhs).isAppOf ``Nat.add then return ← `(FEq.succLit hF hn _)
  `(FEq.natLit hF hn _)

def fuelLemma (fn : Lean.Name) (suffix : String) : TermElabM (Ident × Lean.Expr) := do
  let n := fn.appendAfter suffix
  let (_, rhs) ← equation n
  return (mkIdent n, rhs)

def fuelProof (fn : Lean.Name) : TermElabM Term := do
  let (step, rhs) ← fuelLemma fn ("_eq_sub_" ++ fn.getString!)
  let (zero, rhs₀) ← fuelLemma fn "_zero"
  let (lt, rhs₁) ← fuelLemma fn "_eq_of_lt"
  `(by
    constructor
    · intro _ _ hF hn a b hb hba
      simp (disch := assumption) only [$step:ident]
      exact $(← litProof rhs)
    · intro _ _ hF hn a b h
      rcases h with rfl | h
      · rw [($zero)]
        exact $(← litProof rhs₀)
      · rw [$lt h]
        exact $(← litProof rhs₁))

elab "fuel_proof% " id:ident : term <= expected => do
  elabTerm (← fuelProof (← resolveGlobalConstNoOverload id)) expected

def guardBranch (fn : Lean.Name) (e : Lean.Expr) (holds : Bool) : TermElabM (TSyntax `tactic) := do
  let side := if holds then "onTrue" else "onFalse"
  let beta := mkIdent (.mkSimple ("h" ++ side ++ "Beta"))
  let decision ← if holds then `(tactic| simp only [hle, decide_true, Bool.cond_true] at hp guardEq)
    else `(tactic| simp only [hle, decide_false, Bool.cond_false] at hp guardEq)
  let tail ← if e.isAppOf ``Nat.succ then do
      let (lt, _) ← fuelLemma fn "_eq_of_lt"
      `(tactic| (
        change FEq _ _ (.natLit C.Nat ((a + 1) % b)) (FExpr.nat C.Nat)
        rw [$lt (Nat.lt_of_not_le hle)]
        exact branch))
    else if e.isAppOf (fn.appendAfter "Core") then
      `(tactic| exact FEq.trans branch (hr.eq hF hE (a + 1) b))
    else throwError "unsupported guarded branch in {fn}"
  `(tactic| (
    $decision:tactic
    apply_schema branch := $beta using ha₁, hb, hp
    refine FEq.trans guardEq ?_
    $tail:tactic))

def guardProof (fn : Lean.Name) (rhs₀ x y : Lean.Expr) : TermElabM Term := do
  let yes ← guardBranch fn x true
  let no ← guardBranch fn y false
  let congr := mkIdent (.mkSimple ("h" ++ fn.getString! ++ "Congr"))
  let result ← transChain #[← `(conversion), ← `(reduction)] (← litProof rhs₀)
  `(fun _ _ hF hE a b => by
    have hn := hr.natSpec
    have hb := FEq.natLit hF hn b
    cases a with
    | zero =>
      apply_schema conversion := $congr using (FEq.zeroLit hF hn).symm, hb
      apply_schema reduction := hzeroUnfold using hb
      exact $result
    | succ a =>
      have ha := FEq.succLit hF hn a
      have ha₁ := FEq.natLit hF hn (a + 1)
      apply_schema conversion := $congr using ha.symm, hb
      apply_schema reduction := hsuccUnfold using FEq.natLit hF hn a, hb
      apply_schema normalize := hditeCongr using ha, hb
      apply_schema ht := honTrueType using ha₁, hb
      apply_schema he := honFalseType using ha₁, hb
      have ⟨p, hp, guardEq⟩ := hd b (a + 1) hF hE ht he
      refine FEq.trans conversion (FEq.trans reduction (FEq.trans normalize ?_))
      by_cases hle : b ≤ a + 1
      · $yes:tactic
      · $no:tactic)

end Metalean.Checker.UnsafeFast.Simulation
