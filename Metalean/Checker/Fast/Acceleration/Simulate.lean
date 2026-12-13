/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.LiteralRec
public meta import Lean.Elab.PreDefinition.Main

public meta section

namespace Metalean.Checker.Fast.Simulation

open Lean Meta Elab Tactic

set_option hygiene false

elab "apply_schema " c:ident " := " h:term:max " using " hs:term,* : tactic =>
  withMainContext do
    let spec ← inferType (← elabTerm h none)
    let some s := spec.getAppArgs.back? | throwError "expected a schema: {spec}"
    let name ← if s.isFVar then pure (← s.fvarId!.getDecl).userName
      else if let some n := s.getAppFn.constName? then pure n
      else throwError "expected a schema binding: {s}"
    let mut as := #[]
    let mut bs := #[]
    for arg in hs.getElems do
      let t ← instantiateMVars (← inferType (← elabTerm arg none))
      unless t.isAppOfArity ``FEq 5 do throwErrorAt arg "expected FEq: {t}"
      as := as.push (← Term.exprToSyntax t.getAppArgs[2]!)
      bs := bs.push (← Term.exprToSyntax t.getAppArgs[3]!)
    if as.isEmpty then
      evalTactic (← `(tactic| have $c := Schema.Spec.closed $h hF hE))
    else
      evalTactic (← `(tactic| schema_have $c := $h $(mkIdent name) #[$as,*] #[$bs,*] using $hs,*))

def definingEquation (fn : Name) : MetaM Name := do
  let name := fn.appendAfter "_def"
  if (← getEnv).contains name then return name
  let some #[eqn] ← getEqnsFor? fn | throwError "expected a defining equation for {fn}"
  return eqn

def equation (name : Name) : MetaM (Lean.Expr × Lean.Expr) := do
  let t := (← getConstInfo name).type
  let some (_, lhs, rhs) := t.getForallBody.eq? | throwError "expected an equation: {t}"
  return (lhs, rhs)

abbrev Code := Array (TSyntax `tactic)

def seq (ts : Code) (last : TSyntax `tactic) : TacticM (TSyntax `tactic) := do
  ts.foldrM (fun t r => `(tactic| ($t:tactic; $r:tactic))) last

def schema (field : Term) (args : Array Term) : StateT Code TacticM Term := do
  let id := mkIdent (.mkSimple s!"inst{(← get).size}")
  modify (·.push (← `(tactic| apply_schema $id := $field using $args,*)))
  return id

def transChain (hs : Array Term) (tail : Term) : TacticM Term :=
  hs.foldrM (fun h r => `(FEq.trans $h $r)) tail

def operation (e : Lean.Expr) : Name :=
  match e.getAppFn.constName? with
  | some ``HMul.hMul => ``Nat.mul
  | some ``HDiv.hDiv => ``Nat.div
  | some ``HMod.hMod => ``Nat.mod
  | some ``HAdd.hAdd => ``Nat.add
  | some n => n
  | none => .anonymous

structure Value where
  val : Term
  proof : Term

partial def emitNat (fn : Name) (vars : Array Term) (e : Lean.Expr) :
    StateT Code TacticM Value := do
  if let .bvar i := e then
    let some x := vars.reverse[i]? | throwError "unbound index {i}"
    return ⟨x, ← `(FEq.natLit hF hn $x)⟩
  if let some i := e.nat? then
    let x := Syntax.mkNumLit (toString i)
    return ⟨x, ← `(FEq.natLit hF hn $x)⟩
  let op := operation e
  let .str _ key := op | throwError "expected a named operation: {e}"
  let args := e.getAppArgs
  let some y := args.back? | throwError "unsupported constant {op}"
  if op == ``Nat.succ || op == ``Nat.pred then
    let v ← emitNat fn vars y
    if op == ``Nat.succ then
      return ⟨← `(Nat.succ $(v.val)), ← `(LiteralRec.succ_natLit hF hE hn hsuccCongr _ $(v.proof))⟩
    return ⟨← `(Nat.pred $(v.val)), ← `(hpred _ $(v.proof))⟩
  let some x := args.pop.back? | throwError "unsupported application of {op}"
  let u ← emitNat fn vars x
  let v ← emitNat fn vars y
  let val ← `($(mkIdent op) $(u.val) $(v.val))
  let h := mkIdent (.mkSimple ("h" ++ key))
  let proof ← if op == fn then `(ih $(u.val)) else
    `(FEq.natOp hF hE hn $h $(u.val) $(v.val))
  if (x.isBVar || x.nat?.isSome) && (y.isBVar || y.nat?.isSome) then return ⟨val, proof⟩
  let congr := mkIdent (.mkSimple ("h" ++ (if op == fn then "op" else key) ++ "Congr"))
  let c ← schema congr #[u.proof, v.proof]
  return ⟨val, ← `(FEq.trans $c $proof)⟩

def natBranch (fn eqn : Name) (step : Bool) : TacticM (TSyntax `tactic) := do
  let vars ← if step then pure #[← `(a), ← `(c)] else pure #[← `(a)]
  let (_, rhs) ← equation eqn
  let (v, ts) ← (emitNat fn vars rhs).run #[]
  let rule ← if step then `(hstep) else `(hbase)
  let hs ← vars.mapM fun x => `(FEq.natLit hF hn $x)
  let t ← `(tactic| apply_schema eqnProof := $rule using $hs,*)
  seq (#[t] ++ ts) (← `(tactic| exact FEq.trans eqnProof $(v.proof)))

elab "simulate_nat " id:ident : tactic => withMainContext do
  let fn ← resolveGlobalConstNoOverload id
  let some #[base, step] ← getEqnsFor? fn | throwError "expected two equations for {fn}"
  let t₁ ← natBranch fn base false
  let t₂ ← natBranch fn step true
  evalTactic (← `(tactic| (
    refine LiteralRec.natOp hF hE hn hopCongr (fun a => ?_) (fun c ih a => ?_) a c
    · $t₁:tactic
    · $t₂:tactic)))

def constructorArg (x : Term) (e : Lean.Expr) : TacticM Value := do
  if e.isBVar then return ⟨x, ← `(FEq.natLit hF hn $x)⟩
  if e.isAppOf ``Nat.succ then return ⟨← `($x + 1), ← `((FEq.succLit hF hn $x).symm)⟩
  if e.isConstOf ``Nat.zero || e.nat? == some 0 then return ⟨← `(0), ← `((FEq.zeroLit hF hn).symm)⟩
  throwError "unsupported pattern {e}"

def constructorBranch (fn eqn field : Name) : TacticM (TSyntax `tactic) := do
  let (lhs, rhs) ← equation eqn
  let rule := mkIdent field
  let unary := lhs.getAppNumArgs == 1
  let vars ← if unary then pure #[← `(a)] else pure #[← `(a), ← `(c)]
  let mut hs := #[]
  let mut args := #[]
  for (e, x) in lhs.getAppArgs.zip vars do
    args := args.push (← constructorArg x e)
    if e.isBVar || e.isAppOf ``Nat.succ then hs := hs.push (← `(FEq.natLit hF hn $x))
  let some u := args[0]? | throwError "missing argument of {fn}"
  let start ← if unary then
      `(tactic| apply_schema conversion := hpredCongr using FEq.trans hx $(u.proof))
    else do
      let some v := args[1]? | throwError "missing argument of {fn}"
      `(tactic| have conversion := LiteralRec.boolOp_congr hF hE hopCongr
        $(u.val) $(v.val) $(u.proof) $(v.proof))
  let tail ← if rhs.isAppOf fn then `(FEq.trans reduction (ih c))
    else if rhs.nat? == some 0 then `(FEq.trans reduction (FEq.zeroLit hF hn))
    else `(reduction)
  `(tactic| (
    $start:tactic
    apply_schema reduction := $rule using $hs,*
    exact FEq.trans conversion $tail))

elab "simulate_cases " id:ident " [" fields:ident,* "]" : tactic => withMainContext do
  let fn ← resolveGlobalConstNoOverload id
  let some eqns ← getEqnsFor? fn | throwError "missing equations for {fn}"
  unless eqns.size == fields.getElems.size do throwError "unexpected equations for {fn}"
  let branches ← (eqns.zip fields.getElems).mapM fun (eqn, field) =>
    constructorBranch fn eqn field.getId
  let split (t₁ t₂ : TSyntax `tactic) := `(tactic| (
    cases c with
    | zero => $t₁:tactic
    | succ c => $t₂:tactic))
  if let #[t₁, t₂] := branches then
    evalTactic (← `(tactic| (
      intro hx
      cases a with
      | zero => $t₁:tactic
      | succ a => $t₂:tactic)))
  else
    let (t₁, t₂) ← match branches with
      | #[t, u, v] => pure (t, ← split u v)
      | #[s, t, u, v] => pure (← split s t, ← split u v)
      | _ => throwError "unsupported patterns for {fn}"
    evalTactic (← `(tactic| (
      induction a generalizing c with
      | zero => $t₁:tactic
      | succ a ih => $t₂:tactic)))

def emitTest (e : Lean.Expr) : StateT Code TacticM Value := do
  let #[x, y] := e.getAppArgs | throwError "expected a binary boolean application"
  if x.isConst && y.isConst then
    return ⟨← `(fl $(mkIdent x.constName!) $(mkIdent y.constName!)),
      ← `(hfl $(mkIdent x.constName!) $(mkIdent y.constName!))⟩
  let mut hs := #[← `(hf)]
  let mut vs := #[]
  for t in #[x, y] do
    let #[p, _] := t.getAppArgs | throwError "expected a decision: {t}"
    let some (_, m, n) := p.eq? | throwError "expected decidable equality"
    let vars := #[← `(a), ← `(b)]
    let u ← emitNat .anonymous vars m
    let v ← emitNat .anonymous vars n
    let c ← schema (← `(hdecideCongr)) #[u.proof, v.proof]
    hs := hs.push (← `(FEq.trans $c (hde hF hE $(u.val) $(v.val))))
    vs := vs.push (← `($(u.val) == $(v.val)))
  let d ← schema (← `(hfApp)) hs
  return ⟨← `(fl $vs*), ← `(FEq.trans $d (hfl $vs*))⟩

partial def emitFix (fn : Name) (e : Lean.Expr) : StateT Code TacticM Value := do
  if let .letE _ _ v b _ := e then return ← emitFix fn (b.instantiate1 v)
  let vars := #[← `(a), ← `(b)]
  if let #[_, p, _, x, y] := e.getAppArgs then
    if e.isAppOf ``ite then
      let some (ty, test, _) := p.eq? | throwError "expected equality"
      let u ← emitFix fn x
      let v ← emitFix fn y
      if ty.isConstOf ``Nat then
        let t ← emitNat .anonymous vars test
        return ⟨← `(if $(t.val) = 0 then $(u.val) else $(v.val)),
          ← `(hfix.ifZeroEval hF hE hn hd $(t.val) $(u.proof) $(v.proof))⟩
      let t ← emitTest test
      let id := mkIdent (.mkSimple s!"cond{(← get).size}")
      modify (·.push (← `(tactic| (
        have $id := hfix.ifTrueEval hF hE hdb $(t.proof) $(u.proof) $(v.proof)
        rw [Bool.cond_eq_ite] at $id:ident))))
      return ⟨← `(if $(t.val) then $(u.val) else $(v.val)), id⟩
  if e.isAppOf fn then
    let args := e.getAppArgs
    let some x := args.pop.back? | throwError "expected a binary recursive call: {e}"
    let some y := args.back? | throwError "expected a binary recursive call: {e}"
    let u ← emitNat .anonymous vars x
    let v ← emitNat .anonymous vars y
    let pair ← schema (← `(hfix.pairCongr)) #[u.proof, v.proof]
    let lt ← schema (← `(hrecLemmaType)) #[← `(ha), ← `(hb), ← `(hp)]
    let decrease ← match operation x with
      | ``Nat.mod => `(Nat.mod_lt _ (Nat.pos_of_ne_zero ha₀))
      | ``Nat.div => `(Nat.div_lt_self (Nat.pos_of_ne_zero ha₀) (by decide))
      | _ => throwError "unsupported decreasing argument for {fn}"
    let op ← if args.size == 3 then `($(mkIdent fn) fl) else `($(mkIdent fn))
    return ⟨← `($op $(u.val) $(v.val)), ← `(hrec $decrease $pair $lt)⟩
  if operation e == ``Nat.add then
    let #[_, _, _, _, x, y] := e.getAppArgs | throwError "expected a sum: {e}"
    let u ← emitFix fn x
    let v ← if x == y then pure u else emitFix fn y
    let c ← schema (← `(haddCongr)) #[u.proof, v.proof]
    return ⟨← `($(u.val) + $(v.val)),
      ← `(FEq.trans $c (FEq.natOp hF hE hn hadd $(u.val) $(v.val)))⟩
  emitNat .anonymous vars e

elab "simulate_fix " id:ident : tactic => withMainContext do
  let fn ← resolveGlobalConstNoOverload id
  let eqn ← definingEquation fn
  let (lhs, rhs) ← equation eqn
  let #[_, _, _, x, y] := rhs.getAppArgs | throwError "expected a conditional: {rhs}"
  let mut args := #[]
  let mut ts := #[]
  if lhs.getAppNumArgs == 3 then
    ts := ts.push (← `(tactic| have hf := Schema.Spec.closed hfType hF hE))
    ts := ts.push (← `(tactic| have hfl (β γ : Bool) := Schema.Spec.closed (hfEval β γ) hF hE))
    args := args.push (← `(hf))
  args := args ++ #[← `(ha), ← `(hb), ← `(hr)]
  let (u, start) ← (emitFix fn x).run ts
  let (v, rest) ← (emitFix fn y).run #[]
  let chain := #[← `(c₁), ← `(c₂), ← `(c₃)]
  let finish ← seq rest (← `(tactic| exact $(← transChain chain v.proof)))
  let main ← seq start (← `(tactic| (
    apply_schema c₁ := hbodyBeta using $args,*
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
  evalTactic (← `(tactic| (
    intro a b R hr hrec
    have ha := FEq.natLit hF hn a
    have hb := FEq.natLit hF hn b
    $main:tactic)))

def litProof (rhs : Lean.Expr) : TacticM Term := do
  if rhs.nat? == some 0 then return ← `(FEq.zeroLit hF hn)
  if operation rhs == ``Nat.add then return ← `(FEq.succLit hF hn _)
  `(FEq.natLit hF hn _)

def fuelLemma (fn : Name) (suffix : String) : TacticM (Ident × Lean.Expr) := do
  let n := fn.appendAfter suffix
  let (_, rhs) ← equation n
  return (mkIdent n, rhs)

elab "simulate_fuel " id:ident : tactic => withMainContext do
  let fn ← resolveGlobalConstNoOverload id
  let (step, rhs) ← fuelLemma fn ("_eq_sub_" ++ fn.getString!)
  let (zero, rhs₀) ← fuelLemma fn "_zero"
  let (lt, rhs₁) ← fuelLemma fn "_eq_of_lt"
  let rule ← if (← getConstInfo step.getId).type.getForallArity == 4 then
      `($step hb hba)
    else `($step hba)
  evalTactic (← `(tactic| (
    constructor
    · intro _ _ hF hn a b hb hba
      rw [($rule)]
      exact $(← litProof rhs)
    · intro _ _ hF hn a b h
      rcases h with rfl | h
      · rw [($zero)]
        exact $(← litProof rhs₀)
      · rw [$lt h]
        exact $(← litProof rhs₁))))

def guardBranch (fn : Name) (e : Lean.Expr) (holds : Bool) : TacticM (TSyntax `tactic) := do
  let side := if holds then "onTrue" else "onFalse"
  let beta := mkIdent (.mkSimple ("h" ++ side ++ "Beta"))
  let decision ← if holds then `(tactic| simp only [hle, decide_true, Bool.cond_true] at hp guardEq)
    else `(tactic| simp only [hle, decide_false, Bool.cond_false] at hp guardEq)
  let tail ← if e.isAppOf ``Nat.succ then do
      let (lt, _) ← fuelLemma fn "_eq_of_lt"
      `(tactic| (rw [$lt (Nat.lt_of_not_le hle)]; exact branch))
    else if e.isAppOf (fn.appendAfter "Core") then
      `(tactic| exact FEq.trans branch (hr.eq hF hE (a + 1) b))
    else throwError "unsupported guarded branch in {fn}"
  `(tactic| (
    $decision:tactic
    apply_schema branch := $beta using ha₁, hb, hp
    refine FEq.trans guardEq ?_
    $tail:tactic))

elab "simulate_guard " id:ident : tactic => withMainContext do
  let fn ← resolveGlobalConstNoOverload id
  let some #[base, step] ← getEqnsFor? fn | throwError "expected two equations for {fn}"
  let (_, rhs₀) ← equation base
  let (_, rhs) ← equation step
  let #[_, _, _, x, y] := rhs.getAppArgs | throwError "expected a guarded step"
  let yes ← guardBranch fn x true
  let no ← guardBranch fn y false
  let congr := mkIdent (.mkSimple ("h" ++ fn.getString! ++ "Congr"))
  let result ← transChain #[← `(conversion), ← `(reduction)] (← litProof rhs₀)
  evalTactic (← `(tactic| (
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
      · $no:tactic)))

end Metalean.Checker.Fast.Simulation
