/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Simulate

public meta section

namespace Metalean.Checker.Fast.Simulation

open Lean Elab Term

set_option hygiene false

abbrev Checks := Array (Name × Term)

def checked (checks : Checks) (result : Term) : TermElabM Term := do
  checks.foldrM (init := result) fun (name, value) body => do
    let s := mkIdent (name.appendAfter "Schema")
    let h := mkIdent name
    if let `(Schema.mk $_ $_ $_ $_) := value then
      `(do
        let $s : Schema := $value
        let ⟨$h⟩ ← Schema.check F hints $s
        ($body))
    else
      `(do
        let ⟨$h⟩ ← Schema.check F hints $value
        ($body))

def rule (ctx : Array Term) (ty lhs : Term) (rhs : Option Term := none) : TermElabM Term :=
  `(Schema.mk #[$ctx,*] $ty $lhs $(rhs.getD lhs))

def free (i : Nat) : TermElabM Term := `(FExpr.fvar $(quote i))

def equations (fn : Name) : TermElabM (Array Name) := do
  let some eqns ← Meta.getEqnsFor? fn | throwError "missing equations for {fn}"
  return eqns

partial def literal (fn : Name) (p : Term) (vars : Array Term) (pattern : Bool)
    (e : Lean.Expr) : TermElabM Term := do
  if let .bvar i := e then
    let some x := vars.reverse[i]? | throwError "unexpected variable {i}"
    return x
  if e.isConstOf ``Nat.zero || (pattern && e.nat? == some 0) then return ← `(FExpr.zero $p)
  if let some i := e.nat? then return ← `(FExpr.natLit $p $(quote i))
  if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then
    return ← `(FExpr.boolLit bool $(mkIdent e.constName!))
  let op := operation e
  let args := e.getAppArgs
  let some b := args.back? | throwError "unsupported literal expression: {e}"
  let y ← literal fn p vars pattern b
  if op == ``Nat.succ then return ← `(FExpr.succ $p $y)
  if op == ``Nat.pred then return ← `(FExpr.Nat.pred pred $y)
  let some a := args.pop.back? | throwError "expected a binary application: {e}"
  let x ← literal fn p vars pattern a
  let pos ← if op == fn then `(pos) else `(($(mkIdent (.mkSimple op.getString!))).pos)
  `(FExpr.op₂ $pos $x $y)

def literalChecks (fn : Name) (p ty : Term) (names : Array Name) : TermElabM Checks := do
  let eqns ← equations fn
  unless eqns.size == names.size do throwError "unexpected equations for {fn}"
  (names.zip eqns).mapM fun (name, eqn) => do
    let (lhs, rhs) ← equation eqn
    let n := (← getConstInfo eqn).type.getForallArity
    let vars ← (Array.range n).mapM free
    let l ← literal fn p vars true lhs
    let r ← literal fn p vars (fn == ``Nat.pred) rhs
    return (name, ← rule (Array.replicate n (← `(FExpr.nat $p))) ty l r)

def verifyNat (id : Ident) (fn op dep : Name) (p : Term) : TermElabM Term := do
  let ty ← `(FExpr.nat $p)
  let mut checks := #[]
  let mut proof ← `(tactic| simulate_nat $id)
  if op == ``Nat.pred then
    checks ← literalChecks op p ty #[`hpredBase, `hpredStep]
    checks := checks.push (`hpredCongr, ← rule #[ty] ty (← `(FExpr.Nat.pred pred (.fvar 0))))
    proof ← `(tactic| (
      have hpred {x : FExpr} (a : Nat) :
          FEq E x (.natLit $p a) (FExpr.nat $p) →
          FEq E (FExpr.Nat.pred pred x) (.natLit $p (Nat.pred a)) (FExpr.nat $p) := by
        simulate_cases Nat.pred [hpredBase, hpredStep]
      $proof:tactic))
  checks := checks ++ (← literalChecks fn p ty #[`hbase, `hstep])
  checks := checks.push (`hopCongr, ← `(LiteralRec.opCongr $p pos))
  if op == ``Nat.succ then
    checks := checks.push (`hsuccCongr, ← `(LiteralRec.succCongr $p))
  else if op != ``Nat.pred then
    let .str _ key := dep | throwError "expected a named operation: {dep}"
    let d := mkIdent (.mkSimple key)
    let hd := mkIdent (.mkSimple ("h" ++ key))
    if op != fn then
      checks := checks.push (hd.getId.appendAfter "Congr", ← `(LiteralRec.opCongr $p ($d).pos))
    proof ← `(tactic| (have $hd := ($d).spec; $proof:tactic))
  checked checks (← `(pure ⟨$p, pos, NatOpSpec.ofFEq hn hop fun _ E hF hE a c => by $proof:tactic⟩))

def verifyBool (id : Ident) (fn : Name) (p : Term) : TermElabM Term := do
  let names := (Array.range (← equations fn).size).map fun i => Name.mkSimple s!"heqn{i}"
  let checks ← literalChecks fn p (← `(FExpr.bool bool)) names
  let fields := names.map mkIdent
  checked (checks.push (`hopCongr, ← `(LiteralRec.boolOpCongr $p bool pos)))
    (← `(pure ⟨$p, bool, pos, BoolOpSpec.ofFEq hn hbool hop fun _ _ hF hE a c => by
      simulate_cases $id [$fields,*]⟩))

elab "literal_verifiers " ids:ident,* : command => do
  for id in ids.getElems do
    let cmd ← Command.liftTermElabM do
      let fn ← resolveGlobalConstNoOverload id
      let name := mkIdent (.mkSimple ("verify" ++ fn.getString!.capitalize))
      let ty := (← getConstInfo fn).type.getForallBody
      if ty.isConstOf ``Bool then
        let body ← verifyBool id fn (← `(p))
        return ← `(def $name:ident (t : Table) (pos : Nat) : EIO Failure (BoolOp F $id) := do
          let ⟨p, hn⟩ ← natSpec F t
          let bool ← t.ind ``Bool
          let ⟨hbool⟩ ← inductiveSig F Bool.sig bool
          let ⟨hop⟩ ← constDef F pos
          ($body))
      let some #[_, step] ← Meta.getEqnsFor? fn | throwError "expected structural recursion for {fn}"
      let (_, rhs) ← equation step
      let op := operation rhs
      let dep := if op == fn then operation rhs.getAppArgs[0]! else op
      let generate := verifyNat id fn op dep
      if op == ``Nat.pred || op == ``Nat.succ then
        let body ← generate (← `(p))
        let body ← if op == ``Nat.pred then `(do
            let pred ← t.const ``Nat.pred
            ($body))
          else pure body
        return ← `(def $name:ident (t : Table) (pos : Nat) : EIO Failure (NatOp F $id) := do
          let ⟨p, hn⟩ ← natSpec F t
          let ⟨hop⟩ ← constDef F pos
          ($body))
      let d := mkIdent (.mkSimple dep.getString!)
      let p ← `(($d).nat)
      let body ← generate p
      `(def $name:ident (pos : Nat) ($d : NatOp F $(mkIdent dep)) : EIO Failure (NatOp F $id) := do
        let ⟨hn⟩ ← natAt F $p
        let ⟨hop⟩ ← constDef F pos
        ($body))
    Command.elabCommand cmd

macro "bitwise_verifier " id:ident c:ident op:ident ppSpace f:term:max fl:ident : command =>
  `(@[no_expose] def $id:ident (C : $c) (hints : PArray Export.Hints) (hd : Decide.DecEqNat F C)
        (hdb : Decide.DecEqBool F C) (hde : Decide.DecideEqNat F C) (pos : Nat)
        (beq : BoolOp F Nat.beq) (mod : NatOp F Nat.mod) (div : NatOp F Nat.div)
        (add : NatOp F Nat.add) :
        EIO Failure (NatOp F $op) :=
      verify F C hints $f $fl hd hdb hde pos beq mod div add)

def branchChecks (side : String) (ctx : Array Term) (ty prop value : Term) :
    TermElabM Checks := do
  let lam ← `(FExpr.lam $prop $value)
  let app ← `(FExpr.app $lam $(← free ctx.size))
  return #[
    (.mkSimple (side ++ "Type"), ← rule ctx (← `(FExpr.forallE $prop $ty)) lam),
    (.mkSimple (side ++ "Beta"), ← rule (ctx.push prop) ty app value)]

elab "verify_guard% " id:ident : term <= expected => do
  let fn ← resolveGlobalConstNoOverload id
  let #[base, step] ← equations fn | throwError "expected two equations for {fn}"
  let (l, r) ← equation base
  let (lhs, rhs) ← equation step
  let #[pat, arg] := lhs.getAppArgs | throwError "expected a binary operation"
  let #[_, cond, _, yes, no] := rhs.getAppArgs | throwError "expected a conditional"
  unless rhs.isAppOf ``ite && cond.isAppOf ``LE.le && cond.appArg! == pat &&
      cond.appFn!.appArg! == arg do throwError "expected a comparison against the successor"
  let p ← `(C.Nat)
  let ty ← `(FExpr.nat $p)
  let x ← free 0
  let y ← free 1
  let branch (v : Term) (e : Lean.Expr) : TermElabM Term := do
    if e == pat then return v
    if e.isAppOf (fn.appendAfter "Core") && e.getAppArgs == #[pat, arg] then
      return ← `($(mkIdent (`FExpr ++ fn.appendAfter "Core")) C $v $y)
    throwError "unsupported branch: {e}"
  let guardTerm (v : Term) : TermElabM Term := do
    let prop ← `(FExpr.Nat.le C $y $v)
    `(FExpr.dite C $ty $prop (FExpr.Nat.decLe C $y $v)
      (.lam $prop $(← branch v yes)) (.lam (FExpr.Not C $prop) $(← branch v no)))
  let prop ← `(FExpr.Nat.le C $y $x)
  let ctx := #[ty, ty]
  let checks := #[
    (.mkSimple ("h" ++ fn.getString! ++ "Congr"), ← rule ctx ty (← `(FExpr.op₂ pos $x $y))),
    (`hzeroUnfold, ← rule #[ty] ty (← literal fn p #[x] true l) (← literal fn p #[x] true r)),
    (`hsuccUnfold, ← rule ctx ty (← literal fn p #[y, x] true lhs)
      (← guardTerm (← `(FExpr.succ $p $x)))),
    (`hditeCongr, ← rule ctx ty (← guardTerm x))]
  let branches ← #[("honTrue", prop, yes), ("honFalse", ← `(FExpr.Not C $prop), no)].mapM
    fun (side, t, e) => do branchChecks side ctx ty t (← branch x e)
  let checks := checks ++ (branches.map (·[0]!)) ++ (branches.map (·[1]!))
  let body ← checked checks (← `(pure ⟨C.Nat, pos,
    NatOpSpec.ofFEq (f := HMod.hMod) hr.natSpec hop fun _ _ hF hE a b => by
      simulate_guard $id⟩))
  elabTerm body expected

abbrev Ref := Nat → TermElabM Term

def bound (i : Nat) : Ref := fun d => `(FExpr.bvar $(quote (i + d)))

def decideEq (x y : Term) : TermElabM Term :=
  `(FExpr.Decidable.decide C (FExpr.Eq C (FExpr.nat C.Nat) $x $y)
    (FExpr.instDecidableEqNat C $x $y))

structure FixBody where
  fn : Name
  rhs : Lean.Expr
  call : Lean.Expr
  param : Bool

partial def recursiveCall (fn : Name) (e : Lean.Expr) : TermElabM Lean.Expr := do
  if let .letE _ _ v b _ := e then return ← recursiveCall fn (b.instantiate1 v)
  if e.isAppOf fn then return e
  if e.isAppOf ``ite then return ← recursiveCall fn e.appArg!
  let some call := e.find? (·.isAppOf fn) | throwError "missing recursive call: {e}"
  return call

def FixBody.decrease (b : FixBody) (x y h : Term) : TermElabM Term := do
  match operation b.call.appFn!.appArg! with
  | ``Nat.mod => `(FExpr.Nat.mod_lt C $y $x (FExpr.Nat.zero_lt_of_ne_zero C $x $h))
  | ``Nat.div => `(FExpr.Nat.bitwise_rec_lemma C $x $h)
  | _ => throwError "unsupported recursive argument: {b.call}"

def FixBody.next (b : FixBody) (x y : Term) : TermElabM Term := do
  let arg := literal b.fn (← `(C.Nat)) #[x, y] false
  `(NatFix.pair C $(← arg b.call.appFn!.appArg!) $(← arg b.call.appArg!))

structure Scope where
  x : Ref
  y : Ref
  recFn : Ref
  proof : Ref
  param : Option Term

partial def FixBody.encode (b : FixBody) (s : Scope) (d : Nat) (e : Lean.Expr) :
    TermElabM Term := do
  if let .letE _ _ v body _ := e then return ← b.encode s d (body.instantiate1 v)
  let x ← s.x d
  let y ← s.y d
  let visit := b.encode s d
  if e.isAppOf b.fn then
    unless e == b.call do throwError "inconsistent recursive arguments: {e}"
    let h ← b.decrease x y (← s.proof d)
    return ← `(FExpr.appList $(← s.recFn d) [$(← b.next x y), $h])
  if e.isAppOf ``ite then
    let #[_, p, _, t, f] := e.getAppArgs | throwError "expected a conditional"
    let some (ty, a, c) := p.eq? | throwError "expected equality: {p}"
    let u ← b.encode s (d + 1) t
    let v ← b.encode s (d + 1) f
    if ty.isConstOf ``Bool then return ← `(NatFix.ifTrue C $(← visit a) $u $v)
    let m ← visit a
    let n ← visit c
    return ← `(NatFix.cdite C (FExpr.Eq C (FExpr.nat C.Nat) $m $n)
      (FExpr.instDecidableEqNat C $m $n) $u $v)
  if e.getAppFn.isBVar && e.isApp then
    let some f := s.param | throwError "missing function parameter"
    return ← `(FExpr.appList $f [$(← visit e.appFn!.appArg!), $(← visit e.appArg!)])
  if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then
    return ← `(FExpr.boolLit C.Bool $(mkIdent e.constName!))
  if e.isAppOf ``Decidable.decide then
    let some (_, a, c) := e.appFn!.appArg!.eq? | throwError "expected decidable equality"
    return ← decideEq (← visit a) (← visit c)
  if operation e == ``Nat.add then
    return ← `(FExpr.op₂ add.pos $(← visit e.appFn!.appArg!) $(← visit e.appArg!))
  literal b.fn (← `(C.Nat)) #[x, y] false e

def FixBody.lam (b : FixBody) (param : Option Term) : TermElabM Term := do
  let s : Scope := ⟨bound 2, bound 1, bound 0, fun d => bound 0 (d - 1), param⟩
  let body ← b.encode s 0 b.rhs
  `(FExpr.lam (FExpr.nat C.Nat) (.lam (FExpr.nat C.Nat)
    (.lam (NatFix.recTy C (NatFix.pair C (.bvar 2) (.bvar 1))) $body)))

def FixBody.checks (b : FixBody) (ctx : Array Term) (param : Option Term) :
    TermElabM Checks := do
  let ty ← `(FExpr.nat C.Nat)
  let x ← free ctx.size
  let y ← free (ctx.size + 1)
  let r ← free (ctx.size + 2)
  let s : Scope := ⟨fun _ => pure x, fun _ => pure y, fun _ => pure r,
    fun d => bound 0 (d - 1), param⟩
  let ctx := ctx ++ #[ty, ty, ← `(NatFix.recTy C (NatFix.pair C $x $y))]
  let app ← `(NatFix.app₃ $(← b.lam param) $x $y $r)
  let body ← b.encode s 0 b.rhs
  let neg (v : Term) := `(FExpr.Not C (FExpr.Eq C $ty $v (.natLit C.Nat 0)))
  let prop ← neg x
  let lam ← `(FExpr.lam $prop $(← b.encode s 1 b.rhs.appArg!))
  let h ← free ctx.size
  let value ← b.encode {s with proof := fun _ => pure h} 0 b.rhs.appArg!
  let m ← free 0
  let n ← free 1
  let lt ← `(NatFix.lt C (NatFix.μ C $(← b.next m n)) (NatFix.μ C (NatFix.pair C $m $n)))
  return #[
    (`hbodyBeta, ← rule ctx ty app body),
    (`honFalseType, ← rule ctx (← `(FExpr.forallE $prop $ty)) lam),
    (`honFalseBeta, ← rule (ctx.push prop) ty (← `(FExpr.app $lam $h)) value),
    (`hrecLemmaType, ← rule #[ty, ty, ← neg m] lt (← b.decrease m n (← free 2)))]

def boolFunction (body : Term) : TermElabM Term := do
  let ty ← `(FExpr.bool C.Bool)
  let eval (x y : Term) := do
    let lhs ← `(FExpr.appList f [.boolLit C.Bool $x, .boolLit C.Bool $y])
    rule #[] ty lhs (← `(FExpr.boolLit C.Bool (fl $x $y)))
  let mut table := #[]
  for x in #[false, true] do
    for y in #[false, true] do
      table := table.push (Name.mkSimple s!"h{x}{y}", ← eval (quote x) (quote y))
  let eqn ← eval (← `(β)) (← `(γ))
  checked table (← `(do
    have hfEval : ∀ β γ, Schema.Spec F ($eqn)
      | false, false => hfalsefalse
      | false, true => hfalsetrue
      | true, false => htruefalse
      | true, true => htruetrue
    ($body)))

elab "verify_fix% " id:ident g:term:max : term <= expected => do
  let fn ← resolveGlobalConstNoOverload id
  let (lhs, rhs) ← withoutExporting do equation (← definingEquation fn)
  unless rhs.isAppOf ``ite do throwError "expected a zero test: {rhs}"
  let b : FixBody := ⟨fn, rhs, ← recursiveCall fn rhs, lhs.getAppNumArgs == 3⟩
  let ty ← `(FExpr.bool C.Bool)
  let arr ← `(FExpr.forallE $ty (.forallE $ty $ty))
  let param ← if b.param then some <$> free 0 else pure none
  let mut checks ← b.checks (if b.param then #[arr] else #[]) param
  let mut result ← `(pure ⟨C.Nat, pos, NatOpSpec.ofFEq hn hop fun _ _ hF hE =>
    hfix.fixEval hF hE hn hf hdb hbeq fix (by simulate_fix $id)⟩)
  if b.param then
    let nat ← `(FExpr.nat C.Nat)
    let x ← free 0
    let y ← free 1
    checks := checks ++ #[
      (`hfApp, ← rule #[arr, ty, ty] ty (← `(FExpr.appList $x [$y, .fvar 2]))),
      (`hdecideCongr, ← rule #[nat, nat] ty (← decideEq x y)),
      (`haddCongr, ← `(LiteralRec.opCongr C.Nat add.pos)),
      (`hfType, ← rule #[] arr (← `(f)))]
    result ← boolFunction result
  let actual ← if b.param then some <$> `(f) else pure none
  let lam ← b.lam actual
  let body ← checked checks result
  elabTerm (← `(do
    let ⟨fix⟩ ← NatFix.checkFix F C hints pos $g $lam
    ($body))) expected

end Metalean.Checker.Fast.Simulation
