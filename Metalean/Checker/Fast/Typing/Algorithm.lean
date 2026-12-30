/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Conversion.Algorithm

@[expose] public section

namespace Metalean.Checker.Fast

variable (F : @& FEnv)

def sortLevel (e : ExprId) : CheckM LevelId := do
  let .sort l ← node e | failure
  return l

section

variable (whnf : ExprId → CheckM ExprId) (inferOpen : FCtx → ExprId → Bool → CheckM ExprId)
  (inferSortedLevel : ExprId → Bool → CheckM LevelId)
  (checkAgainst : FCtx → ExprId → ExprId → CheckM Unit)
  (isDefEq : ExprId → ExprId → Mode → CheckM Bool)

@[inline] def checkPayload (name : Lean.Name) (ι : IndSig) (ctor ofNat : Lean.Name) :
    CheckM (ExprId × ExprId) := do
  let p ← F.inductiveOf name ι #[ctor]
  let u ← intern (.const p #[])
  let q ← F.lookup ofNat
  let .def .. := (← F.get? q).entry | failure
  let t ← intern (.const (← F.nat) #[])
  checkAgainst #[] (← intern (.const q #[])) (← intern (.forallE t u))
  let l ← F.inductiveOf ``List List.sig #[``List.nil, ``List.cons]
  let ls := #[← level .zero]
  let ts ← apps (← intern (.const l ls)) #[u]
  discard (inferSortedLevel ts true)
  checkAgainst #[] (← apps (← mkConst F ``List.nil ls) #[u]) ts
  let xs ← fresh ts
  checkAgainst #[] (← apps (← mkConst F ``List.cons ls) #[u, ← fresh u, xs]) ts
  return (u, xs)

@[inline] def Inferred.checkedAs (same : FCtx → Bool) (t : ExprId) : Inferred → Bool
  | .entry G u true | .against G u => t == u && same G
  | _ => false

@[inline] def inferApp (G : FCtx) (t : ExprId) (xs : Array ExprId) (check : Bool) :
    CheckM ExprId :=
  go t #[] xs.size
where
  @[specialize] go (t : ExprId) (args : Array ExprId) : Nat → CheckM ExprId
    | 0 => instMany args t
    | k + 1 => do
      let a ← xs[xs.size - (k + 1)]?
      let mut t := t
      let mut args := args
      unless (← node t) matches .forallE .. do
        t ← whnf (← instMany args t)
        args := #[]
      let .forallE u b ← node t | failure
      let d ← info b
      let dep := d.looseMask &&& (((1 : UInt64) <<< 63) ||| 1) != 0
      let x ← if dep then instMany G a else pure a
      if check then
        let u ← instMany args u
        if dep || G.isEmpty then
          unless (← memo x).type.checkedAs Array.isEmpty u do checkAgainst #[] x u
        else checkAgainst G a u
      if d.loose == 0 then return ← go b #[] k
      go b (args.push x) k

@[inline] def inferCall (c : FConst) (ls : Array LevelId) (xs : Array ExprId) (check : Bool) :
    CheckM ExprId :=
  go c.type (Array.emptyWithCapacity xs.size) xs.size
where
  @[specialize] go (t : Export.ExprRef) (args : Array ExprId) : Nat → CheckM ExprId
    | 0 => translateClosed F c.levelParams ls args t
    | k + 1 => do
      let a ← xs[args.size]?
      let .forallE u b := (← F.source.view t).val | do
        let u ← translateClosed F c.levelParams ls args t
        return ← inferApp whnf checkAgainst #[] u (xs.extract args.size xs.size) check
      if check then
        let u ← translateClosed F c.levelParams ls args u
        unless (← memo a).type.checkedAs Array.isEmpty u do checkAgainst #[] a u
      go b (args.push a) k

@[inline] def visit.const (p : Nat) (ls : Array LevelId) : CheckM ExprId := do
  let c ← F.get? p
  guard (ls.size == c.nlevels)
  translateClosed F c.levelParams ls #[] c.type

@[inline] def visit.app (G : FCtx) (f : ExprId) (xs : Array ExprId) (check : Bool) :
    CheckM ExprId := do
  if let .const p ls ← node f then
    if (← memo f).type matches .empty then
      let c ← F.get? p
      guard (ls.size == c.nlevels)
      let xs ← if G.isEmpty then pure xs else xs.mapM (instMany G ·)
      return ← inferCall F whnf checkAgainst c ls xs check
  let t ← inferOpen G f check
  inferApp whnf checkAgainst G t xs check

@[inline] def visit.proj (G : FCtx) (p i : Nat) (a : ExprId) (check : Bool) : CheckM ExprId := do
  let t ← whnf (← inferOpen G a check)
  projType F p i (← instMany G a) t

@[inline] def visit.forallE (G : FCtx) (e t b : ExprId) (check : Bool) : CheckM ExprId := do
  let t ← instMany G t
  let i ← inferSortedLevel t check
  let v ← inferOpen (G.push (← enter G e t)) b check
  let j ← sortLevel (← whnf v)
  let k ← if (← readLevel j).alwaysZero then level .zero
    else if (← readLevel i).alwaysZero || i == j then pure j
    else level (.imax i j)
  intern (.sort k)

@[inline] def visit.lam (G : FCtx) (e t b : ExprId) (check : Bool) : CheckM ExprId := do
  let t ← instMany G t
  if check then discard (inferSortedLevel t true)
  let x ← enter G e t
  let v ← inferOpen (G.push x) b check
  intern (.forallE t (← closeFVars #[x] v))

@[inline] def visit.letE (G : FCtx) (t v b : ExprId) (check : Bool) : CheckM ExprId := do
  let v ← instMany G v
  if check then
    let t ← instMany G t
    discard (inferSortedLevel t true)
    checkAgainst #[] v t
  inferOpen (G.push v) b check

@[inline] def visit.strLit : CheckM ExprId := do
  let (_, xs) ← checkPayload F inferSortedLevel checkAgainst
    ``Char Char.sig ``Char.mk ``Char.ofNat
  let p ← F.lookup ``String.ofList
  let .def .. := (← F.get? p).entry | failure
  let t ← mkConst F ``String
  discard (inferSortedLevel t true)
  checkAgainst #[] (← apps (← intern (.const p #[])) #[xs]) t
  return t

@[inline] def visit.byteArrayLit : CheckM ExprId := do
  let (u, xs) ← checkPayload F inferSortedLevel checkAgainst
    ``UInt8 .singleField ``UInt8.ofBitVec ``UInt8.ofNat
  discard (F.inductiveOf ``Array Array.sig #[``Array.mk])
  discard (F.inductiveOf ``ByteArray .singleField #[``ByteArray.mk])
  let v ← apps (← mkConst F ``Array.mk #[← level .zero]) #[u, xs]
  let t ← mkConst F ``ByteArray
  checkAgainst #[] (← apps (← mkConst F ``ByteArray.mk) #[v]) t
  return t

@[specialize] def visit (G : FCtx) (e : ExprId) (check : Bool) : CheckM ExprId := do
  match ← node e with
  | .bvar i => inferOpen #[] (← G.bound i) false
  | .fvar _ t => return t
  | .sort i => intern (.sort (← level (.succ i)))
  | .const p ls => visit.const F p ls
  | .app f xs => visit.app F whnf inferOpen checkAgainst G f xs check
  | .proj p i a => visit.proj F whnf inferOpen G p i a check
  | .forallE t b => visit.forallE whnf inferOpen inferSortedLevel G e t b check
  | .lam t b => visit.lam inferOpen inferSortedLevel G e t b check
  | .letE t v b => visit.letE inferOpen inferSortedLevel checkAgainst G t v b check
  | .natLit _ => intern (.const (← F.nat) #[])
  | .strLit _ => visit.strLit F inferSortedLevel checkAgainst
  | .byteArrayLit _ => visit.byteArrayLit F inferSortedLevel checkAgainst

@[inline] def checkAgainst.lam (G : FCtx) (e t u b : ExprId) : CheckM Unit := do
  let .forallE v w ← node (← whnf t) | failure
  let u ← instMany G u
  if u != v then
    discard (inferSortedLevel u true)
    guard (← isDefEq u v .types)
  let x ← enter G e u (some t)
  checkAgainst (G.push x) b (← instMany #[x] w)

@[inline] def checkAgainst.letE (G : FCtx) (t u a b : ExprId) : CheckM Unit := do
  let u ← instMany G u
  discard (inferSortedLevel u true)
  let a ← instMany G a
  checkAgainst #[] a u
  checkAgainst (G.push a) b t

@[inline] def checkAgainst.step (G : FCtx) (e t : ExprId) : CheckM Unit := do
  if G.isEmpty then
    if let .entry xs u true := (← memo e).type then
      if xs.isEmpty then
        if u != t then guard (← isDefEq u t .types)
        return
  let n ← node e
  unless n matches .lam .. | .letE .. do
    let u ← inferOpen G e true
    if u != t then guard (← isDefEq u t .types)
    return
  let d ← info e
  if (← memo e).type.checkedAs (FCtx.matchesMask · G 0 d.looseMask) t then return
  let G := if d.loose == 0 then #[] else G
  match n with
  | .lam u b => Fast.checkAgainst.lam whnf inferSortedLevel checkAgainst isDefEq G e t u b
  | .letE u a b => Fast.checkAgainst.letE inferSortedLevel checkAgainst G t u a b
  | _ => failure
  modifyMemo e () fun m => { m with type := .against G t }

end

section

open Lean.Order

variable {γ : Type} [Lean.Order.PartialOrder γ] (whnf : γ → ExprId → CheckM ExprId)
  (inferOpen : γ → FCtx → ExprId → Bool → CheckM ExprId)
  (sorted : γ → ExprId → Bool → CheckM LevelId)
  (check : γ → FCtx → ExprId → ExprId → CheckM Unit)
  (equal : γ → ExprId → ExprId → Mode → CheckM Bool)

@[partial_fixpoint_monotone] theorem monotone_checkPayload (name : Lean.Name) (ι : IndSig)
    (ctor ofNat : Lean.Name) (hs : monotone sorted) (hc : monotone check) :
    monotone fun x => checkPayload F (sorted x) (check x) name ι ctor ofNat := by
  unfold checkPayload
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

@[partial_fixpoint_monotone] theorem monotone_inferApp (G : FCtx) (t : ExprId)
    (xs : Array ExprId) (b : Bool) (hw : monotone whnf) (hc : monotone check) :
    monotone fun x => inferApp (whnf x) (check x) G t xs b := by
  suffices ∀ k t args,
      monotone fun x => inferApp.go (whnf x) (check x) G xs b t args k from this xs.size t #[]
  intro k
  induction k with
  | zero => exact fun _ _ => monotone_const _
  | succ k ih =>
    intro t args
    simp only [inferApp.go]
    repeat' monotonicity
    all_goals try apply ih
    repeat' apply monotone_apply
    all_goals assumption

@[partial_fixpoint_monotone] theorem monotone_inferCall (c : FConst)
    (ls : Array LevelId) (xs : Array ExprId) (b : Bool) (hw : monotone whnf) (hc : monotone check) :
    monotone fun x => inferCall F (whnf x) (check x) c ls xs b := by
  suffices ∀ k t args,
      monotone fun x => inferCall.go F (whnf x) (check x) c ls xs b t args k from
    this xs.size c.type (Array.emptyWithCapacity xs.size)
  intro k
  induction k with
  | zero => exact fun _ _ => monotone_const _
  | succ k ih =>
    intro t args
    simp only [inferCall.go]
    repeat' monotonicity
    all_goals try apply ih
    repeat' apply monotone_apply
    all_goals assumption

@[partial_fixpoint_monotone] theorem monotone_visit (G : FCtx) (e : ExprId) (b : Bool)
    (hw : monotone whnf) (hi : monotone inferOpen) (hs : monotone sorted) (hc : monotone check) :
    monotone fun x => visit F (whnf x) (inferOpen x) (sorted x) (check x) G e b := by
  unfold visit visit.app visit.proj visit.forallE visit.lam visit.letE
    visit.strLit visit.byteArrayLit
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

@[partial_fixpoint_monotone] theorem checkAgainst.monotone_step (G : FCtx) (e t : ExprId)
    (hw : monotone whnf) (he : monotone equal) (hi : monotone inferOpen)
    (hs : monotone sorted) (hc : monotone check) :
    monotone fun x => checkAgainst.step (whnf x) (inferOpen x) (sorted x) (check x) (equal x)
      G e t := by
  unfold checkAgainst.step checkAgainst.lam checkAgainst.letE
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

end

end Metalean.Checker.Fast
