/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Reduction.Whnf
public import Metalean.Checker.Fast.Conversion.Level
public import Metalean.Checker.Fast.Cache.UnionFind

@[expose] public section

namespace Metalean.Checker.Fast

variable (F : @& FEnv) (ℓ : Nat)

inductive Mode where
  | types
  | terms
  | arguments
deriving DecidableEq

def canEliminate (e : ExprId) : CheckM Bool := do
  let s ← get
  let ⟨c, _hc⟩ ← (s.arena.get? e).attach
  match _h : c.node with
  | .const p _ => return ((← F.get? p).entry matches .ctor ..)
  | .app f xs =>
    let .const p _ ← node f | return false
    match (← F.get? p).entry with
    | .ctor .. => return true
    | .def d _ =>
      let .argument i := d.scrutiny | return false
      if xs.size < d.lambdas then return false
      let ⟨x, _hx⟩ ← xs[i]?.attach
      canEliminate x
    | _ => return false
  | _ => return false
termination_by e.idx
decreasing_by
  have hb := s.arenaWF.below _hc
  rw [_h] at hb
  exact hb.2 x (Array.mem_of_getElem? _hx)

section

variable (isDefEq : ExprId → ExprId → Mode → CheckM Bool)

@[inline] def unitLikeCore (isProp isUnitLike : ExprId → CheckM Bool) (w : ExprId) :
    CheckM Bool := do
  if ← isProp w then return true
  if let .forallE u b ← node w then
    return ← isUnitLike (← instMany #[← mkFVar u (← info w).localMask] b)
  let some (p, _, _) ← constApp w | return false
  let some I := F.inductive? p | return false
  unless I.hasEta do return false
  let c ← F.get? (← I.ctors[0]?)
  let .ctor _ n := c.entry | failure
  let x ← fresh w
  for i in [:n] do
    unless ← isUnitLike (← projType F p i x w) do return false
  return true

@[specialize] def equalArgs (a b : ExprId) : CheckM Bool := do
  let (f, xs) ← spine a
  let (g, ys) ← spine b
  if xs.size != ys.size then return false
  if f != g then
    match ← node f, ← node g with
    | .const p ls, .const q us =>
      if p != q || !(← isDefEqLevels ℓ ls us) then return false
    | .proj p i e₁, .proj q j e₂ =>
      if p != q || i != j || !(← isDefEq e₁ e₂ .terms) then return false
    | _, _ => return false
  if let .const p _ ← node f then
    match (← F.get? p).entry with
    | .def d h =>
      if h == .abbrev || d.scrutiny == .constant then return false
      if let .argument i := d.scrutiny then
        if i < xs.size then
          if ← canEliminate F (← xs[i]?) then return false
          if ← canEliminate F (← ys[i]?) then return false
    | .recr i =>
      let r ← F.recursors[i]?
      let j := r.common + r.numIndices
      if j < xs.size then
        unless ← isDefEq (← xs[j]?) (← ys[j]?) .terms do return false
    | _ => pure ()
  for x in xs, y in ys[*...*] do
    if x != y then
      unless ← isDefEq x y .arguments do return false
  return true

end

section

open Lean.Order

variable {γ : Type} [Lean.Order.PartialOrder γ]
  (equal : γ → ExprId → ExprId → Mode → CheckM Bool)

@[partial_fixpoint_monotone] theorem monotone_unitLikeCore
    (isProp isUnitLike : γ → ExprId → CheckM Bool) (w : ExprId)
    (hp : monotone isProp) (hu : monotone isUnitLike) :
    monotone fun x => unitLikeCore F (isProp x) (isUnitLike x) w := by
  unfold unitLikeCore
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

@[partial_fixpoint_monotone] theorem monotone_equalArgs (a b : ExprId)
    (he : monotone equal) :
    monotone fun x => equalArgs F ℓ (equal x) a b := by
  apply monotone_compose (g := fun f => equalArgs F ℓ f a b) he
  unfold equalArgs
  repeat' monotonicity

end

@[inline] def ExprNode.isWhnf : ExprNode → Bool
  | .app .. | .const .. | .letE .. | .proj .. => false
  | .bvar .. | .fvar .. | .sort .. | .lam .. | .forallE .. | .natLit .. | .strLit .. |
    .byteArrayLit .. => true

inductive Alignment where
  | early
  | late
  | different

def alignment (a b : ExprId) : CheckM Alignment := do
  let (f, _) ← spine a
  let (g, _) ← spine b
  if f == g then
    if let .const p _ ← node f then
      if some p == F.succ || some p == F.add then return .late
      match (← F.get? p).entry with
      | .recr .. | .quot .. => return .late
      | _ => pure ()
    return .early
  match ← node f, ← node g with
  | .const p _, .const q _ => return if p == q then .early else .different
  | .proj p i e₁, .proj q j e₂ =>
    if p != q || i != j then return .different
    let (x, _) ← spine e₁
    let (y, _) ← spine e₂
    return if x == y then .early else .late
  | _, _ => return .different

def canEta (e : ExprId) : CheckM Bool := do
  let some (p, _, xs) ← constApp e | return false
  match (← F.get? p).entry with
  | .ctor q n =>
    let I ← F.inductive? q
    return I.hasEta && xs.size < I.numParams + n
  | .recr i =>
    let r ← F.recursors[i]?
    if xs.size > r.common + r.numIndices then return false
    if r.k then return true
    let some rule := r.rules[0]? | return false
    let .ctor q _ := (← F.get? rule.ctor).entry | failure
    return (← F.inductive? q).hasEta
  | _ => return false

@[inline] def isDefEqCore.step (number : Number)
    (whnf whnfCore inferOnly : ExprId → CheckM ExprId)
    (isDefEq : ExprId → ExprId → Mode → CheckM Bool)
    (isDefEqCore : ExprId → ExprId → Mode → Bool → CheckM Bool)
    (isProp isUnitLike : ExprId → CheckM Bool) (a b : ExprId) (mode : Mode) (initial : Bool) :
    CheckM Bool := do
  if !initial then
    if a == b then return true
    if (← representative a) == (← representative b) then return true
  match ← node a, ← node b with
  | .sort i, .sort j => return ← isDefEqLevel ℓ i j
  | .natLit _, .natLit _ | .strLit _, .strLit _ | .byteArrayLit _, .byteArrayLit _ =>
    return false
  | .forallE t₁ b₁, .forallE t₂ b₂ =>
    unless ← isDefEq t₁ t₂ .types do return false
    let x ← mkFVar t₁ ((← info a).localMask ||| (← info b).localMask)
    return ← isDefEq (← instMany #[x] b₁) (← instMany #[x] b₂) .types
  | .lam t₁ b₁, .lam t₂ b₂ =>
    unless ← isDefEq t₁ t₂ .types do return false
    let x ← mkFVar t₁ ((← info a).localMask ||| (← info b).localMask)
    return ← isDefEq (← instMany #[x] b₁) (← instMany #[x] b₂) .terms
  | _, _ => pure ()
  let order ← alignment F a b
  if let .early := order then
    if ← equalArgs F ℓ isDefEq a b then return true
  if initial && mode != .types then
    let t ← inferOnly a
    if ← isProp t then
      if mode == .arguments then return true
      return ← isDefEq t (← inferOnly b) .types
  let a₁ ← whnfCore a
  let b₁ ← whnfCore b
  if a₁ != a || b₁ != b then return ← isDefEqCore a₁ b₁ mode false
  if let .app f xs ← node a then
    if let .app g ys ← node b then
      if let some (x, y) ← cancel F number f xs g ys then return ← isDefEq x y .terms
  if let .late := order then
    if ← equalArgs F ℓ isDefEq a b then return true
  match ← isDelta F a, ← isDelta F b with
  | some h₁, some h₂ =>
    match h₁.compare h₂ with
    | .lt => return ← isDefEqCore (← unfoldDefinition F whnf number a) b mode false
    | .gt => return ← isDefEqCore a (← unfoldDefinition F whnf number b) mode false
    | .eq =>
      return ← isDefEqCore (← unfoldDefinition F whnf number a)
        (← unfoldDefinition F whnf number b) mode false
  | some _, none => return ← isDefEqCore (← unfoldDefinition F whnf number a) b mode false
  | none, some _ => return ← isDefEqCore a (← unfoldDefinition F whnf number b) mode false
  | none, none => pure ()
  match ← node a, ← node b with
  | .natLit n, _ => return ← equalArgs F ℓ isDefEq (← natCtor F n) b
  | _, .natLit n => return ← equalArgs F ℓ isDefEq a (← natCtor F n)
  | .strLit s, _ => return ← isDefEqCore (← strLitExpand F s) b mode false
  | _, .strLit s => return ← isDefEqCore a (← strLitExpand F s) mode false
  | .byteArrayLit bs, _ => return ← isDefEqCore (← byteArrayLitExpand F bs) b mode false
  | _, .byteArrayLit bs => return ← isDefEqCore a (← byteArrayLitExpand F bs) mode false
  | .lam t e, _ =>
    let x ← mkFVar t ((← info a).localMask ||| (← info b).localMask)
    return ← isDefEq (← instMany #[x] e) (← apps b #[x]) .terms
  | _, .lam t e =>
    let x ← mkFVar t ((← info a).localMask ||| (← info b).localMask)
    return ← isDefEq (← apps a #[x]) (← instMany #[x] e) .terms
  | _, _ => pure ()
  if mode == .types then return false
  let t ← inferOnly a
  unless ← isDefEq t (← inferOnly b) .types do return false
  if ← isUnitLike t then return true
  if (← canEta F a) || (← canEta F b) then
    let .forallE u _ ← node (← whnf t) | return false
    let x ← mkFVar u ((← info a).localMask ||| (← info b).localMask)
    return ← isDefEq (← apps a #[x]) (← apps b #[x]) .terms
  let some (p, _, _) ← constApp (← whnf t) | return false
  let some I := F.inductive? p | return false
  unless I.hasEta do return false
  let c ← I.ctors[0]?
  if let some (q, _, _) ← constApp a then
    if q == c then
      let some b' ← etaStruct F (← whnf t) b | return false
      return ← equalArgs F ℓ isDefEq a b'
  if let some (q, _, _) ← constApp b then
    if q == c then
      let some a' ← etaStruct F (← whnf t) a | return false
      return ← equalArgs F ℓ isDefEq a' b
  return false

open Lean.Order in
@[partial_fixpoint_monotone] theorem isDefEqCore.monotone_step {γ : Type}
    [Lean.Order.PartialOrder γ] (number : γ → Number)
    (whnf whnfCore inferOnly : γ → ExprId → CheckM ExprId)
    (equal : γ → ExprId → ExprId → Mode → CheckM Bool)
    (core : γ → ExprId → ExprId → Mode → Bool → CheckM Bool)
    (isProp isUnitLike : γ → ExprId → CheckM Bool) (a b : ExprId) (mode : Mode) (initial : Bool)
    (hw : monotone whnf) (he : monotone equal) (hn : monotone number)
    (hc : monotone whnfCore) (hi : monotone inferOnly) (hr : monotone core)
    (hp : monotone isProp) (hu : monotone isUnitLike) :
    monotone fun x => isDefEqCore.step F ℓ (number x) (whnf x) (whnfCore x) (inferOnly x)
      (equal x) (core x) (isProp x) (isUnitLike x) a b mode initial := by
  unfold isDefEqCore.step
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

end Metalean.Checker.Fast
