/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Acceleration.Check
public import Metalean.Checker.Fast.Declaration.Analysis
public import Metalean.Checker.Fast.Arena.Spine
public import Metalean.Checker.Fast.Conversion.Level
public import Metalean.Checker.Acceleration.Nat.Catalogue
public import Metalean.Checker.Acceleration.ByteArray.Operations

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration
open Acceleration.Nat

def execute (d : Native Kind) (guard : d.signature.Guard) (xs : Array Nat) :
    Option (Nat ⊕ Bool) :=
  (d.signature.run encoding (layout d.signature) guard (fun _ => d.eval)
    (xs.toList.map .inl)).join

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {F G : FEnv}

def FEnv.Accelerates (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  ∀ p op, F.accel[p]? = some op →
    ∃ (k : Key) (guard : k.decl.signature.Guard)
      (η : Head ζ (.inductive Nat.sig)) (β : Option (Head ζ (.inductive Bool.sig)))
      (f : Head ζ (.const .def 0)),
      F.DefAt p ∧ F.lookup k.val = some p ∧ D.head ``Nat = some ⟨_, η⟩ ∧
      (∀ q, β = some q → F.bool.isSome ∧ D.head ``Bool = some ⟨_, q⟩) ∧
      f.position = D.position p ∧ Realizes E η β f k.decl ∧ op = execute k.decl guard

theorem FEnv.Accelerates.run {p : Nat} {op : Array Nat → Option (Nat ⊕ Bool)}
    {xs : Array Nat} {v : Nat ⊕ Bool} (h : F.Accelerates D E)
    (hp : F.accel[p]? = some op) (hv : op xs = some v) :
    ∃ (η : Head ζ (.inductive Nat.sig)) (β : Option (Head ζ (.inductive Bool.sig)))
      (f : Head ζ (.const .def 0)),
      F.DefAt p ∧ D.head ``Nat = some ⟨_, η⟩ ∧
      (∀ q, β = some q → F.bool.isSome ∧ D.head ``Bool = some ⟨_, q⟩) ∧ f.position = D.position p ∧
      Result E η β
        (some (Expr.appList (.const f ![]) (xs.toList.map (Expr.natLit η)))) v := by
  rcases h p op hp with ⟨_, _, η, β, f, hd, _, hn, hb, hf, hr, rfl⟩
  exact ⟨η, β, f, hd, hn, hb, hf, hr.run (Option.join_eq_some_iff.mp hv)⟩

theorem FEnv.Accelerates.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    (h : F.Accelerates D₁ E₁) (hf : G.Extends F) (pre : Env.Prefix E₁ E₂)
    (hd : D₂.Extends pre.sigs D₁) (hv : D₁.Valid F E₁) (ha : G.accel = F.accel) :
    G.Accelerates D₂ E₂ := by
  intro p op hget
  rw [ha] at hget
  have ⟨k, guard, η, β, f, ⟨name, t, v, hints, hdef⟩, hk, hn, hb, hp, hr, he⟩ := h p op hget
  refine ⟨k, guard, η.map pre.sigs, β.map (Head.map pre.sigs), f.map pre.sigs,
    ⟨name, t, v, hints, hf.get _ _ hdef⟩, hf.lookup _ _ hk, hd.head _ hn, ?_,
    hp.trans (hv.position hd hdef).symm, hr.map pre, he⟩
  intro q hq
  rcases Option.map_eq_some_iff.mp hq with ⟨r, hr, rfl⟩
  have ⟨hbool, hhead⟩ := hb r hr
  have ⟨q, hq⟩ := Option.isSome_iff_exists.mp hbool
  exact ⟨Option.isSome_iff_exists.mpr ⟨q, hf.inductiveOf hq⟩, hd.head _ hhead⟩

theorem FEnv.Accelerates.registered {η : Head ζ (.inductive Nat.sig)}
    {k : Key} {p : Nat} {f : Head ζ (.const .def 0)}
    (h : F.Accelerates D E) (hn : D.head ``Nat = some ⟨_, η⟩)
    (hf : f.position = D.position p) (hk : F.lookup k.val = some p)
    (ha : F.accel.contains p) : Meaning E η f k.decl := by
  rw [Std.HashMap.contains_eq_isSome_getElem?] at ha
  have ⟨op, hop⟩ := Option.isSome_iff_exists.mp ha
  have ⟨l, _, μ, β, g, _, hl, hm, _, hg, hr, _⟩ := h p op hop
  have ⟨_, c₁, hc₁, h₁⟩ := FEnv.lookup_eq_some_iff.mp hk
  have ⟨_, c₂, hc₂, h₂⟩ := FEnv.lookup_eq_some_iff.mp hl
  cases Option.some.inj (hc₁.symm.trans hc₂)
  have hkl : k = l := Subtype.ext (h₁.symm.trans h₂)
  have hη : η = μ := eq_of_heq (Sigma.mk.inj (Option.some.inj (hn.symm.trans hm))).2
  have he : f = g := congr(Head.mk $(hf.trans hg.symm) _)
  rw [he, hη, hkl]
  exact ⟨β, hr⟩

def FEnv.Offsets (F : FEnv) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  ∀ p, F.add = some p →
    ∃ (η : Head ζ (.inductive Nat.sig)) (f : Head ζ (.const .def 0)),
      F.DefAt p ∧ F.lookup ``Nat.add = some p ∧ D.head ``Nat = some ⟨_, η⟩ ∧
      f.position = D.position p ∧ Addition E η f

theorem FEnv.Offsets.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    (h : F.Offsets D₁ E₁) (hf : G.Extends F) (pre : Env.Prefix E₁ E₂)
    (hd : D₂.Extends pre.sigs D₁) (hv : D₁.Valid F E₁) (ha : G.add = F.add) :
    G.Offsets D₂ E₂ := by
  intro p hp
  rw [ha] at hp
  have ⟨η, f, ⟨name, t, v, hints, hdef⟩, hk, hn, hf', hr⟩ := h p hp
  exact ⟨η.map pre.sigs, f.map pre.sigs, ⟨name, t, v, hints, hf.get _ _ hdef⟩,
    hf.lookup _ _ hk, hd.head _ hn, hf'.trans (hv.position hd hdef).symm, hr.map pre⟩

end

variable (F : @& FEnv)

abbrev Number := ExprId → CheckM (Option Nat)

@[specialize read] def calculate (read : Number) (op : Array Nat → Option (Nat ⊕ Bool))
    (args : Array ExprId) :
    CheckM (Option (Nat ⊕ Bool)) := do
  let mut xs := #[]
  for a in args do
    let some n ← read a | return none
    xs := xs.push n
  return op xs

@[specialize] def natValue (normalize : ExprId → CheckM ExprId) (read : Number) (e : ExprId) :
    CheckM (Option Nat) := do
  let t ← node e
  if let .natLit n := t then return some n
  if let some w := (← memo e).normal.get? then
    if let .natLit n ← node w then return some n
  match t with
  | .const p ls =>
    if ls.isEmpty && F.nat.isSome && F.lookup ``Nat.zero == some p then return some 0
  | .app f args =>
    if let .const p ls ← node f then
      if ls.isEmpty then
        if F.succ == some p && args.size == 1 then
          return (← read (← args[0]?)).map Nat.succ
        if let some op := F.accel[p]? then
          let some v ← calculate read op args | return none
          let .inl n := v | return none
          Limit.check n
          let v ← intern (.natLit n)
          return ← modifyMemo e (some n) fun m => { m with normal := .some v }
  | .fvar .. => return none
  | _ => pure ()
  let w ← normalize e
  if w == e then return none
  read w

def natCtor (n : Nat) : CheckM ExprId := do
  if n == 0 then
    guard F.nat.isSome
    return ← mkConst F ``Nat.zero
  apps (← intern (.const (← F.succ) #[])) #[← intern (.natLit (n - 1))]

def strLitExpand (s : String) : CheckM ExprId := do
  let ls := #[← level .zero]
  discard (F.inductiveOf ``List List.sig #[``List.nil, ``List.cons])
  let char ← intern (.const (← F.inductiveOf ``Char Char.sig #[``Char.mk]) #[])
  let ofNat ← mkConst F ``Char.ofNat
  let cons ← mkConst F ``List.cons ls
  let mut xs ← apps (← mkConst F ``List.nil ls) #[char]
  for c in s.toList.reverse do
    let x ← apps ofNat #[← intern (.natLit c.toNat)]
    xs ← apps cons #[char, x, xs]
  apps (← mkConst F ``String.ofList) #[xs]

def byteArrayLitExpand (bs : ByteArray) : CheckM ExprId := do
  let ls := #[← level .zero]
  discard (F.inductiveOf ``List List.sig #[``List.nil, ``List.cons])
  discard (F.inductiveOf ``Array Array.sig #[``Array.mk])
  discard (F.inductiveOf ``ByteArray .singleField #[``ByteArray.mk])
  let u ← intern (.const (← F.inductiveOf ``UInt8 .singleField #[``UInt8.ofBitVec]) #[])
  let ofNat ← mkConst F ``UInt8.ofNat
  let cons ← mkConst F ``List.cons ls
  let mut xs ← apps (← mkConst F ``List.nil ls) #[u]
  for i in [:bs.size] do
    let b ← bs[bs.size - 1 - i]?
    let x ← apps ofNat #[← intern (.natLit b.toNat)]
    xs ← apps cons #[u, x, xs]
  let a ← apps (← mkConst F ``Array.mk ls) #[u, xs]
  apps (← mkConst F ``ByteArray.mk) #[a]

def addOffset (p : Nat) (x : ExprId) (n : Nat) : CheckM ExprId := do
  if n == 0 then return x
  apps (← intern (.const p #[])) #[x, ← intern (.natLit n)]

@[specialize] def reduceLiteral (read : Number) (p : Nat) (args : Array ExprId) :
    CheckM (Option ExprId) := do
  let some op := F.accel[p]? | return none
  if F.add == some p && args.size == 2 then
    let x ← args[0]?
    let some k ← read (← args[1]?) | return none
    if k == 0 then return some x
    if let some n ← read x then
      Limit.check (n + k)
      return some (← intern (.natLit (n + k)))
    let f ← intern (.const (← F.succ) #[])
    return some (← apps f #[← addOffset p x (k - 1)])
  match ← calculate read op args with
  | some (.inl n) =>
    Limit.check n
    return some (← intern (.natLit n))
  | some (.inr b) => return some (← mkConst F (if b then ``Bool.true else ``Bool.false))
  | none => return none

def offset (add : Nat) (f : ExprId) (xs : Array ExprId) :
    CheckM (Option (ExprId × ExprId)) := do
  let .const p #[] ← node f | return none
  if p == add && xs.size == 2 then return some (← xs[0]?, ← xs[1]?)
  if F.succ == some p && xs.size == 1 then return some (← xs[0]?, ← intern (.natLit 1))
  return none

@[specialize] def cancel (read : Number) (f : ExprId) (xs : Array ExprId)
    (g : ExprId) (ys : Array ExprId) :
    CheckM (Option (ExprId × ExprId)) := do
  let some add := F.add | return none
  let some (a, x) ← offset F add f xs | return none
  let some (b, y) ← offset F add g ys | return none
  if x == y then return some (a, b)
  if a == b then return some (x, y)
  let some i ← read x | return none
  let some j ← read y | return none
  if i < j then return some (a, ← addOffset add b (j - i))
  return some (← addOffset add a (i - j), b)

section

open Lean.Order

variable {γ : Type} [Lean.Order.PartialOrder γ] (normalize : γ → ExprId → CheckM ExprId)
  (read : γ → Number)

@[partial_fixpoint_monotone] theorem monotone_calculate (op : Array Nat → Option (Nat ⊕ Bool))
    (args : Array ExprId) (h : monotone read) :
    monotone (fun x => calculate (read x) op args) := by
  apply monotone_compose (g := fun f => calculate f op args) h
  unfold calculate
  repeat' monotonicity

@[partial_fixpoint_monotone] theorem monotone_natValue (e : ExprId)
    (hn : monotone normalize) (hr : monotone read) :
    monotone (fun x => natValue F (normalize x) (read x) e) := by
  unfold natValue
  repeat' monotonicity
  repeat' apply monotone_apply
  all_goals assumption

@[partial_fixpoint_monotone] theorem monotone_reduceLiteral (p : Nat) (args : Array ExprId)
    (h : monotone read) : monotone (fun x => reduceLiteral F (read x) p args) := by
  apply monotone_compose (g := fun f => reduceLiteral F f p args) h
  unfold reduceLiteral
  repeat' monotonicity

@[partial_fixpoint_monotone] theorem monotone_cancel (f : ExprId) (xs : Array ExprId)
    (g : ExprId) (ys : Array ExprId) (h : monotone read) :
    monotone (fun x => cancel F (read x) f xs g ys) := by
  apply monotone_compose (g := fun r => cancel F r f xs g ys) h
  unfold cancel
  repeat' monotonicity

end

end Metalean.Checker.Fast
