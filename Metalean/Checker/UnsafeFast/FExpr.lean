/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Basic
public import Metalean.Checker.UnsafeFast.Level
public import Metalean.Data.Array
public import Metalean.Syntax.Structure.Naturality

meta import Lean.Elab.Term
public meta import Lean.LabelAttribute
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.UnsafeFast

meta section

register_label_attr denotation_rule

open Lean Parser.Tactic.SolveByElim in
scoped macro "denote" " [" hs:arg,* "]" : tactic => do
  let rules := mkIdent `denotation_rule
  `(tactic| solve_by_elim -symm -exfalso (maxDepth := 24) only [*, rfl, $hs,*] using $rules:ident)

scoped macro "denote" : tactic => `(tactic| denote [])

end

/--
Similar to `Lean.Expr.Data`

- [0..31], `hash`: hash truncated to 32 bits
- [32..39], `approxDepth`: term depth, saturating at 255
- [43], `hasLevelParam`: some universe level mentions a parameter
- [44..63], `looseBVarRange`: one more than largest loose de Bruijn index, saturating at
  `maxRange`

A `looseBVarRange` of `maxRange` stands for any range of `maxRange` or more,
    so `binderRange` does not decrement it.
-/
abbrev Data := UInt64

namespace Data

def maxRange : Nat := 2 ^ 20 - 1

def mk (h : UInt64) (looseBVarRange : Nat) (approxDepth : UInt32) (hasLevelParam : Bool) :
    Data :=
  h.toUInt32.toUInt64 ||| ((if approxDepth ≤ 255 then approxDepth else 255).toUInt64 <<< 32) |||
    (hasLevelParam.toUInt64 <<< 43) |||
    ((min looseBVarRange maxRange).toUInt64 <<< 44)

def hash (d : Data) : UInt64 := d.toUInt32.toUInt64

def approxDepth (d : Data) : UInt32 := ((d >>> 32) &&& 255).toUInt32

def looseBVarRange (d : Data) : UInt32 := (d >>> 44).toUInt32

def hasLevelParam (d : Data) : Bool := ((d >>> 43) &&& 1) == 1

def mkApp (fData aData : Data) : Data :=
  let depth :=
    if fData.approxDepth ≤ aData.approxDepth then aData.approxDepth else fData.approxDepth
  let depth := if depth < 255 then depth + 1 else 255
  let range :=
    if fData.looseBVarRange ≤ aData.looseBVarRange then aData.looseBVarRange
    else fData.looseBVarRange
  ((fData ||| aData) &&& ((1 : UInt64) <<< 43)) |||
    (mixHash fData aData).toUInt32.toUInt64 ||| (depth.toUInt64 <<< 32) |||
    (range.toUInt64 <<< 44)

def binderRange (tData bData : Data) : Nat :=
  if bData.looseBVarRange.toNat = maxRange then maxRange
  else max tData.looseBVarRange.toNat (bData.looseBVarRange.toNat - 1)

def mkBinder (tData bData : Data) : Data :=
  let d :=
    (if tData.approxDepth ≤ bData.approxDepth then bData.approxDepth else tData.approxDepth) + 1
  mk (mixHash d.toUInt64 (mixHash tData.hash bData.hash)) (binderRange tData bData) d
    (tData.hasLevelParam || bData.hasLevelParam)

def mkLet (tData vData bData : Data) : Data :=
  let d := (mkApp tData vData).approxDepth
  let d := (if d ≤ bData.approxDepth then bData.approxDepth else d) + 1
  mk (mixHash d.toUInt64 (mixHash tData.hash (mixHash vData.hash bData.hash)))
    (binderRange (mkApp tData vData) bData) d
    (tData.hasLevelParam || vData.hasLevelParam || bData.hasLevelParam)

def levelsHash (init : UInt64) (ls : Array FLevel) : UInt64 :=
  ls.foldl (fun h l => mixHash h (Hashable.hash l)) init

theorem toNat_looseBVarRange_mk (h : UInt64) (r : Nat) (dep : UInt32) (lp : Bool) :
    (mk h r dep lp).looseBVarRange.toNat = min r maxRange := by
  have hd : (if dep ≤ 255 then dep else 255).toNat ≤ 255 := by
    simp [apply_ite UInt32.toNat, UInt32.le_iff_toNat_le]
    split <;> omega
  have hl : lp.toUInt64.toNat ≤ 1 := by cases lp <;> decide
  simp [mk, looseBVarRange, maxRange, Nat.shiftRight_or_distrib, Nat.shiftLeft_eq]
  simp (disch := omega) [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
  omega

theorem toNat_looseBVarRange_mkApp (f a : Data) :
    (mkApp f a).looseBVarRange.toNat = max f.looseBVarRange.toNat a.looseBVarRange.toNat := by
  dsimp only [mkApp]
  generalize (if f.approxDepth ≤ a.approxDepth then a.approxDepth else f.approxDepth) = d
  have hd : (if d < 255 then d + 1 else 255).toNat ≤ 255 := by
    simp [apply_ite UInt32.toNat, UInt32.lt_iff_toNat_lt]
    split <;> omega
  simp only [UInt32.le_iff_toNat_le]
  simp [looseBVarRange, Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib, Nat.shiftLeft_eq]
  simp (disch := omega) [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
  simp [apply_ite UInt32.toNat, Nat.shiftRight_eq_div_pow]
  have hf := UInt64.toNat_lt f
  have ha := UInt64.toNat_lt a
  split <;> omega

theorem toNat_looseBVarRange_mkBinder (t b : Data) :
    (mkBinder t b).looseBVarRange.toNat = min (binderRange t b) maxRange :=
  toNat_looseBVarRange_mk ..

theorem toNat_looseBVarRange_mkLet (t v b : Data) :
    (mkLet t v b).looseBVarRange.toNat = min (binderRange (mkApp t v) b) maxRange :=
  toNat_looseBVarRange_mk ..

theorem closed_of_binderRange {t b : Data} {k : Nat} (hle : min (binderRange t b) maxRange ≤ k)
    (hlt : min (binderRange t b) maxRange < maxRange) :
    (t.looseBVarRange.toNat ≤ k ∧ t.looseBVarRange.toNat < maxRange) ∧
      b.looseBVarRange.toNat ≤ k + 1 ∧ b.looseBVarRange.toNat < maxRange := by
  unfold binderRange at hle hlt
  by_cases hb : b.looseBVarRange.toNat = maxRange
  · simp only [hb, ↓reduceIte] at hlt
    omega
  · simp only [hb, ↓reduceIte] at hle hlt
    omega

theorem closed_of_mkBinder {t b : Data} {k : Nat} (hle : (mkBinder t b).looseBVarRange.toNat ≤ k)
    (hlt : (mkBinder t b).looseBVarRange.toNat < maxRange) :
    (t.looseBVarRange.toNat ≤ k ∧ t.looseBVarRange.toNat < maxRange) ∧
      b.looseBVarRange.toNat ≤ k + 1 ∧ b.looseBVarRange.toNat < maxRange := by
  rw [toNat_looseBVarRange_mkBinder] at hle hlt
  exact closed_of_binderRange hle hlt

theorem closed_of_mkLet {t v b : Data} {k : Nat} (hle : (mkLet t v b).looseBVarRange.toNat ≤ k)
    (hlt : (mkLet t v b).looseBVarRange.toNat < maxRange) :
    (t.looseBVarRange.toNat ≤ k ∧ t.looseBVarRange.toNat < maxRange) ∧
      (v.looseBVarRange.toNat ≤ k ∧ v.looseBVarRange.toNat < maxRange) ∧
      b.looseBVarRange.toNat ≤ k + 1 ∧ b.looseBVarRange.toNat < maxRange := by
  rw [toNat_looseBVarRange_mkLet] at hle hlt
  have ⟨htv, hb⟩ := closed_of_binderRange hle hlt
  simp only [toNat_looseBVarRange_mkApp, max_le_iff, max_lt_iff] at htv
  exact ⟨⟨htv.1.1, htv.2.1⟩, ⟨htv.1.2, htv.2.2⟩, hb⟩

end Data

/-- The positions a string literal expands through -/
structure StrPos where
  nat : Nat
  list : Nat
  char : Nat
  ofNat : Nat
  ofList : Nat
  string : Nat
deriving DecidableEq, Hashable, Repr, Inhabited

structure ByteArrayPos where
  nat : Nat
  list : Nat
  uint8 : Nat
  ofNat : Nat
  array : Nat
  byteArray : Nat
deriving DecidableEq, Hashable, Repr, Inhabited

inductive FFieldElim where
  | skip
  | pi (q : FFieldElim)
  | leaf
  | input
  | nested (motiveStart minorStart : Nat) (qs : Array (Array FFieldElim)) (args : Array FFieldElim)
deriving Hashable, Inhabited

def FFieldElim.decEq (a b : FFieldElim) : Decidable (a = b) := by
  cases a with
  | skip | leaf | input => cases b <;> simp only [reduceCtorEq] <;> infer_instance
  | pi q =>
    letI := q.decEq
    cases b <;> simp only [pi.injEq, reduceCtorEq] <;> infer_instance
  | nested _ _ qs args =>
    letI := qs.decEqOfMem fun row _ => row.decEqOfMem fun q _ => q.decEq
    letI := args.decEqOfMem fun q _ => q.decEq
    cases b <;> simp only [nested.injEq, reduceCtorEq] <;> infer_instance
termination_by sizeOf a
decreasing_by
  · simp
  · simp; grind [→ Array.sizeOf_lt_of_mem]
  · simp; grind [→ Array.sizeOf_lt_of_mem]

instance : DecidableEq FFieldElim := FFieldElim.decEq

structure FBlockElim where
  motiveStart : Nat
  minorStart : Nat
  fields : Array (Array FFieldElim)
deriving DecidableEq, Hashable, Inhabited

def Data.mkScope (k : Nat) (d : Data) : Data :=
  let r := d.looseBVarRange.toNat
  .mk (mixHash k.toUInt64 d.hash) (if r = maxRange then maxRange else r - k)
    d.approxDepth d.hasLevelParam

theorem sizeOf_scope_lt {α : Type} [SizeOf α] {xs : Array (Nat × α)} {x : Nat × α}
    (h : x ∈ xs) : sizeOf x.2 < sizeOf xs := by
  have hx := Array.sizeOf_lt_of_mem h
  cases x
  simp at hx ⊢
  omega

scoped macro_rules
  | `(tactic| decreasing_trivial) =>
    `(tactic| (
      apply Nat.lt_of_lt_of_le (sizeOf_scope_lt ?h)
      case' h => assumption
      simp +arith))

inductive FExpr where
  | bvar (i : Nat)
  | fvar (i : Nat)
  | sort (l : FLevel)
  | const (pos : Nat) (ls : Array (FLevel))
  | ind (pos s : Nat) (ls : Array FLevel) (ps : Array FExpr) (as : Array (Nat × FExpr))
    (is : Array FExpr)
  | ctor (pos s c : Nat) (ls : Array FLevel) (ps : Array FExpr) (as : Array (Nat × FExpr))
    (fds posFds : Array FExpr)
  | recr (pos s : Nat) (ls : Array FLevel) (ps : Array FExpr) (as : Array (Nat × FExpr))
    (vs : Array FLevel) (preds secs : Array (Nat × FExpr)) (l : FLevel) (ms mins : Array FExpr)
    (qs : FBlockElim) (is : Array FExpr) (maj : FExpr)
  | quot (pos : Nat) (l : FLevel) (α r : FExpr)
  | quotMk (pos : Nat) (l : FLevel) (α r a : FExpr)
  | quotLift (pos : Nat) (l₁ l₂ : FLevel) (α r β f h a : FExpr)
  | quotInd (pos : Nat) (l : FLevel) (α r β f a : FExpr)
  | proj (pos s idx : Nat) (e : FExpr)
  | app (f a : FExpr)
  | lam (t b : FExpr)
  | forallE (t b : FExpr)
  | letE (t v b : FExpr)
  | natLit (nat num : Nat)
  | strLit (pos : StrPos) (str : String)
  | byteArrayLit (pos : ByteArrayPos) (bs : ByteArray)
with
  @[computed_field, simp low] data : FExpr → Data
    | .bvar i => .mk (mixHash 7 (hash i)) (i + 1) 0 false
    | .fvar i => .mk (mixHash 13 (hash i)) 0 0 false
    | .sort l => .mk (mixHash 11 (hash l)) 0 0 l.hasParam
    | .const pos ls =>
      .mk (mixHash 5 (Data.levelsHash (hash pos) ls)) 0 0 (ls.any FLevel.hasParam)
    | .ind pos s ls ps as is =>
      let d := Data.mk (mixHash 19 (Data.levelsHash (mixHash (hash pos) (hash s)) ls)) 0 0
        (ls.any FLevel.hasParam)
      let d := ps.foldl (fun d x => Data.mkApp d x.data) d
      let d := as.foldl (fun d a => Data.mkApp d (Data.mkScope a.fst a.snd.data)) d
      is.foldl (fun d x => Data.mkApp d x.data) d
    | .ctor pos s c ls ps as fds posFds =>
      let d :=
        Data.mk (mixHash 23 (Data.levelsHash (mixHash (hash pos) (mixHash (hash s) (hash c))) ls))
        0 0 (ls.any FLevel.hasParam)
      let d := ps.foldl (fun d x => Data.mkApp d x.data) d
      let d := as.foldl (fun d a => Data.mkApp d (Data.mkScope a.fst a.snd.data)) d
      let d := fds.foldl (fun d x => Data.mkApp d x.data) d
      posFds.foldl (fun d x => Data.mkApp d x.data) d
    | .recr pos s ls ps as vs preds secs l ms mins qs is maj =>
      let h := mixHash (hash pos) (mixHash (hash s) (mixHash (hash l) (hash qs)))
      let d := Data.mk (mixHash 29 (Data.levelsHash (Data.levelsHash h ls) vs))
        0 0 (ls.any FLevel.hasParam || vs.any FLevel.hasParam || l.hasParam)
      let d := ps.foldl (fun d x => Data.mkApp d x.data) d
      let d := as.foldl (fun d a => Data.mkApp d (Data.mkScope a.fst a.snd.data)) d
      let d := preds.foldl (fun d a => Data.mkApp d (Data.mkScope a.fst a.snd.data)) d
      let d := secs.foldl (fun d a => Data.mkApp d (Data.mkScope a.fst a.snd.data)) d
      let d := ms.foldl (fun d x => Data.mkApp d x.data) d
      let d := mins.foldl (fun d x => Data.mkApp d x.data) d
      Data.mkApp (is.foldl (fun d x => Data.mkApp d x.data) d) maj.data
    | .quot pos l α r =>
      Data.mkApp (Data.mkApp (.mk (mixHash 31 (mixHash (hash pos) (hash l))) 0 0 l.hasParam)
        α.data) r.data
    | .quotMk pos l α r a =>
      Data.mkApp (Data.mkApp (Data.mkApp
        (.mk (mixHash 37 (mixHash (hash pos) (hash l))) 0 0 l.hasParam) α.data) r.data) a.data
    | .quotLift pos l₁ l₂ α r β f h a =>
      Data.mkApp (Data.mkApp (Data.mkApp (Data.mkApp (Data.mkApp (Data.mkApp
        (.mk (mixHash 41 (mixHash (hash pos) (mixHash (hash l₁) (hash l₂)))) 0 0
          (l₁.hasParam || l₂.hasParam)) α.data) r.data) β.data) f.data) h.data) a.data
    | .quotInd pos l α r β f a =>
      Data.mkApp (Data.mkApp (Data.mkApp (Data.mkApp (Data.mkApp
        (.mk (mixHash 43 (mixHash (hash pos) (hash l))) 0 0 l.hasParam) α.data) r.data)
        β.data) f.data) a.data
    | .proj pos s idx e =>
      Data.mkApp (.mk (mixHash 47 (mixHash (hash pos) (mixHash (hash s) (hash idx)))) 0 0 false)
        e.data
    | .app f a => Data.mkApp f.data a.data
    | .lam t b => Data.mkBinder t.data b.data
    | .forallE t b => Data.mkBinder t.data b.data
    | .letE t v b => Data.mkLet t.data v.data b.data
    | .natLit _ num => .mk (mixHash 3 (hash num)) 0 0 false
    | .strLit _ str => .mk (mixHash 3 (hash str)) 0 0 false
    | .byteArrayLit _ bs => .mk (mixHash 3 (hash bs)) 0 0 false
  @[computed_field, simp low] fvarRange : FExpr → Nat
    | .bvar _ => 0
    | .fvar i => i + 1
    | .sort _ => 0
    | .const _ _ => 0
    | .ind _ _ _ ps as is =>
      let m := ps.foldl (fun m x => max m x.fvarRange) 0
      let m := as.foldl (fun m a => max m a.snd.fvarRange) m
      is.foldl (fun m x => max m x.fvarRange) m
    | .ctor _ _ _ _ ps as fds posFds =>
      let m := ps.foldl (fun m x => max m x.fvarRange) 0
      let m := as.foldl (fun m a => max m a.snd.fvarRange) m
      let m := fds.foldl (fun m x => max m x.fvarRange) m
      posFds.foldl (fun m x => max m x.fvarRange) m
    | .recr _ _ _ ps as _ preds secs _ ms mins _ is maj =>
      let m := ps.foldl (fun m x => max m x.fvarRange) 0
      let m := as.foldl (fun m a => max m a.snd.fvarRange) m
      let m := preds.foldl (fun m a => max m a.snd.fvarRange) m
      let m := secs.foldl (fun m a => max m a.snd.fvarRange) m
      let m := ms.foldl (fun m x => max m x.fvarRange) m
      let m := mins.foldl (fun m x => max m x.fvarRange) m
      max (is.foldl (fun m x => max m x.fvarRange) m) maj.fvarRange
    | .quot _ _ α r => max (max 0 α.fvarRange) r.fvarRange
    | .quotMk _ _ α r a => max (max (max 0 α.fvarRange) r.fvarRange) a.fvarRange
    | .quotLift _ _ _ α r β f h a =>
      max (max (max (max (max (max 0 α.fvarRange) r.fvarRange) β.fvarRange) f.fvarRange)
        h.fvarRange)
        a.fvarRange
    | .quotInd _ _ α r β f a =>
      max (max (max (max (max 0 α.fvarRange) r.fvarRange) β.fvarRange) f.fvarRange) a.fvarRange
    | .proj _ _ _ e => max 0 e.fvarRange
    | .app f a => max f.fvarRange a.fvarRange
    | .lam t b => max t.fvarRange b.fvarRange
    | .forallE t b => max t.fvarRange b.fvarRange
    | .letE t v b => max t.fvarRange (max v.fvarRange b.fvarRange)
    | .natLit _ _ => 0
    | .strLit _ _ => 0
    | .byteArrayLit _ _ => 0
deriving Inhabited

namespace FExpr

@[match_pattern] def appList (f : FExpr) (args : List FExpr) : FExpr :=
  args.foldl .app f

@[simp] theorem appList_nil (f : FExpr) : f.appList [] = f := rfl

@[simp] theorem appList_cons (f a : FExpr) (args : List FExpr) :
    f.appList (a :: args) = (f.app a).appList args := rfl

private theorem foldl_iff {α β : Type} (f : α → β → α) (p : α → Prop) (q : β → Prop)
    (step : ∀ a e, p (f a e) ↔ p a ∧ q e) (init : α) (es : Array β) :
    p (es.foldl f init) ↔ p init ∧ ∀ e ∈ es, q e := by
  simp only [← Array.foldl_toList, ← Array.mem_toList_iff]
  induction es.toList generalizing init with
  | nil => simp
  | cons e es ih => simp [ih, step, or_imp, forall_and, and_assoc]

theorem fold_looseBVarRange_lt (d : Data) (es : Array FExpr) (k : Nat) :
    (es.foldl (fun a e => Data.mkApp a e.data) d).looseBVarRange.toNat < k ↔
      d.looseBVarRange.toNat < k ∧ ∀ e ∈ es, e.data.looseBVarRange.toNat < k :=
  foldl_iff _ (fun a : Data => a.looseBVarRange.toNat < k) (fun e =>
    e.data.looseBVarRange.toNat < k)
    (by simp [Data.toNat_looseBVarRange_mkApp]) d es

theorem fold_looseBVarRange (d : Data) (es : Array FExpr) (k : Nat) :
    (es.foldl (fun a e => Data.mkApp a e.data) d).looseBVarRange.toNat ≤ k ↔
      d.looseBVarRange.toNat ≤ k ∧ ∀ e ∈ es, e.data.looseBVarRange.toNat ≤ k :=
  foldl_iff _ (fun a : Data => a.looseBVarRange.toNat ≤ k) (fun e =>
    e.data.looseBVarRange.toNat ≤ k)
    (by simp [Data.toNat_looseBVarRange_mkApp]) d es

theorem fold_fvarRange (n : Nat) (es : Array FExpr) (k : Nat) :
    es.foldl (fun a e => max a e.fvarRange) n ≤ k ↔ n ≤ k ∧ ∀ e ∈ es, e.fvarRange ≤ k :=
  foldl_iff _ (fun a => a ≤ k) (fun e => e.fvarRange ≤ k) (by simp) n es

theorem fold_scoped_fvarRange (n : Nat) (es : Array (Nat × FExpr)) (k : Nat) :
    es.foldl (fun a e => max a e.2.fvarRange) n ≤ k ↔ n ≤ k ∧ ∀ e ∈ es, e.2.fvarRange ≤ k :=
  foldl_iff _ (fun a => a ≤ k) (fun e : Nat × FExpr => e.2.fvarRange ≤ k) (by simp) n es

theorem fold_scoped_looseBVarRange (d : Data) (es : Array (Nat × FExpr)) (k : Nat) :
    (es.foldl (fun a e => Data.mkApp a (Data.mkScope e.1 e.2.data)) d).looseBVarRange.toNat ≤ k ↔
      d.looseBVarRange.toNat ≤ k ∧ ∀ e ∈ es, (Data.mkScope e.1 e.2.data).looseBVarRange.toNat ≤ k :=
  foldl_iff _ (fun a : Data => a.looseBVarRange.toNat ≤ k)
    (fun e : Nat × FExpr => (Data.mkScope e.1 e.2.data).looseBVarRange.toNat ≤ k)
    (by simp [Data.toNat_looseBVarRange_mkApp]) d es

theorem fold_scoped_looseBVarRange_lt (d : Data) (es : Array (Nat × FExpr)) (k : Nat) :
    (es.foldl (fun a e => Data.mkApp a (Data.mkScope e.1 e.2.data)) d).looseBVarRange.toNat < k ↔
      d.looseBVarRange.toNat < k ∧ ∀ e ∈ es, (Data.mkScope e.1 e.2.data).looseBVarRange.toNat < k :=
  foldl_iff _ (fun a : Data => a.looseBVarRange.toNat < k)
    (fun e : Nat × FExpr => (Data.mkScope e.1 e.2.data).looseBVarRange.toNat < k)
    (by simp [Data.toNat_looseBVarRange_mkApp]) d es

def eqCacheDepth : UInt32 := 4

abbrev EqM (ω : Type) := StateRefT (Std.HashSet (USize × USize)) (ST ω)

variable {ω : Type}

unsafe def eqSeen (a b : @& FExpr) : EqM ω Bool := do
  if isExclusiveUnsafe a || isExclusiveUnsafe b then return false
  modifyGet (·.containsThenInsert (ptrAddrUnsafe a, ptrAddrUnsafe b))

open Lean in
meta def fields (ctor : Lean.Name) : CoreM (Array (Lean.Name × Lean.Expr × Bool)) := do
  let mut type := (← getConstInfoCtor ctor).type
  let mut result := #[]
  while let .forallE n ty body _ := type do
    let binder := n == `b && [``lam, ``forallE, ``letE].contains ctor
    result := result.push (n, ty, binder)
    type := body
  return result

open Lean Elab Term Parser.Term in
set_option hygiene false in
local elab "eq_fexpr " a:ident b:ident : term <= expected => do
  let mut alts := #[]
  for name in (← getConstInfoInduct ``FExpr).ctors do
    let ctor := mkIdent name
    let fs ← fields name
    let xs := fs.map fun (n, _, _) => mkIdent (n.appendAfter "₁")
    let ys := fs.map fun (n, _, _) => mkIdent (n.appendAfter "₂")
    let mut children := #[]
    let mut tests := #[]
    for (_, ty, _) in fs, x in xs, y in ys do
      if ty.isConstOf ``FExpr then
        children := children.push (← `(eqCached false $x $y))
      else if ty.isAppOf ``Array && ty.appArg!.isConstOf ``FExpr then
        children := children.push (← `(eqArray $x $y))
      else if ty.isAppOf ``Array && ty.appArg!.isAppOf ``Prod then
        children := children.push (← `(eqScopes $x $y))
      else
        tests := tests.push (← `($x == $y))
    if [``natLit, ``strLit, ``byteArrayLit].contains name then tests := tests.reverse
    let test ← tests.foldrM (fun t r => `($t && $r)) (← `(true))
    let mut rhs ← `(pure $test)
    if name == ``app then
      rhs ← `(do
        unless ← eqCached false a₁ a₂ do return false
        eqSpine f₁ f₂)
    else
      if tests.isEmpty then children := children.reverse
      for check in children do
        rhs ← `(do
          unless ← ($check) do return false
          ($rhs))
    if !children.isEmpty then
      rhs ← `(do
        if !root && ($a).data.approxDepth > eqCacheDepth then
          if ← seen $a $b then return true
        ($rhs))
    alts := alts.push (← `(matchAltExpr| | $ctor $xs*, $ctor $ys* => $rhs))
  alts := alts.push (← `(matchAltExpr| | _, _ => pure false))
  elabTerm (← `(match $a:ident, $b:ident with $alts:matchAlt*)) expected

section

variable {m : Type → Type} [Monad m] (seen : FExpr → FExpr → m Bool)

mutual

@[specialize] unsafe def eqCached (root : Bool) (a b : @& FExpr) : m Bool := do
  if ptrAddrUnsafe a == ptrAddrUnsafe b then return true
  if a.data != b.data then return false
  if a.ctorIdx != b.ctorIdx then return false
  eq_fexpr a b

@[specialize] unsafe def eqArrayFrom (xs ys : @& Array FExpr) : Nat → m Bool
  | 0 => pure true
  | i + 1 => do
    unless ← eqCached false xs[i]! ys[i]! do return false
    eqArrayFrom xs ys i

@[specialize] unsafe def eqArray (xs ys : @& Array FExpr) : m Bool := do
  if ptrAddrUnsafe xs == ptrAddrUnsafe ys then return true
  unless xs.size == ys.size do return false
  eqArrayFrom xs ys xs.size

@[specialize] unsafe def eqScopes (xs ys : @& Array (Nat × FExpr)) : m Bool := do
  if ptrAddrUnsafe xs == ptrAddrUnsafe ys then return true
  unless xs.size == ys.size do return false
  for (i, x) in xs, (j, y) in ys do
    unless i == j do return false
    unless ← eqCached false x y do return false
  return true

@[specialize] unsafe def eqSpine : (@& FExpr) → (@& FExpr) → m Bool
  | e₁@(.app f₁ a₁), e₂@(.app f₂ a₂) => do
    if ptrAddrUnsafe e₁ == ptrAddrUnsafe e₂ then return true
    unless ← eqCached false a₁ a₂ do return false
    eqSpine f₁ f₂
  | .app _ _, _ => pure false
  | f₁, f₂ => eqCached false f₁ f₂

end

end

unsafe def decEqShared (a b : FExpr) : Decidable (a = b) :=
  if ptrEq a b then isTrue lcProof
  else if a.data != b.data then isFalse lcProof
  else
    let same : Bool :=
      if a.data.approxDepth ≤ eqCacheDepth then
        eqCached (m := Id) (fun _ _ => false) true a b
      else runST fun _ => (eqCached eqSeen true a b).run' ∅
    if same then isTrue lcProof else isFalse lcProof

@[implemented_by decEqShared]
def decEq (a b : FExpr) : Decidable (a = b) :=
  if hh : a.data.hash ≠ b.data.hash then isFalse fun e => hh (e ▸ rfl)
  else by
    clear hh
    revert b
    induction a using FExpr.rec
        (motive_2 := fun xs => ∀ ys, Decidable (xs = ys))
        (motive_3 := fun xs => ∀ ys, Decidable (xs = ys))
        (motive_4 := fun xs => ∀ ys, Decidable (xs = ys))
        (motive_5 := fun xs => ∀ ys, Decidable (xs = ys))
        (motive_6 := fun xs => ∀ ys, Decidable (xs = ys))
    repeat' exact fun y => by cases y <;> simp only [Prod.mk.injEq, app.injEq, bvar.injEq,
      byteArrayLit.injEq, const.injEq, ctor.injEq, forallE.injEq, fvar.injEq, ind.injEq, lam.injEq,
      letE.injEq, natLit.injEq, proj.injEq, quot.injEq, quotInd.injEq, quotLift.injEq,
      quotMk.injEq, recr.injEq, reduceCtorEq, sort.injEq, strLit.injEq] <;> infer_instance
    repeat' (next ys => cases ys <;> simp only [Array.mk.injEq, List.cons.injEq,
      List.nil_eq, reduceCtorEq] <;> infer_instance)

def ptrEq (fe₁ fe₂ : FExpr) : Bool :=
  unsafe _root_.ptrEq fe₁ fe₂

instance : DecidableEq FExpr := decEq

instance : Hashable FExpr := ⟨fun e => e.data.hash⟩

end FExpr

abbrev minorIndex (ι : IndSig) (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) : Fin (Fin.sum ι.nctors) :=
  Fin.encodeSigma ι.nctors ⟨t, c⟩

structure FBlockElim.Bounds (q : FBlockElim) (ι : IndSig) (m k : Nat) : Prop where
  motives : ∀ s : Fin ι.nsorts, q.motiveStart + s.val < m
  minors : ∀ s c, q.minorStart + (minorIndex ι s c).val < k
  rows : ∀ s c, (minorIndex ι s c).val < q.fields.size
  fields : ∀ s c, (q.fields[(minorIndex ι s c).val]'(rows s c)).size = (ι.ctors s c).nposFields

namespace FBlockElim.Bounds

variable {q : FBlockElim} {ι : IndSig} {m k : Nat}

def motive (h : q.Bounds ι m k) (s : Fin ι.nsorts) : Fin m :=
  ⟨_, h.motives s⟩

def minor (h : q.Bounds ι m k) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Fin k :=
  ⟨_, h.minors s c⟩

def field (h : q.Bounds ι m k) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields) : FFieldElim :=
  (q.fields[(minorIndex ι s c).val]'(h.rows s c))[j.cast (h.fields s c).symm]

end FBlockElim.Bounds

mutual

judgement FBlockElim.Denotes {ζ : Sigs} {ℓ m k : Nat} (u : Level ℓ) :
    {n : Nat} → (Fin m → Expr ζ ℓ n) → (Fin k → Expr ζ ℓ n) → FBlockElim → {ι : IndSig} →
    (Fin ι.nsorts → Expr ζ ℓ n) →
    ((s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n) →
    ((s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
      FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)) → Prop where

  ∀ s, ms (h.motive s) = ms' s
  ∀ s c, cs (h.minor s c) = cs' s c
  ∀ s c j, FFieldElim.Denotes u (fun i => (ms i).wkN (ι.ctors s c).nfields)
    (fun i => (cs i).wkN (ι.ctors s c).nfields) (h.field s c j) (qs' s c j)
  ──────────────────── intro {n} {ms : Fin m → Expr ζ ℓ n} {cs : Fin k → Expr ζ ℓ n}
    {q : FBlockElim} {ι : IndSig} {ms' : Fin ι.nsorts → Expr ζ ℓ n}
    {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {qs' : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
      FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)} (h : q.Bounds ι m k)
  FBlockElim.Denotes u ms cs q ms' cs' qs'

judgement FFieldElim.Denotes {ζ : Sigs} {ℓ m k : Nat} (u : Level ℓ) :
    {n : Nat} → (Fin m → Expr ζ ℓ n) → (Fin k → Expr ζ ℓ n) → FFieldElim →
    {α : IndArity} → {d : FieldSig α} → FieldElim ζ ℓ n d → Prop where

  ──────────────────── skip {n} {ms : Fin m → Expr ζ ℓ n} {cs : Fin k → Expr ζ ℓ n}
    {α} {d : FieldSig α}
  FFieldElim.Denotes u ms cs .skip (.skip (d := d))

  FFieldElim.Denotes u (fun i => (ms i).wk) (fun i => (cs i).wk) q q'
  ──────────────────── pi {n} {ms : Fin m → Expr ζ ℓ n} {cs : Fin k → Expr ζ ℓ n} {α}
    {d : FieldSig α} {q} {q' : FieldElim ζ ℓ (n + 1) d}
  FFieldElim.Denotes u ms cs (.pi q) (.pi q')

  ──────────────────── leaf {n} {ms : Fin m → Expr ζ ℓ n} {cs : Fin k → Expr ζ ℓ n}
    {α : IndArity} {s : Fin α.nsorts}
  FFieldElim.Denotes u ms cs .leaf (.leaf (s := s))

  ──────────────────── input {n} {ms : Fin m → Expr ζ ℓ n} {cs : Fin k → Expr ζ ℓ n}
    {α : IndArity} {i : Fin α.nnestables}
  FFieldElim.Denotes u ms cs .input (.input (i := i))

  FBlockElim.Denotes u ms cs ⟨a, b, qs⟩ (ι := ⟨κ, fields⟩) ms' cs' qs'
  ∀ i, FFieldElim.Denotes u (fun j => (ms j).wkN (κ.arity i)) (fun j => (cs j).wkN (κ.arity i))
    es[i.cast hs.symm] (es' i)
  ──────────────────── nested {n} {ms : Fin m → Expr ζ ℓ n} {cs : Fin k → Expr ζ ℓ n}
    {α κ : IndArity} {fields} {t : Fin κ.nsorts} {ds : Fin κ.nnestables → FieldSig α}
    {a b qs} {es : Array FFieldElim}
    {ms' : Fin κ.nsorts → Expr ζ ℓ n}
    {cs' : (s : Fin κ.nsorts) → Fin (κ.nctors s) → Expr ζ ℓ n}
    {qs' : (s : Fin κ.nsorts) → (c : Fin (κ.nctors s)) → (j : Fin (κ.ctors s c).nposFields) →
      FieldElim ζ ℓ (n + (κ.ctors s c).nfields) (fields s c j)}
    {es' : (i : Fin κ.nnestables) → FieldElim ζ ℓ (n + κ.arity i) (ds i)}
    (hs : es.size = κ.nnestables)
  FFieldElim.Denotes u ms cs (.nested a b qs es)
    (.nested (t := t) ⟨u, ms', cs', qs'⟩ es')

end

theorem FBlockElim.Denotes.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ≤ ζ₂)
    {ℓ n m k : Nat} {u : Level ℓ} {ms : Fin m → Expr ζ₁ ℓ n} {cs : Fin k → Expr ζ₁ ℓ n}
    {q : FBlockElim} {ι : IndSig}
    {ms' : Fin ι.nsorts → Expr ζ₁ ℓ n} {cs' : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₁ ℓ n}
    {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
      FieldElim ζ₁ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (h : FBlockElim.Denotes u ms cs q ms' cs' qs) :
    FBlockElim.Denotes u (fun i => (ms i).map pre) (fun i => (cs i).map pre) q
      (fun s => (ms' s).map pre) (fun s c => (cs' s c).map pre)
      (fun s c j => (qs s c j).map pre) := by
  induction h using FBlockElim.Denotes.rec
    (motive_2 := fun {_} ms cs q {_ _} q' _ =>
      FFieldElim.Denotes u (fun i => (ms i).map pre) (fun i => (cs i).map pre) q (q'.map pre)) with
  | intro h hm hc _ ih =>
    exact ⟨h, fun s => by rw [hm s], fun s c => by rw [hc s c],
      fun s c j => by simpa using ih s c j⟩
  | skip => exact .skip
  | pi _ ih => exact .pi (by simpa using ih)
  | leaf => exact .leaf
  | input => exact .input
  | nested hs _ _ ihq ihe =>
    exact .nested hs ihq (fun i => by simpa using ihe i)

namespace FExpr

def nat (n : Nat) : FExpr :=
  .ind n 0 #[] #[] #[] #[]

def zero (n : Nat) : FExpr :=
  .ctor n 0 0 #[] #[] #[] #[] #[]

def succ (n : Nat) (fe : FExpr) : FExpr :=
  .ctor n 0 1 #[] #[] #[] #[] #[fe]

def bool (b : Nat) : FExpr :=
  .ind b 0 #[] #[] #[] #[]

def boolLit (b : Nat) : Bool → FExpr
  | false => .ctor b 0 0 #[] #[] #[] #[] #[]
  | true => .ctor b 0 1 #[] #[] #[] #[] #[]

def char (c : Nat) : FExpr :=
  .ind c 0 #[] #[] #[] #[]

def op₁ (pos : Nat) (fe : FExpr) : FExpr :=
  .app (.const pos #[]) fe

def op₂ (pos : Nat) (fe₁ fe₂ : FExpr) : FExpr :=
  .appList (.const pos #[]) [fe₁, fe₂]

def natArrow (n : Nat) : FExpr :=
  .forallE (nat n) (nat n)

def natArrow₂ (n : Nat) : FExpr :=
  .forallE (nat n) (natArrow n)

def string (P : StrPos) : FExpr :=
  .ind P.string 0 #[] #[] #[] #[]

def charList (P : StrPos) : List Char → FExpr
  | [] => .ctor P.list 0 0 #[.zero] #[] #[(0, FExpr.char P.char)] #[] #[]
  | c :: cs =>
    .ctor P.list 0 1 #[.zero] #[] #[(0, FExpr.char P.char)] #[]
      #[op₁ P.ofNat (.natLit P.nat c.toNat), charList P cs]

def strLitExpand (P : StrPos) (str : String) : FExpr :=
  op₁ P.ofList (charList P str.toList)

def uint8 (P : ByteArrayPos) : FExpr :=
  .ind P.uint8 0 #[] #[] #[] #[]

def listUInt8 (P : ByteArrayPos) : FExpr :=
  .ind P.list 0 #[.zero] #[] #[(0, uint8 P)] #[]

def byteNil (P : ByteArrayPos) : FExpr :=
  .ctor P.list 0 0 #[.zero] #[] #[(0, uint8 P)] #[] #[]

def byteCons (P : ByteArrayPos) (b bs : FExpr) : FExpr :=
  .ctor P.list 0 1 #[.zero] #[] #[(0, uint8 P)] #[] #[op₁ P.ofNat b, bs]

def byteListExpand (P : ByteArrayPos) (bs : List UInt8) : FExpr :=
  bs.foldr (fun b t => byteCons P (.natLit P.nat b.toNat) t) (byteNil P)

def byteArrayMk (P : ByteArrayPos) (bs : FExpr) : FExpr :=
  .ctor P.byteArray 0 0 #[] #[] #[] #[.ctor P.array 0 0 #[.zero] #[] #[(0, uint8 P)] #[] #[bs]] #[]

def byteArray (P : ByteArrayPos) : FExpr :=
  .ind P.byteArray 0 #[] #[] #[] #[]

def byteArrayLitExpand (P : ByteArrayPos) (bs : ByteArray) : FExpr :=
  byteArrayMk P (byteListExpand P bs.data.toList)

judgement Denotes {ℓ : Nat} {ζ : Sigs} (E : Env ζ) :
    (k : Nat) → (fe : FExpr) → {n : Nat} → (e : Expr ζ ℓ n) → Prop where

  j < k
  ──────────────────── bvar {n k i j : Nat} (hi : i + j + 1 = n)
  Denotes E k (.bvar j) (.var ⟨i, by omega⟩ : Expr ζ ℓ n)

  ──────────────────── fvar {n k i : Nat} (hi : i + k < n)
  Denotes E k (.fvar i) (.var ⟨i, by omega⟩ : Expr ζ ℓ n)

  FLevel.Denotes l l'
  ──────────────────── sort {n k : Nat} {l : FLevel} {l' : RawLevel ℓ}
  Denotes E k (.sort l) (.sort ⟦l'⟧ : Expr ζ ℓ n)

  ζ.lookup pos = some ⟨.const kind nlevels, η⟩
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  ──────────────────── const {n k pos : Nat} {kind : ConstKind} {nlevels : Nat}
    {η : Head ζ (.const kind nlevels)} {ls : Array FLevel} {ls' : Fin nlevels → RawLevel ℓ}
    (hls : ls.size = nlevels)
  Denotes E k (.const pos ls) (.const η (⟦ls' ·⟧) : Expr ζ ℓ n)

  ζ.lookup pos = some ⟨.inductive ι, η⟩
  s'.val = s
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  ∀ p, Denotes E k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)
  ∀ i : Fin ι.nnestables, (as[i.val]'(has.symm ▸ i.isLt)).1 = ι.arity i
  ∀ i, Denotes E (k + ι.arity i) (as[i.val]'(has.symm ▸ i.isLt)).2 (as' i)
  ∀ i, Denotes E k (is[i.val]'(his.symm ▸ i.isLt)) (is' i)
  ──────────────────── ind {n k pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s' : Fin ι.nsorts} {ls : Array FLevel} {ls' : Fin ι.nlevels → RawLevel ℓ}
    {ps is : Array FExpr} {ps' : Fin ι.nparams → Expr ζ ℓ n}
    {as : Array (Nat × FExpr)} {as' : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is' : Fin (ι.nindices s') → Expr ζ ℓ n} (hls : ls.size = ι.nlevels)
    (hps : ps.size = ι.nparams) (has : as.size = ι.nnestables) (his : is.size = ι.nindices s')
  Denotes E k (.ind pos s ls ps as is) (.ind η s' (⟦ls' ·⟧) ps' as' is')

  ζ.lookup pos = some ⟨.inductive ι, η⟩
  s'.val = s
  c'.val = c
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  ∀ p, Denotes E k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)
  ∀ i : Fin ι.nnestables, (as[i.val]'(has.symm ▸ i.isLt)).1 = ι.arity i
  ∀ i, Denotes E (k + ι.arity i) (as[i.val]'(has.symm ▸ i.isLt)).2 (as' i)
  ∀ i, Denotes E k (fds[i.val]'(hfds.symm ▸ i.isLt)) (fds' i)
  ∀ i, Denotes E k (posFds[i.val]'(hposFds.symm ▸ i.isLt)) (posFds' i)
  ──────────────────── ctor {n k pos s c : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s' : Fin ι.nsorts} {c' : Fin (ι.nctors s')} {ls : Array FLevel}
    {ls' : Fin ι.nlevels → RawLevel ℓ} {ps fds posFds : Array FExpr}
    {as : Array (Nat × FExpr)} {as' : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {ps' : Fin ι.nparams → Expr ζ ℓ n} {fds' : Fin (ι.ctors s' c').nfields → Expr ζ ℓ n}
    {posFds' : Fin (ι.ctors s' c').nposFields → Expr ζ ℓ n} (hls : ls.size = ι.nlevels)
    (hps : ps.size = ι.nparams) (has : as.size = ι.nnestables)
    (hfds : fds.size = (ι.ctors s' c').nfields) (hposFds : posFds.size = (ι.ctors s' c').nposFields)
  Denotes E k (.ctor pos s c ls ps as fds posFds)
    (.ctor η s' c' (⟦ls' ·⟧) ps' as' fds' posFds')

  ζ.lookup pos = some ⟨.inductive ι, η⟩
  s'.val = s
  ∀ i, FLevel.Denotes (ls[i.val]'(hls.symm ▸ i.isLt)) (ls' i)
  FLevel.Denotes l l'
  ∀ p, Denotes E k (ps[p.val]'(hps.symm ▸ p.isLt)) (ps' p)
  ∀ i : Fin ι.nnestables, (as[i.val]'(has.symm ▸ i.isLt)).1 = ι.arity i
  ∀ i, Denotes E (k + ι.arity i) (as[i.val]'(has.symm ▸ i.isLt)).2 (as' i)
  ∀ i, FLevel.Denotes (vs[i.val]'(hvs.symm ▸ i.isLt)) (vs' i)
  ∀ i : Fin ι.nnestables, (preds[i.val]'(hpreds.symm ▸ i.isLt)).1 = ι.arity i + 1
  ∀ i, Denotes E (k + ι.arity i + 1) (preds[i.val]'(hpreds.symm ▸ i.isLt)).2 (preds' i)
  ∀ i : Fin ι.nnestables, (secs[i.val]'(hsecs.symm ▸ i.isLt)).1 = ι.arity i + 1
  ∀ i, Denotes E (k + ι.arity i + 1) (secs[i.val]'(hsecs.symm ▸ i.isLt)).2 (secs' i)
  ∀ i, Denotes E k ms[i] (ms' i)
  ∀ i, Denotes E k mins[i] (mins' i)
  FBlockElim.Denotes ⟦l'⟧ ms' mins' qs ms₀ mins₀ qs'
  ∀ i, Denotes E k (is[i.val]'(his.symm ▸ i.isLt)) (is' i)
  Denotes E k maj maj'
  ──────────────────── recr {n k pos s : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s' : Fin ι.nsorts} {ls : Array FLevel} {ls' : Fin ι.nlevels → RawLevel ℓ} {l : FLevel}
    {l' : RawLevel ℓ} {ps ms mins is : Array FExpr} {maj : FExpr}
    {ps' : Fin ι.nparams → Expr ζ ℓ n}
    {as : Array (Nat × FExpr)} {as' : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {vs : Array FLevel} {vs' : Fin ι.nnestables → RawLevel ℓ}
    {preds secs : Array (Nat × FExpr)}
    {preds' secs' : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i + 1)}
    {ms' : Fin ms.size → Expr ζ ℓ n} {mins' : Fin mins.size → Expr ζ ℓ n} {qs : FBlockElim}
    {ms₀ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₀ : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
    {qs' : (t : Fin ι.nsorts) → (c : Fin (ι.nctors t)) → (j : Fin (ι.ctors t c).nposFields) →
      FieldElim ζ ℓ (n + (ι.ctors t c).nfields) (ι.fields t c j)}
    {is' : Fin (ι.nindices s') → Expr ζ ℓ n} {maj' : Expr ζ ℓ n} (hls : ls.size = ι.nlevels)
    (hps : ps.size = ι.nparams) (has : as.size = ι.nnestables) (hvs : vs.size = ι.nnestables)
    (hpreds : preds.size = ι.nnestables) (hsecs : secs.size = ι.nnestables)
    (his : is.size = ι.nindices s')
  Denotes E k (.recr pos s ls ps as vs preds secs l ms mins qs is maj)
    (.recr η s' (⟦ls' ·⟧) ps' as' (⟦vs' ·⟧) preds' secs' ⟨⟦l'⟧, ms₀, mins₀, qs'⟩ is' maj')

  ζ.lookup pos = some ⟨.init_quot, η⟩
  FLevel.Denotes l l'
  Denotes E k α α'
  Denotes E k r r'
  ──────────────────── quot {n k pos : Nat} {η : Head ζ .init_quot} {l : FLevel} {l' : RawLevel ℓ}
    {α r : FExpr} {α' r' : Expr ζ ℓ n}
  Denotes E k (.quot pos l α r) (.quot η ⟦l'⟧ α' r')

  ζ.lookup pos = some ⟨.init_quot, η⟩
  FLevel.Denotes l l'
  Denotes E k α α'
  Denotes E k r r'
  Denotes E k a a'
  ──────────────────── quotMk {n k pos : Nat} {η : Head ζ .init_quot} {l : FLevel} {l' : RawLevel ℓ}
    {α r a : FExpr} {α' r' a' : Expr ζ ℓ n}
  Denotes E k (.quotMk pos l α r a) (.quotMk η ⟦l'⟧ α' r' a')

  ζ.lookup pos = some ⟨.init_quot, η⟩
  FLevel.Denotes l₁ l₁'
  FLevel.Denotes l₂ l₂'
  Denotes E k α α'
  Denotes E k r r'
  Denotes E k β β'
  Denotes E k f f'
  Denotes E k h h'
  Denotes E k a a'
  ──────────────────── quotLift {n k pos : Nat} {η : Head ζ .init_quot} {l₁ l₂ : FLevel}
    {l₁' l₂' : RawLevel ℓ} {α r β f h a : FExpr} {α' r' β' f' h' a' : Expr ζ ℓ n}
  Denotes E k (.quotLift pos l₁ l₂ α r β f h a) (.quotLift η ⟦l₁'⟧ ⟦l₂'⟧ α' r' β' f' h' a')

  ζ.lookup pos = some ⟨.init_quot, η⟩
  FLevel.Denotes l l'
  Denotes E k α α'
  Denotes E k r r'
  Denotes E k β β'
  Denotes E k f f'
  Denotes E k a a'
  ──────────────────── quotInd {n k pos : Nat} {η : Head ζ .init_quot} {l :
    FLevel} {l' : RawLevel ℓ}
    {α r β f a : FExpr} {α' r' β' f' a' : Expr ζ ℓ n}
  Denotes E k (.quotInd pos l α r β f a) (.quotInd η ⟦l'⟧ α' r' β' f' a')

  Denotes E k e e'
  ──────────────────── proj {n k pos s idx : Nat} {e : FExpr} {e' : Expr ζ ℓ n}
  Denotes E k (.proj pos s idx e) (.proj idx e')

  Denotes E k f f'
  Denotes E k a a'
  ──────────────────── app {n k : Nat} {f a : FExpr} {f' a' : Expr ζ ℓ n}
  Denotes E k (.app f a) (.app f' a')

  Denotes E k t t'
  Denotes E (k + 1) b b'
  ──────────────────── lam {n k : Nat} {t b : FExpr} {t' : Expr ζ ℓ n} {b' : Expr ζ ℓ (n + 1)}
  Denotes E k (.lam t b) (.lam t' b')

  Denotes E k t t'
  Denotes E (k + 1) b b'
  ──────────────────── forallE {n k : Nat} {t b : FExpr} {t' : Expr ζ ℓ n}
    {b' : Expr ζ ℓ (n + 1)}
  Denotes E k (.forallE t b) (.forallE t' b')

  Denotes E k t t'
  Denotes E k v v'
  Denotes E (k + 1) b b'
  ──────────────────── letE {n k : Nat} {t v b : FExpr} {t' v' : Expr ζ ℓ n}
    {b' : Expr ζ ℓ (n + 1)}
  Denotes E k (.letE t v b) (.letE t' v' b')

  ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩
  ──────────────────── natLit {n k num p : Nat} {ηNat : Head ζ (.inductive Nat.sig)}
  Denotes E k (.natLit p num) (Expr.natLit ηNat num : Expr ζ ℓ n)

  ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩
  ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩
  ζ.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩
  ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩
  ζ.lookup P.ofList = some ⟨.const .def 0, ηOfList⟩
  ──────────────────── strLit {n k : Nat} {str : String} {P : StrPos}
    {ηNat : Head ζ (.inductive Nat.sig)}
    {ηList : Head ζ (.inductive List.sig)}
    {ηChar : Head ζ (.inductive Char.sig)} {ηOfNat ηOfList : Head ζ (.const .def 0)}
  Denotes E k (.strLit P str)
    (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ n)

  ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩
  ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩
  ζ.lookup P.uint8 = some ⟨.inductive .singleField, ηUInt8⟩
  ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩
  ζ.lookup P.array = some ⟨.inductive Array.sig, ηArray⟩
  ζ.lookup P.byteArray = some ⟨.inductive .singleField, ηByteArray⟩
  ──────────────────── byteArrayLit {n k : Nat} {bs : ByteArray} {P : ByteArrayPos}
    {ηNat : Head ζ (.inductive Nat.sig)}
    {ηList : Head ζ (.inductive List.sig)}
    {ηUInt8 : Head ζ (.inductive .singleField)} {ηOfNat : Head ζ (.const .def 0)}
    {ηArray : Head ζ (.inductive Array.sig)} {ηByteArray : Head ζ (.inductive .singleField)}
  Denotes E k (.byteArrayLit P bs)
    (Expr.byteArrayLit ηNat ηList ηUInt8 ηOfNat ηArray ηByteArray bs : Expr ζ ℓ n)

theorem Denotes.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : Env.Prefix E₁ E₂) {ℓ n k : Nat} {fe : FExpr} {e : Expr ζ₁ ℓ n} :
    Denotes E₁ k fe e →
    Denotes E₂ k fe (e.map pre.sigs) := by
  intro h
  induction h <;> simp only [map_simps] <;> constructor <;>
    solve_by_elim only [*, Sigs.lookup_map pre.sigs, FBlockElim.Denotes.map pre.sigs]

variable {ζ : Sigs} {E : Env ζ} {ℓ n k num : Nat}
  {ηNat : Head ζ (.inductive Nat.sig)}
  {ηBool : Head ζ (.inductive Bool.sig)}
  {ηList : Head ζ (.inductive List.sig)}
  {ηChar : Head ζ (.inductive Char.sig)}
  {ηOfNat ηOfList : Head ζ (.const .def 0)}
  {pos : Nat} {kind : ConstKind} {ηOp : Head ζ (.const kind 0)}

theorem Denotes.nat {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E k (FExpr.nat p) (Expr.nat ηNat : Expr ζ ℓ n) := by
  rw [Expr.nat, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ind rfl rfl rfl rfl hη rfl nofun nofun nofun nofun nofun

theorem Denotes.boolType {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Bool.sig, ηBool⟩) :
    Denotes E k (FExpr.bool p) (Expr.bool ηBool : Expr ζ ℓ n) := by
  rw [Expr.bool, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ind rfl rfl rfl rfl hη rfl nofun nofun nofun nofun nofun

theorem Denotes.zero {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E k (FExpr.zero p) (Expr.zero ηNat : Expr ζ ℓ n) := by
  rw [Expr.zero, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ctor rfl rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun nofun nofun

theorem Denotes.succ {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩)
    {fe : FExpr} {e : Expr ζ ℓ n} :
    Denotes E k fe e →
    Denotes E k (FExpr.succ p fe) (Expr.succ ηNat e) := by
  intro h
  rw [Expr.succ, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ctor rfl rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun nofun fun ⟨0, _⟩ => h

theorem Denotes.succLit {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E k (FExpr.succ p (.natLit p num)) (Expr.natLit ηNat (num + 1) : Expr ζ ℓ n) :=
  Denotes.succ hη (.natLit hη)

theorem Denotes.boolLit {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Bool.sig, ηBool⟩) :
    (b : Bool) →
    Denotes E k (FExpr.boolLit p b) (Expr.boolLit ηBool b : Expr ζ ℓ n) := by
  intro b
  cases b with
  | false =>
    rw [Expr.boolLit, Expr.boolFalse, Fin.emptyFun ![] (⟦![] ·⟧)]
    exact .ctor rfl rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun nofun nofun
  | true =>
    rw [Expr.boolLit, Expr.boolTrue, Fin.emptyFun ![] (⟦![] ·⟧)]
    exact .ctor rfl rfl rfl rfl rfl hη rfl rfl nofun nofun nofun nofun nofun nofun

theorem Denotes.const₀ (hη : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩) :
    Denotes E k (.const pos #[]) (.const ηOp ![] : Expr ζ ℓ n) := by
  rw [Fin.emptyFun ![] (⟦![] ·⟧)]
  exact Denotes.const rfl hη nofun

theorem Denotes.op₁ (hη : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {fe : FExpr} {e : Expr ζ ℓ n} :
    Denotes E k fe e →
    Denotes E k (FExpr.op₁ pos fe) (Expr.op₁ ηOp e) :=
  fun h => .app (Denotes.const₀ hη) h

theorem Denotes.op₂ (hη : ζ.lookup pos = some ⟨.const kind 0, ηOp⟩)
    {fe₁ fe₂ : FExpr} {e₁ e₂ : Expr ζ ℓ n} :
    Denotes E k fe₁ e₁ →
    Denotes E k fe₂ e₂ →
    Denotes E k (FExpr.op₂ pos fe₁ fe₂) (Expr.op₂ ηOp e₁ e₂) :=
  fun h₁ h₂ => .app (.app (Denotes.const₀ hη) h₁) h₂

theorem Denotes.charType {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Char.sig, ηChar⟩) :
    Denotes E k (FExpr.char p) (Expr.char ηChar : Expr ζ ℓ n) := by
  rw [Expr.char, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ind rfl rfl rfl rfl hη rfl nofun nofun nofun nofun nofun

variable {ηUInt8 : Head ζ (.inductive .singleField)}

theorem Denotes.uint8 {P : ByteArrayPos}
    (hu : ζ.lookup P.uint8 = some ⟨.inductive .singleField, ηUInt8⟩) :
    Denotes E k (FExpr.uint8 P) (Expr.uint8 ηUInt8 : Expr ζ ℓ n) := by
  rw [Expr.uint8, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ind rfl rfl rfl rfl hu rfl nofun nofun nofun nofun nofun

theorem Denotes.listUInt8 {P : ByteArrayPos}
    (hl : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hu : ζ.lookup P.uint8 = some ⟨.inductive .singleField, ηUInt8⟩) :
    Denotes E k (FExpr.listUInt8 P) (Expr.list ηList .zero (Expr.uint8 ηUInt8) : Expr ζ ℓ n) := by
  rw [Expr.list, Expr.charListLevels]
  exact .ind rfl rfl rfl rfl hl rfl (fun ⟨0, _⟩ => .zero) nofun
    (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ => .uint8 hu) nofun

theorem Denotes.byteListExpand {P : ByteArrayPos}
    (hn : ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩)
    (hl : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hu : ζ.lookup P.uint8 = some ⟨.inductive .singleField, ηUInt8⟩)
    (ho : ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩) (bs : List UInt8) :
    Denotes E k (FExpr.byteListExpand P bs)
      (Expr.byteList ηNat ηList ηUInt8 ηOfNat bs : Expr ζ ℓ n) := by
  induction bs with
  | nil =>
    rw [Expr.byteList, Expr.listNil, Expr.charListLevels]
    exact .ctor rfl rfl rfl rfl rfl hl rfl rfl (fun ⟨0, _⟩ => .zero) nofun
      (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ => .uint8 hu) nofun nofun
  | cons b bs ih =>
    rw [Expr.byteList, Expr.listCons, Expr.charListLevels]
    exact .ctor rfl rfl rfl rfl rfl hl rfl rfl (fun ⟨0, _⟩ => .zero) nofun
      (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ => .uint8 hu) nofun
      (fun
        | ⟨0, _⟩ => Denotes.op₁ ho (.natLit hn)
        | ⟨1, _⟩ => ih)

variable {ηArray : Head ζ (.inductive Array.sig)} {ηByteArray : Head ζ (.inductive .singleField)}

theorem Denotes.byteArray {P : ByteArrayPos}
    (hb : ζ.lookup P.byteArray = some ⟨.inductive .singleField, ηByteArray⟩) :
    Denotes E k (FExpr.byteArray P) (Expr.byteArray ηByteArray : Expr ζ ℓ n) := by
  rw [Expr.byteArray, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ind rfl rfl rfl rfl hb rfl nofun nofun nofun nofun nofun

theorem Denotes.byteArrayMk {P : ByteArrayPos} {bs : FExpr} {e : Expr ζ ℓ n}
    (hu : ζ.lookup P.uint8 = some ⟨.inductive .singleField, ηUInt8⟩)
    (ha : ζ.lookup P.array = some ⟨.inductive Array.sig, ηArray⟩)
    (hb : ζ.lookup P.byteArray = some ⟨.inductive .singleField, ηByteArray⟩)
    (hd : Denotes E k bs e) :
    Denotes E k (FExpr.byteArrayMk P bs) (Expr.byteArrayMk ηUInt8 ηArray ηByteArray e) := by
  rw [Expr.byteArrayMk, Expr.charListLevels, Fin.emptyFun ![] (⟦![] ·⟧)]
  exact .ctor rfl rfl rfl rfl rfl hb rfl rfl nofun nofun nofun nofun
    (fun ⟨0, _⟩ => .ctor rfl rfl rfl rfl rfl ha rfl rfl (fun ⟨0, _⟩ => .zero) nofun
      (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ => .uint8 hu) nofun (fun ⟨0, _⟩ => hd)) nofun

theorem Denotes.ofByteArrayLit {P : ByteArrayPos} {bs : ByteArray} {e : Expr ζ ℓ n} :
    Denotes E k (.byteArrayLit P bs) e →
    Denotes E k (FExpr.byteArrayLitExpand P bs) e := by
  intro hd
  have .byteArrayLit hn hl hu ho ha hb := hd
  exact .byteArrayMk hu ha hb (.byteListExpand hn hl hu ho _)

theorem Denotes.charList {P : StrPos}
    (hNat : ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩)
    (hList : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩)
    (hOfNat : ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩) :
    (cs : List Char) →
    Denotes E k (FExpr.charList P cs)
      (Expr.charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ n) := by
  intro cs
  induction cs with
  | nil =>
    rw [Expr.charList_nil]
    exact .ctor rfl rfl rfl rfl rfl hList rfl rfl
      (fun ⟨0, _⟩ => .zero) nofun (fun ⟨0, _⟩ => rfl)
      (fun ⟨0, _⟩ => Denotes.charType hChar) nofun nofun
  | cons c cs ih =>
    rw [Expr.charList_cons]
    exact .ctor rfl rfl rfl rfl rfl hList rfl rfl
      (fun ⟨0, _⟩ => .zero) nofun (fun ⟨0, _⟩ => rfl)
      (fun ⟨0, _⟩ => Denotes.charType hChar) nofun
      (fun
        | ⟨0, _⟩ => Denotes.op₁ hOfNat (.natLit hNat)
        | ⟨1, _⟩ => ih)

theorem Denotes.strLitExpand {P : StrPos}
    (hNat : ζ.lookup P.nat = some ⟨.inductive Nat.sig, ηNat⟩)
    (hList : ζ.lookup P.list = some ⟨.inductive List.sig, ηList⟩)
    (hChar : ζ.lookup P.char = some ⟨.inductive Char.sig, ηChar⟩)
    (hOfNat : ζ.lookup P.ofNat = some ⟨.const .def 0, ηOfNat⟩)
    (hOfList : ζ.lookup P.ofList = some ⟨.const .def 0, ηOfList⟩) (str : String) :
    Denotes E k (FExpr.strLitExpand P str)
      (Expr.strLit ηNat ηList ηChar ηOfNat ηOfList str : Expr ζ ℓ n) :=
  Denotes.op₁ hOfList (Denotes.charList hNat hList hChar hOfNat str.toList)

theorem Denotes.ofStrLit {P : StrPos} {str : String} {e : Expr ζ ℓ n} :
    Denotes E k (.strLit P str) e →
    Denotes E k (FExpr.strLitExpand P str) e
  | .strLit hηNat hηList hηChar hηOfNat hηOfList =>
      .strLitExpand hηNat hηList hηChar hηOfNat hηOfList str

theorem Denotes.natArrow {p : Nat} (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E k (FExpr.natArrow p) (Expr.natToNat ηNat : Expr ζ ℓ n) :=
  .forallE (Denotes.nat hη) (Denotes.nat hη)

theorem Denotes.natArrow₂ {p : Nat}
    (hη : ζ.lookup p = some ⟨.inductive Nat.sig, ηNat⟩) :
    Denotes E k (FExpr.natArrow₂ p) (Expr.natToNatToNat ηNat : Expr ζ ℓ n) :=
  .forallE (Denotes.nat hη) (Denotes.natArrow hη)

end FExpr

end Metalean.Checker.UnsafeFast
