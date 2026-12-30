/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Arena.WF
public import Metalean.Checker.Acceleration.Literal.Basic
public import Metalean.Checker.Frontend.Elimination
public import Metalean.Data.PArray

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)

structure FRule where
  ctor : Nat
  nfields : Nat
  rhs : ExprRef
  minor : Nat
  hypotheses : Array ExprRef

structure FRecursor where
  levelParams : List Lean.Name
  numParams : Nat
  numMotives : Nat
  numMinors : Nat
  numIndices : Nat
  rules : Array FRule
  k : Bool

def FRecursor.common (r : FRecursor) : Nat :=
  r.numParams + r.numMotives + r.numMinors

structure FInductive where
  block : Nat
  sig : IndSig
  shape : Frontend.Declaration sig.nsorts
  sort : Nat
  numParams : Nat
  numIndices : Nat
  ctors : Array Nat
  hasProjections : Bool
  hasEta : Bool
  isK : Bool

inductive Scrutiny where
  | unknown
  | constant
  | argument (index : Nat)
deriving DecidableEq

inductive FDefinition.Direct where
  | none
  | ctor (owner : Nat) (fields : Array ExprRef)
  | recr (index major : Nat)
  | cases (index : Nat) (major : ExprRef) (args : Array ExprRef)

structure FDefinition where
  value : ExprRef
  lambdas : Nat
  body : ExprRef
  scrutiny : Scrutiny
  direct : FDefinition.Direct

inductive FEntry where
  | axiom
  | opaque
  | def (v : FDefinition) (hints : Export.Hints)
  | inductive (i : Nat)
  | ctor (pos nfields : Nat)
  | recr (i : Nat)
  | quot (kind : Export.QuotKind)
  | pending

structure FConst where
  name : Lean.Name
  levelParams : List Lean.Name
  type : ExprRef
  entry : FEntry

def FConst.nlevels (c : FConst) : Nat :=
  c.levelParams.length

structure FEnv where
  source : Export.Source
  names : Std.HashMap Lean.Name Nat
  decls : PArray FConst := ∅
  families : PArray FInductive := ∅
  recursors : PArray FRecursor := ∅
  nat : Option Nat := none
  succ : Option Nat := none
  add : Option Nat := none
  accel : Std.HashMap Nat (Array Nat → Option (Nat ⊕ Bool)) := ∅
  table : Frontend.Table := {}

@[inline] def FEnv.get? (F : FEnv) (pos : Nat) : Option FConst :=
  F.decls[pos]?

def FEnv.lookup (F : FEnv) (name : Lean.Name) : Option Nat := do
  let p ← F.names[name]?
  guard ((← F.get? p).name == name)
  return p

theorem FEnv.lookup_eq_some_iff {F : FEnv} {name : Lean.Name} {p : Nat} :
    F.lookup name = some p ↔
      F.names[name]? = some p ∧ ∃ c, F.get? p = some c ∧ c.name = name := by
  simp [lookup, Option.bind_eq_some_iff]

def FEnv.definitions (F : FEnv) : Export.Definitions := fun name => do
  let c ← F.get? (← F.lookup name)
  let .def v _ := c.entry | none
  return (c.levelParams, ← F.source.expr v.value)

def FEnv.inductive? (F : FEnv) (pos : Nat) : Option FInductive := do
  let .inductive i := (← F.get? pos).entry | none
  F.families[i]?

def FEnv.inductiveOf (F : FEnv) (name : Lean.Name) (ι : IndSig) (ctors : Array Lean.Name) :
    Option Nat := do
  let p ← F.lookup name
  let I ← F.inductive? p
  guard (I.sort == 0 && decide (I.sig = ι))
  guard (I.ctors == (← ctors.mapM F.lookup))
  return p

def FEnv.bool (F : FEnv) : Option Nat :=
  F.inductiveOf ``Bool Bool.sig #[``Bool.false, ``Bool.true]

def FEnv.push (F : FEnv) (c : FConst) : Option FEnv := do
  guard (F.names[c.name]? == some F.decls.size)
  return { F with decls := F.decls.push c false }

structure FEnv.Extends (G F : FEnv) : Prop where
  source : G.source.Extends F.source
  names : ∀ (name : Lean.Name) p, F.names[name]? = some p → G.names[name]? = some p
  get : ∀ p c, F.get? p = some c → G.get? p = some c
  families : ∀ (i : Nat) I, F.families[i]? = some I → G.families[i]? = some I
  recursors : ∀ (i : Nat) r, F.recursors[i]? = some r → G.recursors[i]? = some r

variable {F G : FEnv} {c : FConst}

theorem FEnv.Extends.lookup (h : G.Extends F) (name : Lean.Name) (p : Nat)
    (hp : F.lookup name = some p) : G.lookup name = some p := by
  rw [FEnv.lookup_eq_some_iff] at hp ⊢
  have ⟨hn, c, hc, he⟩ := hp
  exact ⟨h.names _ _ hn, c, h.get _ _ hc, he⟩

theorem FEnv.Extends.inductive? (h : G.Extends F) {p : Nat} {I : FInductive}
    (hp : F.inductive? p = some I) : G.inductive? p = some I := by
  have ⟨c, hc, hi⟩ := Option.bind_eq_some_iff.mp hp
  refine Option.bind_eq_some_iff.mpr ⟨c, h.get _ _ hc, ?_⟩
  split at hi
  · exact h.families _ _ hi
  cases hi

theorem FEnv.inductiveOf_eq_some_iff {name : Lean.Name} {ι : IndSig}
    {ctors : Array Lean.Name} {p : Nat} :
    F.inductiveOf name ι ctors = some p ↔
      F.lookup name = some p ∧ ∃ I, F.inductive? p = some I ∧ I.sort = 0 ∧ I.sig = ι ∧
        ctors.toList.mapM F.lookup = some I.ctors.toList := by
  simp [FEnv.inductiveOf, Option.bind_eq_some_iff, Array.mapM_eq_mapM_toList, Array.eq_toArray,
    guard, and_assoc]

theorem FEnv.Extends.inductiveOf (h : G.Extends F) {name : Lean.Name} {ι : IndSig}
    {ctors : Array Lean.Name} {p : Nat} (hp : F.inductiveOf name ι ctors = some p) :
    G.inductiveOf name ι ctors = some p := by
  have ⟨hn, I, hi, hs, hι, hc⟩ := FEnv.inductiveOf_eq_some_iff.mp hp
  refine FEnv.inductiveOf_eq_some_iff.mpr
    ⟨h.lookup _ _ hn, I, h.inductive? hi, hs, hι, ?_⟩
  exact List.mapM_eq_some_iff_forall₂.mpr ((List.mapM_eq_some_iff_forall₂.mp hc).imp h.lookup)

structure FEnv.Naturals (F : FEnv) : Prop where
  nat : ∀ p, F.nat = some p → F.inductiveOf ``Nat Nat.sig #[``Nat.zero, ``Nat.succ] = some p
  succ : F.succ = F.nat.bind fun _ => F.lookup ``Nat.succ

theorem FEnv.Naturals.mono (h : F.Naturals) (he : G.Extends F)
    (hn : G.nat = F.nat) (hs : G.succ = F.succ) : G.Naturals := by
  refine ⟨fun p hp => he.inductiveOf (h.nat p (hn.symm.trans hp)), ?_⟩
  rw [hs, h.succ, hn]
  cases hp : F.nat with
  | none => rfl
  | some p =>
    have ⟨_, _, _, _, _, hc⟩ := FEnv.inductiveOf_eq_some_iff.mp (h.nat p hp)
    have ⟨_, hq⟩ := List.exists_mapM_eq_some_iff.mp ⟨_, hc⟩ ``Nat.succ (by simp)
    exact hq.trans (he.lookup _ _ hq).symm

theorem FEnv.push_eq_some_iff :
    F.push c = some G ↔ F.names[c.name]? = some F.decls.size ∧
      { F with decls := F.decls.push c false } = G := by
  simp [FEnv.push, Option.bind_eq_some_iff]

theorem FEnv.get?_push {a c : FConst} {p : Nat} (hp : F.push c = some G) :
    G.get? p = some a ↔ F.get? p = some a ∨ p = F.decls.size ∧ c = a := by
  rcases push_eq_some_iff.mp hp with ⟨_, rfl⟩
  simp only [get?, PArray.getElem?_push]
  split
  · subst p
    simp
  simp [*]

theorem FEnv.inductive?_push {p : Nat} {I : FInductive} (hp : F.push c = some G)
    (hn : ∀ i, c.entry ≠ .inductive i) (hi : G.inductive? p = some I) :
    F.inductive? p = some I := by
  have ⟨a, ha, hi⟩ := Option.bind_eq_some_iff.mp hi
  rcases (get?_push hp).mp ha with hx | ⟨_, rfl⟩
  · rcases push_eq_some_iff.mp hp with ⟨_, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, hx, hi⟩
  split at hi
  · exact (hn _ (by assumption)).elim
  cases hi

theorem FEnv.Extends.push (h : F.push c = some G) : G.Extends F := by
  rcases FEnv.push_eq_some_iff.mp h with ⟨_, rfl⟩
  exact ⟨.refl _, fun _ _ => id, fun _ _ hx => (FEnv.get?_push h).mpr (.inl hx),
    fun _ _ => id, fun _ _ => id⟩

theorem FEnv.lookup_push (h : F.push c = some G) :
    G.lookup c.name = some F.decls.size := by
  rcases push_eq_some_iff.mp h with ⟨hn, rfl⟩
  rw [lookup_eq_some_iff]
  exact ⟨hn, c, by simp [get?], rfl⟩

theorem FEnv.Extends.trans {F₁ F₂ F₃ : FEnv} (h₂ : F₃.Extends F₂) (h₁ : F₂.Extends F₁) :
    F₃.Extends F₁ :=
  ⟨h₂.source.trans h₁.source, fun _ _ h => h₂.names _ _ (h₁.names _ _ h),
    fun _ _ h => h₂.get _ _ (h₁.get _ _ h), fun _ _ h => h₂.families _ _ (h₁.families _ _ h),
    fun _ _ h => h₂.recursors _ _ (h₁.recursors _ _ h)⟩

end Metalean.Checker.Fast
