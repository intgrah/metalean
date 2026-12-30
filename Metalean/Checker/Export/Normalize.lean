/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Lean.Data.PersistentHashMap
public import Metalean.Checker.Export.Basic
public import Metalean.Level.Inst

@[expose] public section

namespace Metalean.Checker

namespace EExpr

def rename (ρ : Nat → Nat) : EExpr → EExpr
  | .bvar i => .bvar (ρ i)
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .lam t b => .lam (t.rename ρ) (b.rename fun | 0 => 0 | i + 1 => ρ i + 1)
  | .forallE t b => .forallE (t.rename ρ) (b.rename fun | 0 => 0 | i + 1 => ρ i + 1)
  | .letE t v b =>
    .letE (t.rename ρ) (v.rename ρ) (b.rename fun | 0 => 0 | i + 1 => ρ i + 1)
  | .proj name idx e => .proj name idx (e.rename ρ)
  | e => e

def subst (σ : Nat → EExpr) : EExpr → EExpr
  | .bvar i => σ i
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .lam t b => .lam (t.subst σ) (b.subst fun | 0 => .bvar 0 | i + 1 => (σ i).rename (· + 1))
  | .forallE t b =>
    .forallE (t.subst σ) (b.subst fun | 0 => .bvar 0 | i + 1 => (σ i).rename (· + 1))
  | .letE t v b =>
    .letE (t.subst σ) (v.subst σ) (b.subst fun | 0 => .bvar 0 | i + 1 => (σ i).rename (· + 1))
  | .proj name idx e => .proj name idx (e.subst σ)
  | e => e

def inst (e' v : EExpr) : EExpr := e'.subst fun | 0 => v | i + 1 => .bvar i

end EExpr

def ELevel.inst (σ : Lean.Name → ELevel) : ELevel → ELevel
  | .zero => .zero
  | .succ l => .succ (l.inst σ)
  | .max l r => .max (l.inst σ) (r.inst σ)
  | .imax l r => .imax (l.inst σ) (r.inst σ)
  | .param p => σ p

instance : InstLevel (Lean.Name → ELevel) ELevel ELevel := ⟨ELevel.inst⟩

def EExpr.instLevels (σ : Lean.Name → ELevel) : EExpr → EExpr
  | .sort l => .sort l{σ}
  | .const name ls => .const name ls{σ}
  | .app f a => .app (f.instLevels σ) (a.instLevels σ)
  | .lam t b => .lam (t.instLevels σ) (b.instLevels σ)
  | .forallE t b => .forallE (t.instLevels σ) (b.instLevels σ)
  | .letE t v b => .letE (t.instLevels σ) (v.instLevels σ) (b.instLevels σ)
  | .proj name idx e => .proj name idx (e.instLevels σ)
  | e => e

instance : InstLevel (Lean.Name → ELevel) EExpr EExpr := ⟨EExpr.instLevels⟩

namespace Export

abbrev Definitions := Lean.Name → Option (List Lean.Name × EExpr)

instance : EmptyCollection Definitions := ⟨fun _ => none⟩

/--
This is a preprocessor that does simple β-δ-reduction before inductive types are checked.
This allows (regrettably) things like:

```
inductive Foo : Type where
  | mk : Id Foo → Foo

def Set (α : Type) := α → Prop

inductive Bar (α : Type) : Set α where
  | mk (a : α) : Bar α a
```
-/
partial def whnf (defs : Definitions) : EExpr → EExpr
  | .const name ls =>
    match defs name with
    | some (params, value) =>
      if params.length = ls.length then
        whnf defs (value.instLevels fun p =>
          ((params.zip ls).lookup p).getD (.param p))
      else .const name ls
    | none => .const name ls
  | .app f a =>
    match whnf defs f with
    | .lam _ b => whnf defs (b.inst a)
    | f => .app f a
  | .letE _ v b => whnf defs (b.inst v)
  | e => e

end Export

end Metalean.Checker
