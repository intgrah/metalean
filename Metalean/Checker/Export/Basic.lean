/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

namespace Metalean.Checker

inductive ELevel where
  | zero
  | succ (l : ELevel)
  | max (l₁ l₂ : ELevel)
  | imax (l₁ l₂ : ELevel)
  | param (name : Lean.Name)
deriving DecidableEq, Repr, Hashable

def maskUnder (m : UInt64) : UInt64 := (m >>> 1) ||| (m &&& ((1 : UInt64) <<< 63))

inductive EExpr where
  | bvar (i : Nat)
  | sort (l : ELevel)
  | const (name : Lean.Name) (levels : List ELevel)
  | app (fn arg : EExpr)
  | lam (type body : EExpr)
  | forallE (type body : EExpr)
  | letE (type value body : EExpr)
  | proj (typeName : Lean.Name) (idx : Nat) (struct : EExpr)
  | natLit (n : Nat)
  | stringLit (s : String)
  | byteArrayLit (bs : ByteArray)
with
  @[computed_field] looseMask : EExpr → UInt64
    | .bvar i => if i ≥ 63 then (1 : UInt64) <<< 63 else (1 : UInt64) <<< i.toUInt64
    | .sort _ | .const _ _ | .natLit _ | .stringLit _ | .byteArrayLit _ => 0
    | .app f a => f.looseMask ||| a.looseMask
    | .lam t b | .forallE t b => t.looseMask ||| maskUnder b.looseMask
    | .letE t v b => t.looseMask ||| v.looseMask ||| maskUnder b.looseMask
    | .proj _ _ s => s.looseMask
  @[computed_field] digest : EExpr → UInt64
    | .bvar i => mixHash 1 (hash i)
    | .sort u => mixHash 2 (hash u)
    | .const n us => mixHash (hash n) (hash us)
    | .app f a => mixHash f.digest a.digest
    | .lam t b => mixHash 3 (mixHash t.digest b.digest)
    | .forallE t b => mixHash 4 (mixHash t.digest b.digest)
    | .letE t v b => mixHash t.digest (mixHash v.digest b.digest)
    | .proj n i s => mixHash (hash (n, i)) s.digest
    | .natLit k => mixHash 5 (hash k)
    | .stringLit s => mixHash 6 (hash s)
    | .byteArrayLit bs => mixHash 7 (hash bs)
deriving DecidableEq, Repr

instance : Hashable EExpr := ⟨EExpr.digest⟩

instance : BEq EExpr where
  beq x y := withPtrEq x y (fun _ => x.digest == y.digest && decide (x = y)) fun h => by simp [h]

instance : LawfulBEq EExpr where
  eq_of_beq h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  rfl {x} := by
    change (x.digest == x.digest && decide (x = x)) = true
    simp

namespace Export

inductive Safety where
  | safe
  | «unsafe»
  | «partial»
deriving DecidableEq, Repr

inductive Hints where
  | «opaque»
  | abbrev
  | regular (height : Nat)
deriving DecidableEq, Repr

def Hints.compare : Hints → Hints → Ordering
  | .regular h₁, .regular h₂ => if h₁ = h₂ then .eq else if h₁ > h₂ then .lt else .gt
  | .opaque, .opaque | .abbrev, .abbrev => .eq
  | .opaque, _ => .gt
  | _, .opaque => .lt
  | .abbrev, _ => .lt
  | _, .abbrev => .gt

inductive QuotKind where
  | type
  | ctor
  | lift
  | ind
deriving DecidableEq, Repr

def QuotKind.name : QuotKind → Lean.Name
  | .type => ``Quot
  | .ctor => ``Quot.mk
  | .lift => ``Quot.lift
  | .ind => ``Quot.ind

end Export

structure EConst where
  name : Lean.Name
  levelParams : List Lean.Name
  type : EExpr
deriving DecidableEq, Repr

structure EInductiveType where
  name : Lean.Name
  levelParams : List Lean.Name
  type : EExpr
  numParams : Nat
  ctors : List Lean.Name
  isUnsafe : Bool
  isImpredicative : Bool
  isK : Bool
  hasProjections : Bool
  hasEta : Bool
  hasLargeElim : Bool
deriving DecidableEq, Repr

structure ECtor where
  name : Lean.Name
  type : EExpr
  isUnsafe : Bool
deriving DecidableEq, Repr

structure ERecursorRule where
  ctor : Lean.Name
  nfields : Nat
  rhs : EExpr
deriving DecidableEq, Repr

structure ERecursor extends EConst where
  isUnsafe : Bool
  k : Bool
  numIndices : Nat
  numMinors : Nat
  numMotives : Nat
  numParams : Nat
  rules : List ERecursorRule
  all : List Lean.Name
deriving DecidableEq, Repr

structure EInductive where
  types : List EInductiveType
  ctors : List ECtor
  recs : List ERecursor
deriving DecidableEq, Repr

def EInductive.isUnsafe (I : EInductive) : Bool :=
  I.types.any (·.isUnsafe) || I.ctors.any (·.isUnsafe) || I.recs.any (·.isUnsafe)

inductive EEntry where
  | axiom (c : EConst) (isUnsafe : Bool)
  | def (c : EConst) (value : EExpr) (safety : Export.Safety) (hints : Export.Hints)
  | theorem (c : EConst) (value : EExpr)
  | opaque (c : EConst) (value : EExpr) (isUnsafe : Bool)
  | quot (kind : Export.QuotKind)
  | inductive (I : EInductive)
deriving DecidableEq, Repr

def EEntry.name : EEntry → Lean.Name
  | .axiom c _
  | .def c _ _ _
  | .theorem c _
  | .opaque c _ _ => c.name
  | .quot kind => kind.name
  | .inductive I => (I.types.head?.map (·.name)).getD .anonymous

end Metalean.Checker
