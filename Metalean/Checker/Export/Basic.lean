/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

namespace Metalean.Checker.Export

open Lean (Name)

inductive Level where
  | zero
  | succ (l : Level)
  | max (l₁ l₂ : Level)
  | imax (l₁ l₂ : Level)
  | param (name : Name)
deriving DecidableEq, Repr

def maskUnder (m : UInt64) : UInt64 := (m >>> 1) ||| (m &&& ((1 : UInt64) <<< 63))

inductive Expr where
  | bvar (i : Nat)
  | sort (l : Level)
  | const (name : Name) (levels : List Level)
  | app (fn arg : Expr)
  | lam (type body : Expr)
  | forallE (type body : Expr)
  | letE (type value body : Expr)
  | proj (typeName : Name) (idx : Nat) (struct : Expr)
  | natLit (n : Nat)
  | stringLit (s : String)
  | byteArrayLit (bs : ByteArray)
with
  @[computed_field] looseMask : Expr → UInt64
    | .bvar i => if i ≥ 63 then (1 : UInt64) <<< 63 else (1 : UInt64) <<< i.toUInt64
    | .sort _ | .const _ _ | .natLit _ | .stringLit _ | .byteArrayLit _ => 0
    | .app f a => f.looseMask ||| a.looseMask
    | .lam t b | .forallE t b => t.looseMask ||| maskUnder b.looseMask
    | .letE t v b => t.looseMask ||| v.looseMask ||| maskUnder b.looseMask
    | .proj _ _ s => s.looseMask
deriving DecidableEq, Repr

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

inductive QuotKind where
  | type
  | ctor
  | lift
  | ind
deriving DecidableEq, Repr

structure ConstantDecl where
  name : Name
  levelParams : List Name
  type : Expr
deriving DecidableEq, Repr

structure InductiveType where
  name : Name
  levelParams : List Name
  type : Expr
  numParams : Nat
  ctors : List Name
  isUnsafe : Bool
  isImpredicative : Bool
  isK : Bool
  hasProjections : Bool
  hasEta : Bool
  hasLargeElim : Bool
deriving DecidableEq, Repr

structure Constructor where
  name : Name
  type : Expr
deriving DecidableEq, Repr

inductive Decl where
  | axiom (c : ConstantDecl) (isUnsafe : Bool)
  | def (c : ConstantDecl) (value : Expr) (safety : Safety) (hints : Hints)
  | theorem (c : ConstantDecl) (value : Expr)
  | opaque (c : ConstantDecl) (value : Expr) (isUnsafe : Bool)
  | quot (name : Name)
  | inductive (types : List InductiveType) (ctors : List Constructor)
deriving DecidableEq, Repr

def Decl.name : Decl → Name
  | .axiom c _
  | .def c _ _ _
  | .theorem c _
  | .opaque c _ _ => c.name
  | .quot name => name
  | .inductive types _ => (types.head?.map (·.name)).getD .anonymous

end Metalean.Checker.Export
