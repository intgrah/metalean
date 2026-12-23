/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Acceleration.Decide.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

open FExpr

open Frontend (Table)

structure LiteralInfo (F : FEnv) (α : Type) [c : Literal α] where
  pos : Nat
  sig : ∃ I, F[pos]? = some (.inductive c.sig I)
  typed : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    ∀ x : α, FEq E (c.encode pos x) (c.encode pos x) (c.type pos)

class ResolveLiteral (α : Type) [Literal α] where
  resolve (F : FEnv) (hints : PArray Export.Hints) (t : Table) :
    OptionT BaseIO (LiteralInfo F α)

instance : ResolveLiteral Nat where
  resolve F _ t := do
    let p ← t.ind ``Nat
    let ⟨h⟩ ← natAt F p
    pure ⟨p, h.sig, fun _ _ hF _ => FEq.natLit hF h⟩

instance : ResolveLiteral Bool where
  resolve F hints t := do
    let p ← t.ind ``Bool
    let ⟨hs⟩ ← inductiveSig F Bool.sig p
    let ⟨h⟩ ← Decide.checkBools fun v => (Decide.boolLitType p v).check F hints
    pure ⟨p, hs, fun _ _ hF hE v => Schema.Spec.closed (h v) hF hE⟩

@[fexpr_unfold] theorem Literal.type_nat (p : Nat) : Literal.type Nat p = nat p := rfl

@[fexpr_unfold] theorem Literal.type_bool (p : Nat) : Literal.type Bool p = bool p := rfl

@[fexpr_unfold] theorem Literal.encode_nat (p x : Nat) : Literal.encode p x = .natLit p x := rfl

@[fexpr_unfold] theorem Literal.encode_bool (p : Nat) (x : Bool) :
    Literal.encode p x = boolLit p x := rfl

namespace LiteralRec

variable {F : FEnv} {ζ : Sigs} {E : Env ζ} (hF : FEnv.Denotes F E)

include hF in
theorem Nat.succ.literalEq (c : LiteralInfo F Nat) (x : Nat) :
    FEq E (succ c.pos (.natLit c.pos x)) (.natLit c.pos x.succ) (nat c.pos) :=
  FEq.succLit hF ⟨c.sig⟩ x

include hF in
theorem Nat.zero.literalEq (c : LiteralInfo F Nat) :
    FEq E (zero c.pos) (.natLit c.pos 0) (nat c.pos) :=
  FEq.zeroLit hF ⟨c.sig⟩

end LiteralRec

end Metalean.Checker.UnsafeFast
