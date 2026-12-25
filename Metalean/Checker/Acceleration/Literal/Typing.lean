/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Basic
public import Metalean.Typing.Substitution

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean

namespace List

variable {ζ : Sigs}

def nilDecl : Ctor ζ List.sig 0 0 where
  ordinary f := f.elim0
  positive f := f.elim0
  targetIndices f := f.elim0

@[reducible] def consDecl : Ctor ζ List.sig 0 1 where
  ordinary f := f.elim0
  positive
    | 0 => .input ![]
    | 1 => .leaf ![]
  targetIndices f := f.elim0

/-- `List.{u} (α : Type u) : Type u` -/
@[reducible] def block : Inductive ζ List.sig where
  params := .nil
  inputs _ := .nil
  inputLevels := ![.succ (.param 0)]
  indices _ := .nil
  level := .succ (.param 0)
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => nilDecl
    | ⟨0, _⟩, ⟨1, _⟩ => consDecl

end List

namespace Expr

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

@[typing_rule]
theorem natLit_typed (η : Head ζ (.inductive Nat.sig)) (num : Nat) :
    E[Γ] ⊢ (natLit η num : Expr ζ ℓ n) : Expr.nat η := by
  have h : ((E.get η).block.ctors 0 1).positive 0 = .leaf ![] := by
    cases ((E.get η).block.ctors 0 1).positive 0 with
    | leaf is => rw [Matrix.empty_eq is]
  induction num <;> typing

variable {ηNat : Head ζ (.inductive Nat.sig)} {ηList : Head ζ (.inductive List.sig)}
  {ηChar : Head ζ (.inductive Char.sig)} {ηOfNat : Head ζ (.const .def 0)}

@[typing_rule]
theorem charList_typed (hL : (E.get ηList).block = List.block)
    (hC : (E.get ηChar).block.level = .succ .zero)
    (hOfNat : E[Γ] ⊢ (.const ηOfNat ![] : Expr ζ ℓ n) : .forallE (nat ηNat) (char ηChar))
    (cs : List Char) :
    E[Γ] ⊢ (charList ηNat ηList ηChar ηOfNat cs : Expr ζ ℓ n) : list ηList .zero (char ηChar) := by
  induction cs <;> typing

@[typing_rule]
theorem byteList_typed {ηUInt8 : Head ζ (.inductive .singleField)}
    (hL : (E.get ηList).block = List.block)
    (hu : (E.get ηUInt8).block.level = .succ .zero)
    (hOfNat : E[Γ] ⊢ (.const ηOfNat ![] : Expr ζ ℓ n) : .forallE (nat ηNat) (uint8 ηUInt8))
    (bs : List UInt8) :
    E[Γ] ⊢ (byteList ηNat ηList ηUInt8 ηOfNat bs : Expr ζ ℓ n) :
      list ηList .zero (uint8 ηUInt8) := by
  induction bs <;> typing

end Expr

end Metalean
