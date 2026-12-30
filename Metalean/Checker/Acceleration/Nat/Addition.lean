/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Nat.Arithmetic

import Metalean.Injectivity.Inversion
import Metalean.Typing.Env
import Metalean.Typing.InstLevel
import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ (.inductive Nat.sig)} {q : Head ζ (.const .def 0)}
  {x y t : Expr ζ ℓ n}

theorem succ_inv {x t : Expr ζ ℓ n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ .succ η x : t) : E[Γ] ⊢ x : .nat η := by
  have ⟨_, _, _, hr⟩ := Defeq.ctor_typed (a := ⟨η, ![], ![], nofun⟩) hE hΓ ht
  have he : ((E.get η).block.ctors 0 1).positive 0 = .leaf ![] := by
    cases ((E.get η).block.ctors 0 1).positive 0 with
    | leaf is => rw [Matrix.empty_eq is]
  convert hr 0 using 1 <;>
    simp [Ctor.positiveFieldExpr, he, PosField.instantiatedType, InstLevel.inst, PosField.instL,
      PosField.subst, PosField.type, IndArgs.ind, Expr.nat, funext_iff]

theorem Addition.typed (h : Addition E η q) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x : .nat η) (hy : E[Γ] ⊢ y : .nat η) :
    E[Γ] ⊢ Expr.op₂ q x y : .nat η :=
  succ_inv hE hΓ (h.succ_eq hx hy).right

private theorem nat_argument {f u : Expr ζ ℓ n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ .app f x : t) (hy : E[Γ] ⊢ .app f y : u) (hn : E[Γ] ⊢ y : .nat η) :
    E[Γ] ⊢ x : .nat η := by
  have ⟨_, _, hf₁, hx, _⟩ := hx.app_inv
  have ⟨_, _, hf₂, hy, _⟩ := hy.app_inv
  have ⟨hd, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf₁ hf₂)
  exact (Defeq.uniqTy hE hΓ hy hn).conv (hd.conv hx)

theorem Addition.inv (h : Addition E η q) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ Expr.op₂ q x y : t) :
    E[Γ] ⊢ x : .nat η ∧ E[Γ] ⊢ y : .nat η := by
  have hz : E[Γ] ⊢ .zero η : .nat η := Expr.natLit_typed η 0
  have ⟨_, _, hf, _⟩ := ht.app_inv
  have ⟨_, _, hf', _⟩ := (h.zero_eq hz).left.app_inv
  have hx := nat_argument hE hΓ hf hf' hz
  exact ⟨hx, nat_argument hE hΓ ht (h.zero_eq hx).left hz⟩

theorem Addition.congr {x₁ x₂ y₁ y₂ : Expr ζ ℓ n}
    (h : Addition E η q) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x₁ ≡ x₂ : .nat η) (hy : E[Γ] ⊢ y₁ ≡ y₂ : .nat η) :
    E[Γ] ⊢ Expr.op₂ q x₁ y₁ ≡ Expr.op₂ q x₂ y₂ : .nat η := by
  have ⟨_, _, hf, hy', ht⟩ := (h.typed hE hΓ hx.left hy.left).app_inv
  have ⟨_, _, hq, hx', hf⟩ := hf.app_inv
  exact ht.symm.conv (.app (hf.symm.conv (.app hq (Defeq.retype hE hΓ hx hx')))
    (Defeq.retype hE hΓ hy hy'))

theorem Addition.literal (h : Addition E η q) (i j : Nat) :
    E[Γ] ⊢ Expr.op₂ q (.natLit η i) (.natLit η j) ≡ .natLit η (i + j) : .nat η := by
  have he := (add_correct h.zero h.succ i j).instLevel (![] : Param 0 → Level ℓ)
  simpa [Expr.op₂, ↓nat_inst] using he.wkClosed (Γ := Γ)

end Metalean.Checker.Acceleration.Nat
