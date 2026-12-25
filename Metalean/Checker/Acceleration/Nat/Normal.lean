/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Literal.Typing
public import Metalean.Normalisation.Fundamental

@[expose] public section

namespace Metalean.Checker.Acceleration.Nat

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ (.inductive Nat.sig)}

def natForm (η : Head ζ (.inductive Nat.sig)) : Nat → Nf E ℓ n
  | 0 => .ctor η 0 0 ![] ![] nofun ![] ![]
  | k + 1 => .ctor η 0 1 ![] ![] nofun ![] ![natForm η k]

theorem natForm_injective :
    Function.Injective (natForm (E := E) (ℓ := ℓ) (n := n) η) := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [natForm] at h
  | succ a ih =>
    cases b with
    | zero => simp [natForm] at h
    | succ b =>
      simp only [natForm, Fin.isValue, Form.ctor.injEq, heq_eq_eq, funext_iff,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_fin_one, forall_const, true_and] at h
      exact congrArg Nat.succ (ih h)

theorem natNormal (hz : (E.get η).block.level{(![] : Fin 0 → Level ℓ)} ≠ .zero) (k : Nat) :
    E[Γ] ⊢ Expr.natLit η k ⇓ natForm η k : .nat η := by
  have hs (c : Fin (Nat.sig.nctors 0)) : ¬IsStructure Nat.sig 0 c := by
    intro h
    exact absurd ((h.ctor_unique 0).trans (h.ctor_unique 1).symm) (by decide)
  have ht : E[Γ] ⊢ Expr.nat η : .sort (E.get η).block.level{![]} :=
    .indDF (a₁ := ⟨η, ![], ![], nofun⟩) (a₂ := ⟨η, ![], ![], nofun⟩) rfl rfl nofun nofun nofun
  have hc : E[Γ] ⊢ Expr.nat η ⇓ᵥ .ind η 0 ![] ![] nofun ![] : .sort (E.get η).block.level{![]} :=
    .ind nofun nofun nofun
  induction k with
  | zero =>
    have h := Expr.natLit_typed (Γ := Γ) (E := E) η 0
    exact .term hz (.refl .ind ht) hc (.refl .ctor h) (.ctor hz hs h nofun nofun nofun nofun)
  | succ k ih =>
    have h := Expr.natLit_typed (Γ := Γ) (E := E) η (k + 1)
    refine .term hz (.refl .ind ht) hc (.refl .ctor h) (.ctor hz hs h nofun nofun nofun ?_)
    intro i
    have hr : ((E.get η).block.ctors 0 1).positive 0 = .leaf ![] := by
      cases ((E.get η).block.ctors 0 1).positive 0 with
      | leaf is => rw [Matrix.empty_eq is]
    rw [Fin.fin_one_eq_zero i, Ctor.positiveFieldExpr, hr]
    convert ih using 1 <;> simp [PosField.instantiatedType, InstLevel.inst, PosField.instL,
      PosField.subst, PosField.type, IndArgs.ind, Expr.nat, funext_iff]

theorem natLit_inj (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) {a b : Nat}
    (hz : (E.get η).block.level{(![] : Fin 0 → Level ℓ)} ≠ .zero)
    (h : E[Γ] ⊢ Expr.natLit η a ≡ Expr.natLit η b : .nat η) : a = b :=
  natForm_injective ((natNormal hz a).eq_of_defeq hE hΓ h (natNormal hz b))

end Metalean.Checker.Acceleration.Nat
