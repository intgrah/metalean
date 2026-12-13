/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.SetSemantics.Soundness

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {base : SemTele 0 n}

open scoped Classical in
noncomputable def Ctx.interpret (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
    (Γ : Ctx ζ ℓ 0 n) : Ctx ζ ℓ n m → SemTele n m :=
  Tele.map fun Θ t γ => if ε[ν] ⊨ γ : (Γ ++ Θ) then ε[ν; γ]⟦t⟧ else ∅

theorem Realizes.interpret (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) :
    Realizes ε ν (fun γ => ε[ν] ⊨ γ : Γ) Δ (Ctx.interpret ε ν Γ Δ) := by
  induction Δ with
  | nil => exact .nil
  | snoc Θ t ih =>
    refine .snoc ih fun γ hγ => ?_
    exact (ite_eq_left (ih.semCtx γ hγ)).symm

theorem TeleWF.domsIn (hdecl : SemDecls E ε ν)
    (hrule : SemDeclRules E ε ν) (hE : EnvWF E)
    {P : Level ℓ → Prop} (hΔ : TeleWF E P Γ Δ) :
    ∃ bound, (∀ k, (∀ l, P l → l.eval ν ≤ k + 1) → bound ≤ k) ∧
      (Ctx.interpret ε ν Γ Δ).DomsIn bound := by
  induction hΔ with
  | nil => exact ⟨0, fun _ _ => Nat.zero_le _, .nil⟩
  | snoc _ hA ih =>
    have ⟨level, hlevel, hdom⟩ := ih
    have ⟨l, hl, ht⟩ := hA
    refine ⟨max level (l.eval ν - 1), fun k hk =>
      max_le (hlevel k hk) (Nat.sub_le_iff_le_add.mpr (hk l hl)),
      .snoc (hdom.mono (Nat.le_max_left _ _)) fun γ => ?_⟩
    dsimp only
    split
    · next hγ => exact mem_type_of_mem_sort (by omega) (soundness hdecl hrule hE ht γ hγ).mem
    · exact empty_mem_type

end Metalean
