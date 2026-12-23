/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.ClassicalEnv

import Metalean.Meta.Typing

public section

namespace Metalean

open ZFSet

variable {ζ : Sigs}

/-- `∀ P : Prop, P` -/
def Expr.falseTy {ℓ : Nat} : Expr ζ ℓ 0 := .forallE .prop (.var (Fin.last 0))

@[simp] theorem Expr.denote_falseTy {ν : Param 0 → Nat}
    {ε : SemEnv ζ 0} {γ : Slots 0} :
    ε[ν; γ]⟦.falseTy⟧ = ∅ :=
  Aczel.pi_truth_id_eq_falsum

theorem consistency {E : Env ζ} (pre : Env.Prefix ClassicalEnv.E E)
    (hax : pre.Forall (¬IsAxiom ·)) : EnvWF E → E.Con := by
  intro hE hall
  have m := ClassicalEnv.model.{0}.extend pre hax hE
  have ⟨e, he⟩ := hall .falseTy (by typing)
  simpa using (m.soundness (m.separates hE) he ![] .nil).mem

end Metalean
