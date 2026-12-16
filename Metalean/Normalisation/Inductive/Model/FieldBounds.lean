/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Reducibility
import Metalean.Typing.Inductive

public section

namespace Metalean

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig} {D : Inductive ζ ι}
  {s : Fin ι.nsorts} {csig : CtorSig ι.nsorts} {C : Ctor ζ ι s csig}
  {ls : Fin ι.nlevels → Level ℓ}

theorem CtorWF.ordinaryBound (h : CtorWF E D C) (hz : D.level{ls} ≠ .zero) :
    TeleWF E (fun u => rank u ≤ rank D.level{ls}) D.params{ls} C.ordinaryTele{ls} := by
  refine (h.ordinaryTeleAux _ le_rfl).instLevel ls ?_
  intro u hu
  rcases hu with h₀ | hu
  · simp [h₀] at hz
  unfold rank
  rw [Level.eval_inst, Level.eval_inst]
  exact hu _

theorem CtorWF.recursiveBound (h : CtorWF E D C) (hz : D.level{ls} ≠ .zero)
    (r : Fin csig.nrecFields) :
    TeleWF E (fun u => rank u ≤ rank D.level{ls}) (D.params ++ C.ordinaryTele){ls}
      (C.recursive r).tele{ls} := by
  refine (h.recursive r).tele.instLevel ls ?_
  intro u hu
  have hp := (Level.eval_eq_zero_iff (ν := fun _ => 1) (by simp) _).not.mpr hz
  simp only [rank, Level.eval_inst] at hp ⊢
  exact Level.eval_le_of_imax_le hu hp

end Metalean
