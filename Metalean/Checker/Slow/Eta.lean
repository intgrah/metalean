/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Checker.Slow

inductive Side where
  | left
  | right
  deriving DecidableEq

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
  {e : Expr ζ ℓ n}

variable (h : (E.get η).block.IsStructure s c)
include h

theorem structure_eta :
    EnvWF E →
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
    E[Γ] ⊢ e : .ind η s ls ps is →
    E[Γ] ⊢ e ≡ h.rebuildTerm η ls ps e : .ind η s ls ps is := by
  intro hE hΓ hps he
  obtain rfl : is = h.indices := funext h.no_indices.elim
  exact (Defeq.etaStruct h hps he
    (h.rebuildTerm_hasType (hE.entryWF η).block h.indices hΓ hps he)).symm

end Metalean.Checker.Slow
