/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Block

@[expose] public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ : Nat} {pre : Env.Prefix E₀ E}

structure Earlier (ℓ : Nat) (pre : Env.Prefix E₀ E) : Prop where
  valid : ∀ {ζ₁} {E₁ : Env ζ₁} (p : Env.Prefix E₁ E₀), ζ₁.length < ζ₀.length →
    ValidPrefix ℓ (p.trans pre)

theorem Validity.of_prefix (hE : EnvWF E)
    (h : ∀ {ζ₀} {E₀ : Env ζ₀} (pre : Env.Prefix E₀ E),
      EnvWF E₀ → Earlier ℓ pre → ValidPrefix ℓ pre) : Validity E ℓ := by
  have aux {ζ₀} {E₀ : Env ζ₀} (pre : Env.Prefix E₀ E) : ValidPrefix ℓ pre := by
    generalize hk : ζ₀.length = k
    induction k using Nat.strong_induction_on generalizing ζ₀ with
    | ind k ih =>
      apply h pre (hE.comap pre)
      exact ⟨fun p hp => ih _ (hp.trans_eq hk) (p.trans pre) rfl⟩
  constructor
  intro n Γ a A hΓ he
  simpa [show (Env.Prefix.refl : E.Prefix E).sigs = .refl from rfl] using (aux .refl).valid hΓ he

namespace Earlier

variable (h : Earlier ℓ pre) (hE : EnvWF E₀)

include h hE

theorem value {k : Nat} (η : Head ζ₀ (.const .def k)) (ls : Fin k → Level ℓ) :
    E[.nil] ⊨ (E.get (η.map pre.sigs)).defValue{ls} :
      (E.get (η.map pre.sigs)).constType{ls} := by
  have ⟨_, _, p, _, _, hp, he, heq⟩ := hE.def_spec pre η
  rw [heq]
  simpa [Entry.map, Entry.defValue, Entry.constType] using
    (h.valid p hp).valid .nil (he.instLevel ls)

theorem block {ι : IndSig} (η : Head ζ₀ (.inductive ι)) :
    ValidBlock E ℓ (E.get (η.map pre.sigs)).block := by
  have ⟨_, _, p, _, hp, hd, heq⟩ := hE.block_spec pre η
  rw [heq]
  exact .ofMap (h.valid p hp) (hE.comap p) hd

end Earlier

end Metalean.Normalisation
