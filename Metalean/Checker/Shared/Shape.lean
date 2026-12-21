/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Intrinsic.Conversion
public import Metalean.Normalisation.Fundamental

@[expose] public section

namespace Metalean.Checker.Shared

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
variable {e t A T : Expr ζ ℓ n} {u : Level ℓ} {x : Nf E ℓ n}

theorem shape (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hw : E[Γ] ⊢ T whnf)
    (he : E[Γ] ⊢ T ≡ A typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) :
    E[Γ] ⊢ T ⇓ᵥ x : .sort u := by
  have h := he.symm.sortEq hE hΓ ha.typed
  have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ h.right
  rw [ha.eq_of_defeq hE hΓ h hn]
  exact hn.canonical_type hw

def projectionType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (idx : Nat)
    (T : Expr ζ ℓ n) (hw : E[Γ] ⊢ e : T) (ht : E[Γ] ⊢ T whnf) :
    DecidableExists fun t => E[Γ] ⊢ .proj idx e : t := by
  have hs (he : ∃ T, E[Γ] ⊢ .proj idx e : T) :
      ∃ ι, ∃ b : IndArgs ζ ℓ n ι, ∃ s c, ∃ h : Projectible ι s c, ∃ f : (ι.ctors s c).Field,
      f.index = idx ∧ T = b.ind s h.indices := by
    have ⟨_, hp⟩ := he
    have ⟨ι, ⟨η, ls, _, _⟩, s, c, h, f, hf, _, _, hm, _⟩ := Defeq.proj_typed hE hΓ hp
    have ⟨_, ha⟩ := hm.regular
    have ⟨_, hn⟩ := (validity hE ℓ).total hE hΓ ha
    have ⟨_, _, _, _, hx⟩ := hn.ind_inv
    have hc := shape hE hΓ ht (Defeq.uniqTy hE hΓ hw hm) hn
    rw [hx] at hc
    cases hc with
    | @ind _ _ _ _ _ _ ps as is =>
      exact ⟨_, ⟨η, ls, ps, as⟩, _, _, h, f, hf, by rw [h.indices_eq is]; rfl⟩
  cases T with
  | @ind _ ι η s ls ps as is =>
    exact if hn : 0 < ι.nctors s then by
      let c : Fin (ι.nctors s) := ⟨0, hn⟩
      let field := (ι.ctors s c).field? idx
      exact if hc : Projectible ι s c ∧ field.isSome then by
        have ⟨h, hf⟩ := hc
        have ha := Defeq.ind_typed (a := ⟨η, ls, ps, as⟩) hE hΓ hw.regular.choose_spec
        rw [h.indices_eq is] at hw
        rw [← CtorSig.index_of_field? (Option.get_mem hf)]
        exact .isTrue _ (h.projection_congr hE (.id hΓ) (field.get hf) ⟨rfl, rfl, ha.1, ha.2.1⟩ hw)
      else .isFalse fun he => by
        have ⟨_, ⟨_, _, _, _⟩, _, d, h, f, hf, eq⟩ := hs he
        cases eq
        obtain rfl := h.ctor_unique c
        exact hc ⟨h, by simp [field, ← hf]⟩
    else .isFalse fun he => by
      have ⟨_, ⟨_, _, _, _⟩, _, c, _, _, _, eq⟩ := hs he
      cases eq
      exact hn (Nat.zero_le c.val |>.trans_lt c.isLt)
  | _ =>
    exact .isFalse fun he => by
      have ⟨_, _, _, _, _, _, _, eq⟩ := hs he
      cases eq

end Metalean.Checker.Shared
