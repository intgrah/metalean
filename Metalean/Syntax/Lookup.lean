/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Sig

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {sig : Sig}

theorem Sigs.At.lt {p : Nat} (h : At sig ζ p) : p < ζ.length := by
  induction h with
  | here => exact Nat.lt_succ_self _
  | there _ ih => exact Nat.lt_succ_of_lt ih

theorem Head.position_lt (η : Head ζ sig) : η.position < ζ.length :=
  η.valid.lt

theorem Head.casesSnoc {sig₁ : Sig}
    {motive : ∀ {s}, Head (ζ.snoc s) sig → Prop} (η : Head (ζ.snoc sig₁) sig)
    (here : motive .here) (there : ∀ {s} (η : Head ζ sig), motive (η.there (sig₁ := s))) :
    motive η := by
  have ⟨p, h⟩ := η
  cases h with
  | here => exact here
  | there h => exact there ⟨p, h⟩

@[simp] theorem Head.position_map (pre : Sigs.Prefix ζ ζ₂) (η : Head ζ sig) :
    (η.map pre).position = η.position := rfl

namespace Sigs

def lookup (p : Nat) : (ζ : Sigs) → Option (Σ sig : Sig, Head ζ sig)
  | .nil => none
  | .snoc ζ sig =>
    if p = ζ.length then some ⟨sig, .here⟩
    else (ζ.lookup p).map fun ⟨sig', η⟩ => ⟨sig', .there η⟩

theorem At.lookup {p : Nat} (h : At sig ζ p) :
    ζ.lookup p = some ⟨sig, ⟨p, h⟩⟩ := by
  induction h with
  | here => simp [Sigs.lookup, Head.here]
  | there h ih => simp [Sigs.lookup, Nat.ne_of_lt h.lt, ih, Head.there]

@[simp] theorem lookup_position (η : Head ζ sig) :
    ζ.lookup η.position = some ⟨sig, η⟩ :=
  η.valid.lookup

theorem At.unique {p : Nat} {sig₁ : Sig} (h : At sig ζ p) (h₁ : At sig₁ ζ p) : sig = sig₁ :=
  congrArg Sigma.fst (Option.some.inj (h.lookup.symm.trans h₁.lookup))

theorem position_of_lookup {p : Nat} {x : Σ sig, Head ζ sig} (h : ζ.lookup p = some x) :
    x.2.position = p := by
  induction ζ with
  | nil => simp! at h
  | snoc ζ sig₁ ih =>
    unfold lookup at h
    split at h
    · cases h
      simp [Head.here, *]
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih hy

theorem lookup_head_eq {p : Nat} {η₁ η₂ : Head ζ sig} (h₁ : ζ.lookup p = some ⟨sig, η₁⟩)
    (h₂ : ζ.lookup p = some ⟨sig, η₂⟩) :
    η₁ = η₂ := by
  rw [h₁] at h₂
  injection h₂ with hmk
  injection hmk

theorem lookup_map (pre : Sigs.Prefix ζ₁ ζ₂) {p : Nat} {η : Head ζ₁ sig}
    (h : ζ₁.lookup p = some ⟨sig, η⟩) :
    ζ₂.lookup p = some ⟨sig, η.map pre⟩ := by
  rw [← position_of_lookup h, ← Head.position_map pre η]
  exact lookup_position _

end Sigs

end Metalean
