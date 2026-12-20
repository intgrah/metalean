/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Eq
public import Metalean.Typing.Defs

import Metalean.Meta.Judgement
import Metalean.Typing.Map

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}

judgement EntryWF (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop where

  E[.nil] ⊢ t typ
  ──────────────────── «axiom» {ℓ : Nat} {t : Expr ζ ℓ 0}
  EntryWF E (.axiom t)

  E[.nil] ⊢ e : t
  E[.nil] ⊢ t typ
  ──────────────────── «opaque» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.opaque t)

  E[.nil] ⊢ t typ
  E[.nil] ⊢ e : t
  ──────────────────── «def» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.def t e)

  (E.get η).block = Eq.block
  ──────────────────── quot {η : Head ζ (.inductive Eq.sig)}
  EntryWF E (.quot η)

  InductiveWF E I
  ──────────────────── «inductive» {ι : IndSig} {I : Inductive ζ ι}
  EntryWF E (.inductive I)

inductive EnvWF : {ζ : Sigs} → Env ζ → Prop
  | nil :
    EnvWF .nil
  | snoc {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} :
    EnvWF E →
    EntryWF E entry →
    EnvWF (.snoc E entry)

theorem EnvWF.snoc_inv {sig : Sig} {entry : Entry ζ sig} :
    EnvWF (E.snoc entry) → EnvWF E ∧ EntryWF E entry := by
  intro h
  generalize he : E.snoc entry = E' at h
  cases h with
  | snoc hE hentry =>
    obtain ⟨rfl, rfl⟩ := Env.snoc_inj he
    exact ⟨hE, hentry⟩

theorem EnvWF.comap {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.Prefix E₂) :
    EnvWF E₂ →
    EnvWF E₁ := by
  intro hE
  induction pre with
  | refl => exact hE
  | step _ ih => exact ih hE.snoc_inv.1

/--
It is not the case that every closed type has a closed inhabitant
This is for a particular environment.
This effectively means you cannot enter new things into the environment like
inductive types, or axioms or definitions.
However definitions are admissible because of let bindings/inlining.
-/
def Env.Con (E : Env ζ) : Prop :=
  ¬∀ t : Expr ζ 0 0, E[.nil] ⊢ t typ → ∃ e, E[.nil] ⊢ e : t

namespace EntryWF

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}

theorem map {sig : Sig} {entry : Entry ζ₁ sig} (pre : Env.Prefix E₁ E₂) :
    EntryWF E₁ entry →
    EntryWF E₂ (entry.map pre.sigs) := by
  intro h
  induction h with
  | «axiom» ht =>
    have ⟨l, ht⟩ := ht
    exact .axiom ⟨l, by simpa using ht.map pre⟩
  | «opaque» he ht =>
    have ⟨l, ht⟩ := ht
    exact .opaque
      (by simpa using he.map pre)
      ⟨l, by simpa using ht.map pre⟩
  | «def» ht he =>
    have ⟨l, ht⟩ := ht
    exact .def
      ⟨l, by simpa using ht.map pre⟩
      (by simpa using he.map pre)
  | quot heq =>
    exact .quot <| by
      simpa [Env.get_map pre] using congrArg (Inductive.map pre.sigs) heq
  | «inductive» hi => exact .inductive (hi.map pre)

theorem block {ι : IndSig} {entry : Entry ζ (.inductive ι)} :
    EntryWF E entry →
    InductiveWF E entry.block := by
  intro h
  cases h with
  | «inductive» hi => exact hi

end EntryWF

theorem EnvWF.entryWF {sig : Sig} (η : Head ζ sig) :
    EnvWF E →
    EntryWF E (E.get η) := by
  intro hE
  induction hE generalizing sig with
  | nil => exact nomatch η.valid
  | snoc _ hentry ih =>
    cases η using Head.casesSnoc with
    | here => rw [Env.get_here]; exact hentry.map (.step .refl)
    | there η => rw [Env.get_there]; exact (ih η).map (.step .refl)

end Metalean
