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

set_option hygiene false in
macro:65 (name := EntryWF.notation) E:term:66 " ⊢ " e:term:arg &" entry" : term =>
  `(Metalean.EntryWF $E $e)

/-- The declaration is well formed over the preceding environment `E`. -/
judgement EntryWF (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop where

  E[.nil] ⊢ t typ
  ──────────────────── «axiom» {ℓ : Nat} {t : Expr ζ ℓ 0}
  E ⊢ (.axiom t) entry

  E[.nil] ⊢ e : t
  E[.nil] ⊢ t typ
  ──────────────────── «opaque» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  E ⊢ (.opaque t) entry

  E[.nil] ⊢ t typ
  E[.nil] ⊢ e : t
  ──────────────────── «def» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  E ⊢ (.def t e) entry

  (E.get η).block = Eq.block
  ──────────────────── quot {η : Head ζ (.inductive Eq.sig)}
  E ⊢ (.init_quot η) entry

  InductiveWF E I
  ──────────────────── «inductive» {ι : IndSig} {I : Inductive ζ ι}
  E ⊢ (.inductive I) entry

attribute [inherit_doc EntryWF] EntryWF.notation

@[app_unexpander EntryWF]
meta def EntryWF.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $e) => `($E ⊢ $e entry)
  | _ => throw ()

set_option hygiene false in
notation:65 (name := EnvWF.notation) E " ⊢ " "ok" => EnvWF E

/-- Each entry of the environment is well formed over the preceding declarations. -/
judgement EnvWF : {ζ : Sigs} → Env ζ → Prop

  ──────────────────── nil
  .nil ⊢ ok

  E ⊢ ok
  E ⊢ entry entry
  ──────────────────── snoc {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig}
  .snoc E entry ⊢ ok

attribute [inherit_doc EnvWF] EnvWF.notation

theorem EnvWF.snoc_inv {sig : Sig} {entry : Entry ζ sig} :
    E.snoc entry ⊢ ok → E ⊢ ok ∧ E ⊢ entry entry := by
  intro h
  generalize he : E.snoc entry = E' at h
  cases h with
  | snoc hE hentry =>
    obtain ⟨rfl, rfl⟩ := Env.snoc_inj he
    exact ⟨hE, hentry⟩

theorem EnvWF.comap {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} (pre : E₁.Prefix E₂) :
    E₂ ⊢ ok →
    E₁ ⊢ ok := by
  intro hE
  induction pre with
  | refl => exact hE
  | step _ ih => exact ih hE.snoc_inv.1

/--
`E` is consistent if not every closed type has a closed inhabitant in `E`.
Both the type and its inhabitant have no universe parameters.
-/
def Env.Con (E : Env ζ) : Prop :=
  ¬∀ t : Expr ζ 0 0, E[.nil] ⊢ t typ → ∃ e, E[.nil] ⊢ e : t

namespace EntryWF

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}

theorem map {sig : Sig} {entry : Entry ζ₁ sig} (pre : Env.Prefix E₁ E₂) :
    E₁ ⊢ entry entry →
    E₂ ⊢ (entry.map pre.sigs) entry := by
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
    E ⊢ entry entry →
    InductiveWF E entry.block :=
  fun (.inductive hi) => hi

end EntryWF

theorem EnvWF.entryWF {sig : Sig} (η : Head ζ sig) :
    E ⊢ ok →
    E ⊢ (E.get η) entry := by
  intro hE
  induction hE generalizing sig with
  | nil => exact nomatch η.valid
  | snoc _ hentry ih =>
    cases η using Head.casesSnoc with
    | here => rw [Env.get_here]; exact hentry.map (.step .refl)
    | there η => rw [Env.get_there]; exact (ih η).map (.step .refl)

end Metalean
