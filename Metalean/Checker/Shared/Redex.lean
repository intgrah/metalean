/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Fundamental

@[expose] public section

namespace Metalean.Checker.Shared.Redex

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {ι : IndSig}

section

variable {α : Type*}

def select {k : Nat} (P : Fin k → Prop) [DecidablePred P]
    (yes : ∀ i, P i → α) (no : α) : α :=
  if h : ∃ i, P i then yes _ (Fin.find_spec h) else no

theorem select_yes {k : Nat} {P : Fin k → Prop} {d : DecidablePred P} {i : Fin k}
    {yes : ∀ j, P j → α} {no : α} (h : P i) (hu : ∀ j, P j → j = i) :
    @select α k P d yes no = yes i h := by
  unfold select
  rw [dite_eq_left (show ∃ j, P j from ⟨i, h⟩)]
  exact congrArg (fun j : Subtype P => yes j.val j.property)
    (show (⟨_, Fin.find_spec (show ∃ j, P j from ⟨i, h⟩)⟩ : Subtype P) = ⟨i, h⟩ from
      Subtype.ext (hu _ (Fin.find_spec _)))

theorem select_no {k : Nat} {P : Fin k → Prop} {d : DecidablePred P}
    {yes : ∀ j, P j → α} {no : α} (h : ∀ j, ¬P j) : @select α k P d yes no = no :=
  dite_eq_right (not_exists.mpr h)

end

scoped instance (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) :
    Decidable (SingletonCase E η c) :=
  decidable_of_iff
    ((∀ j, j = c) ∧ (∀ _ : Fin (ι.ctors s c).nfields, False) ∧
      (∀ _ : Fin (ι.ctors s c).nrecFields, False) ∧ ¬IsStructure ι s c)
    ⟨fun ⟨hu, hf, hr, hn⟩ => ⟨hu, ⟨hf⟩, ⟨hr⟩, hn⟩,
      fun h => ⟨h.unique, h.fields.elim, h.recursive.elim, h.nonstruct⟩⟩

variable (s : Fin ι.nsorts) (F : Eliminator ζ ℓ n ι)

variable (E) in
def stuckRecr (a : Expr ζ ℓ n) : Option (Expr ζ ℓ n) :=
  select (IsStructure ι s) (fun c _ => some (F.iotaRhs E s c
    (fun f => .proj f.val a) (fun j => .proj ((ι.ctors s c).nfields + j.val) a))) none

def projStep (idx : Nat) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .ctor (ι := ι) _ s c _ _ _ fs rs => ((ι.ctors s c).field? idx).map (Sum.elim fs rs)
  | _ => none

def betaStep (a : Expr ζ ℓ n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .lam _ b => some (b.inst a)
  | _ => none

def quotIotaStep (f : Expr ζ ℓ n) : Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .quotMk _ _ _ _ b => some (.app f b)
  | _ => none

end Metalean.Checker.Shared.Redex
