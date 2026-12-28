/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Init.Data.Erased
public import Metalean.Checker.Acceleration.Rewrite
public import Metalean.Syntax.Env

@[expose] public section

namespace Metalean.Checker.Safe

open Acceleration (Rules)

structure Scope (sig : Sig) where
  {ζ : Sigs}
  env : Env ζ
  head : Head ζ sig

namespace Scope

variable {sig : Sig} {s s₁ s₂ s₃ : Scope sig}

def Extends (s₁ s₂ : Scope sig) : Prop :=
  ∃ pre : Env.Prefix s₁.env s₂.env, s₂.head = s₁.head.map pre.sigs

theorem Extends.sigs (h : s₁.Extends s₂) : s₁.ζ ≤ s₂.ζ := by
  have ⟨pre, _⟩ := h
  exact pre.sigs

theorem Extends.head (h : s₁.Extends s₂) : s₁.head.map h.sigs = s₂.head := by
  have ⟨_, he⟩ := h
  exact he.symm

theorem Extends.env (h : s₁.Extends s₂) : Nonempty (Env.Prefix s₁.env s₂.env) := by
  have ⟨pre, _⟩ := h
  exact ⟨pre⟩

theorem Extends.trans (h₁ : s₁.Extends s₂) (h₂ : s₂.Extends s₃) : s₁.Extends s₃ := by
  have ⟨pre₁, he₁⟩ := h₁
  have ⟨pre₂, he₂⟩ := h₂
  exact ⟨pre₁.trans pre₂, by rw [he₂, he₁]; rfl⟩

structure Table (A : Scope sig → Type) (s : Scope sig) where
  entries : Rules Nat (ι := fun s : Erased (Scope sig) =>
    {t : Erased (Scope sig) // s.out.Extends t.out})
    (fun _ i => i.val) (fun t => A t.out) (.mk s) := {}

variable {A : Scope sig → Type} (t : Table A s)

def Table.add (pos : Nat) (run : ∀ s' : Erased (Scope sig), s.Extends s'.out → A s'.out) :
    Table A s where
  entries := t.entries.insert pos {
    Valid u := s.Extends u.out
    push _ i h := h.trans i.property
    run := run
  } (by
    change s.Extends (Erased.mk s).out
    rw [Erased.out_mk]
    exact ⟨.refl, rfl⟩)

def Table.map (h : s.Extends s₂) : Table A s₂ where
  entries := t.entries.push ⟨.mk s₂, by simpa⟩

def Table.contains (pos : Nat) : Bool := t.entries.rules.entries.contains pos

@[inline] def Table.lookup (pos : Nat) : Option (A s) := by
  simpa using t.entries.lookup pos

end Scope

end Metalean.Checker.Safe
