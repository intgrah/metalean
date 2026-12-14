/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.SetSemantics.Denotation
public import Metalean.SetSemantics.Telescope
import Metalean.SetTheory.ZFC.Aczel.Universe

@[expose] public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n} {e₁ e₂ e₃ t : Expr ζ ℓ n}

def SemCtx (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
    (γ : Slots n) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  ∀ v, γ v ∈ ε[ν; γ]⟦Γ.get v⟧

notation:65 ε:max "[" ν "]" " ⊨ " γ " : " Γ:lead => SemCtx ε ν γ Γ

theorem SemCtx.nil {γ : Slots 0} : ε[ν] ⊨ γ : #t[] := nofun

theorem SemCtx.snoc {t : Expr ζ ℓ n} {x : ZFSet}
    (hΓ : ε[ν] ⊨ γ : Γ) (hx : x ∈ ε[ν; γ]⟦t⟧) :
    ε[ν] ⊨ γ.snoc x : Γ.snoc t := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa using hx
  | cast v => simpa using hΓ v

structure SemDefeq (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) (γ : Slots n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : ε[ν; γ]⟦e₁⟧ = ε[ν; γ]⟦e₂⟧
  mem : ε[ν; γ]⟦e₁⟧ ∈ ε[ν; γ]⟦t⟧

notation:65 ε:max "[" ν "; " γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ν γ e₁ e₂ t
notation:65 ε:max "[" γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ![] γ e₁ e₂ t

namespace SemDefeq

theorem symm :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₁ : t
  | ⟨heq, hmem⟩ => ⟨heq.symm, heq ▸ hmem⟩

theorem trans :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₃ : t →
    ε[ν; γ] ⊨ e₁ ≡ e₃ : t
  | ⟨heq₁, hmem₁⟩, ⟨heq₂, _⟩ => ⟨heq₁.trans heq₂, hmem₁⟩

end SemDefeq

def SemDecls (E : Env ζ) (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) : Prop :=
  ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level ℓ),
  ε (.const η ls) ∈ ε[ν; ![]]⟦(E.get η).constType{ls}⟧

def SemSound (E : Env ζ) (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) : Prop :=
  ∀ {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}, E[Γ] ⊢ e₁ ≡ e₂ : t →
  ∀ γ, ε[ν] ⊨ γ : Γ → ε[ν; γ] ⊨ e₁ ≡ e₂ : t

@[simp] theorem Expr.denote_falseTy {ν : Param 0 → Nat}
    {ε : Atom ζ 0 → ZFSet} {γ : Slots 0} :
    ε[ν; γ]⟦.falseTy⟧ = ∅ :=
  Aczel.pi_truth_id_eq_falsum

theorem con_wf {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (ν : Param 0 → Nat) :
    SemSound E ε ν → E.Con := by
  intro hsound hall
  have ⟨e, he⟩ := hall .falseTy (Expr.falseTy_isType E)
  have hi := hsound he ![] SemCtx.nil
  simpa using hi.mem

end Metalean
