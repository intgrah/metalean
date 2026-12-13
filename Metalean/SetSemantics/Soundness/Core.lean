/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
import Metalean.Syntax.Substitution

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n}

@[expose] def SemCtx (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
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

theorem Realizes.semCtx {m : Nat} {Δ : Ctx ζ ℓ n m} {Θ : SemTele n m}
    (h : Realizes ε ν (fun γ => ε[ν] ⊨ γ : Γ) Δ Θ) (δ : Slots m)
    (hδ : Reachable (fun γ => ε[ν] ⊨ γ : Γ) Θ δ) :
    ε[ν] ⊨ δ : (Γ ++ Δ) := by
  induction h with
  | nil =>
    have .nil hγ := hδ
    exact hγ
  | snoc _ hd ih =>
    have .snoc hp hx := hδ
    rw [← hd _ hp] at hx
    simpa using (ih _ hp).snoc hx

attribute [local instance 2000] Classical.allZFSetDefinable in
theorem Expr.denote_lam_mem_pi {b : Nat} {Δ : Ctx ζ ℓ n b} {body leaf : Expr ζ ℓ b}
    (hleaf : ∀ slots, Reachable (· = γ) (Δ.denote ε ν) slots →
      ε[ν; slots]⟦body⟧ ∈ ε[ν; slots]⟦leaf⟧) :
    ε[ν; γ]⟦Ctx.lam body Δ⟧ ∈ ε[ν; γ]⟦Ctx.pi leaf Δ⟧ := by
  induction Δ with
  | nil => exact hleaf γ (.nil rfl)
  | snoc Δ A ih =>
    refine ih (body := .lam A body) (leaf := .forallE A leaf) fun δ hδ => ?_
    refine Aczel.lam_mem_piMap fun value hv => ?_
    rw [app_map hv]
    exact hleaf (δ.snoc value) (.snoc (by simpa [Ctx.denote] using hδ) (by simpa using hv))

structure SemDefeq (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) (γ : Slots n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : ε[ν; γ]⟦e₁⟧ = ε[ν; γ]⟦e₂⟧
  mem : ε[ν; γ]⟦e₁⟧ ∈ ε[ν; γ]⟦t⟧

notation:65 ε:max "[" ν "; " γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ν γ e₁ e₂ t
notation:65 ε:max "[" γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ![] γ e₁ e₂ t

namespace SemDefeq

variable {e₁ e₂ e₃ t : Expr ζ ℓ n}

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

end Metalean
