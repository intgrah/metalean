/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Syntax.Eq
import Metalean.Typing.Substitution
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

namespace Quot

variable {α α' : Expr ζ ℓ n} {u : Level ℓ}

theorem relType_congr :
    E[Γ] ⊢ α ≡ α' : .sort u →
    E[Γ] ⊢ relType α ≡ relType α' : .sort (.imax u (.imax u .one)) :=
  fun hα =>
    .forallEDF hα
      (.forallEDF (hα.wk α) .sortDF .sortDF)
      (.forallEDF (hα.wk α') .sortDF .sortDF)

end Quot

section TypeFormers

variable {η : Head ζ .quot} {l : Level ℓ} {α r β f : Expr ζ ℓ n}

theorem Quot.motiveType_isType :
    E[Γ] ⊢ α : .sort l →
    E[Γ] ⊢ r : Quot.relType α →
    E[Γ] ⊢ Quot.motiveType η l α r typ :=
  fun hα hr => ⟨_, .forallEDF (.quotDF hα hr) .sortDF .sortDF⟩

theorem Quot.minorType_congr {α' r' β' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort l →
    E[Γ] ⊢ r ≡ r' : Quot.relType α →
    E[Γ] ⊢ β ≡ β' : Quot.motiveType η l α r →
    E[Γ] ⊢ Quot.minorType η l α r β ≡ Quot.minorType η l α' r' β' : .prop := by
  intro hα hr hβ
  have hαwk : E[Γ.snoc α] ⊢ α.wk ≡ α'.wk : .sort l := hα.wk α
  have hrwk : E[Γ.snoc α] ⊢ r.wk ≡ r'.wk : Quot.relType α.wk := by
    simpa [Expr.wk, Quot.relType] using hr.wk α
  have hvar : E[Γ.snoc α] ⊢ .var (Fin.last n) : α.wk := by
    have := Defeq.var (Γ := Γ.snoc α) (v := Fin.last n) (by rw [Ctx.get_last]; exact hαwk.left)
    rwa [Ctx.get_last] at this
  have hquotwk := Defeq.quotDF (η := η) hαwk.left hrwk.left
  have hmk : E[Γ.snoc α] ⊢ Quot.minorQuotMk η l α r ≡ Quot.minorQuotMk η l α' r' :
      .quot η l α.wk r.wk :=
    .quotMkDF hαwk hrwk hvar
  have hβwk : E[Γ.snoc α] ⊢ β.wk ≡ β'.wk : .forallE (.quot η l α.wk r.wk) .prop := by
    simpa [Quot.motiveType, Expr.wk] using hβ.wk α
  have happ : E[Γ.snoc α] ⊢ .app β.wk (Quot.minorQuotMk η l α r) ≡
      .app β'.wk (Quot.minorQuotMk η l α' r') : .prop :=
    .appDF (t' := .prop) hquotwk .sortDF hβwk hmk .sortDF
  simpa [Level.imax_zero, Expr.prop, Quot.minorType] using
    Defeq.forallEDF hα happ (hα.snocConv happ)

theorem Quot.eqApp_congr {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block) {l : Level ℓ} {α α' e₁ e₂ e₁' e₂' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort l →
    E[Γ] ⊢ e₁ ≡ e₁' : α →
    E[Γ] ⊢ e₂ ≡ e₂' : α →
    E[Γ] ⊢ Quot.eqApp ηeq l α e₁ e₂ ≡ Quot.eqApp ηeq l α' e₁' e₂' : .prop := by
  intro hα h₁ h₂
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηeq) (s := 0)
    (ls := ![l]) (ps₁ := ![α, e₁]) (ps₂ := ![α', e₁']) (is₁ := ![e₂]) (is₂ := ![e₂'])
    (fun
      | ⟨0, _⟩ => by simpa! [hEq, Inductive.paramType] using hα
      | ⟨1, _⟩ => by simpa! [hEq, Inductive.paramType] using h₁)
    (fun
      | ⟨0, _⟩ => by simpa! [hEq, Inductive.indexType, Ctx.proj] using h₂)
  rw [hEq] at h
  simpa [Quot.eqApp] using h

theorem Quot.compatType_congr {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block) {u l : Level ℓ} {α r β f α' r' β' f' : Expr ζ ℓ n} :
    E[Γ] ⊢ α ≡ α' : .sort u →
    E[Γ] ⊢ r ≡ r' : Quot.relType α →
    E[Γ] ⊢ β ≡ β' : .sort l →
    E[Γ] ⊢ f ≡ f' : .forallE α β.wk →
    E[Γ] ⊢ Quot.compatType ηeq l α r β f ≡ Quot.compatType ηeq l α' r' β' f' : .prop := by
  intro hα hr hβ hf
  have hα₁ : E[Γ.snoc α] ⊢ α.wk : .sort u := hα.left.wk α
  have hα₂ : E[(Γ.snoc α).snoc α.wk] ⊢ α.wk.wk : .sort u := hα₁.wk α.wk
  have ha₁ : E[Γ.snoc α] ⊢ .var (Fin.last n) : α.wk := by
    have := Defeq.var (Γ := Γ.snoc α) (v := Fin.last n) (by rw [Ctx.get_last]; exact hα₁)
    rwa [Ctx.get_last] at this
  have ha₂ : E[(Γ.snoc α).snoc α.wk] ⊢ .var ⟨n, by omega⟩ : α.wk.wk := by
    have h := ha₁.wk α.wk
    have hv : (Expr.var (Fin.last n) : Expr ζ ℓ (n + 1)).wk = .var ⟨n, by omega⟩ := by
      simp [Expr.wk, Expr.wkFrom]
      exact Fin.ext rfl
    rwa [hv] at h
  have hb₂ : E[(Γ.snoc α).snoc α.wk] ⊢ .var ⟨n + 1, by omega⟩ : α.wk.wk := by
    have := Defeq.var (Γ := (Γ.snoc α).snoc α.wk) (v := Fin.last (n + 1))
      (by rw [Ctx.get_last]; exact hα₂)
    rwa [Ctx.get_last] at this
  have hr₂ : E[(Γ.snoc α).snoc α.wk] ⊢ r.wk.wk ≡ r'.wk.wk : Quot.relType α.wk.wk := by
    simpa [Expr.wk, Quot.relType] using (hr.wk α).wk α.wk
  have hcod : E[((Γ.snoc α).snoc α.wk).snoc α.wk.wk] ⊢
      Expr.forallE α.wk.wk.wk .prop : .sort (.imax u .one) :=
    .forallEDF (hα₂.wk _) .sortDF .sortDF
  have h₁ := Defeq.appDF hα₂ hcod hr₂ ha₂ (hcod.inst_congr ha₂)
  have h₁' : E[(Γ.snoc α).snoc α.wk] ⊢ r.wk.wk.app (.var ⟨n, by omega⟩) ≡
      r'.wk.wk.app (.var ⟨n, by omega⟩) :
      .forallE α.wk.wk .prop := by
    have hty : (Expr.forallE α.wk.wk.wk .prop).inst (.var ⟨n, by omega⟩) =
        Expr.forallE α.wk.wk (.prop : Expr ζ ℓ (n + 2 + 1)) := by
      rw [Expr.inst, Expr.subst, ← Expr.inst, Expr.inst_wk]
      rfl
    rwa [hty] at h₁
  have hP : E[(Γ.snoc α).snoc α.wk] ⊢
      (r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩) ≡
      (r'.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩) : .prop :=
    .appDF (t' := .prop) hα₂ .sortDF h₁' hb₂ .sortDF
  have hβ₃ := ((hβ.wk α).wk α.wk).wk
    ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))
  have hf₃ := ((hf.wk α).wk α.wk).wk
    ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))
  have hf₃' : E[((Γ.snoc α).snoc α.wk).snoc
      ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))] ⊢
      f.wk.wk.wk ≡ f'.wk.wk.wk : .forallE α.wk.wk.wk β.wk.wk.wk.wk := by
    simpa [Expr.wk] using hf₃
  have hα₃ := hα₂.wk ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))
  have ha₃ : E[((Γ.snoc α).snoc α.wk).snoc
      ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))] ⊢
      .var ⟨n, by omega⟩ : α.wk.wk.wk := by
    have h := ha₂.wk ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))
    have hv : (Expr.var ⟨n, by omega⟩ : Expr ζ ℓ (n + 2)).wk = .var ⟨n, by omega⟩ := by
      simp [Expr.wk, Expr.wkFrom]
    rwa [hv] at h
  have hb₃ : E[((Γ.snoc α).snoc α.wk).snoc
      ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))] ⊢
      .var ⟨n + 1, by omega⟩ : α.wk.wk.wk := by
    have h := hb₂.wk ((r.wk.wk.app (.var ⟨n, by omega⟩)).app (.var ⟨n + 1, by omega⟩))
    have hv : (Expr.var ⟨n + 1, by omega⟩ : Expr ζ ℓ (n + 2)).wk = .var ⟨n + 1, by omega⟩ := by
      simp [Expr.wk, Expr.wkFrom]
    rwa [hv] at h
  have hβ₄ := hβ₃.left.wk α.wk.wk.wk
  have hfa := Defeq.appDF hα₃ hβ₄ hf₃' ha₃ (hβ₄.inst_congr ha₃)
  have hfb := Defeq.appDF hα₃ hβ₄ hf₃' hb₃ (hβ₄.inst_congr hb₃)
  rw [Expr.inst_wk] at hfa hfb
  have heq := Quot.eqApp_congr hEq hβ₃ hfa hfb
  have h₃ := Defeq.forallEDF hP heq (hP.snocConv heq)
  have hd := hα.wk α
  have h₂ := Defeq.forallEDF hd h₃ (hd.snocConv h₃)
  have h := Defeq.forallEDF hα h₂ (hα.snocConv h₂)
  simp only [Level.imax_zero] at h
  exact h

end TypeFormers

end Metalean
