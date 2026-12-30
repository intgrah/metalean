/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inversion

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {Γ Γ₁ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {Γ₂ : Ctx ζ ℓ 0 m} {P : Level ℓ → Prop}

theorem TeleWF.appendCtxWF :
    E[Γ] ⊢ Δ ctx[P] →
    E[Γ] ⊢ ok →
    E[Γ ++ Δ] ⊢ ok := by
  intro hWF hΓ
  induction hWF with
  | nil => exact hΓ
  | snoc hΔ ht ih =>
    have ⟨u, _, ht⟩ := ht
    exact ih.snoc ⟨u, ht⟩

theorem TeleWF.ctxWF (hΓ : E[.nil] ⊢ Γ ctx[P]) : E[Γ] ⊢ ok := by
  simpa using hΓ.appendCtxWF .nil

theorem CtxWF.teleWF (hΓ : E[Γ] ⊢ ok) :
    E[.nil] ⊢ Γ ctx := by
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih ⟨u, trivial, by simpa using ht⟩

theorem TeleWF.append {k : Nat} {Θ : Ctx ζ ℓ m k} (hΔ : E[Γ] ⊢ Δ ctx[P])
    (hΘ : E[Γ ++ Δ] ⊢ Θ ctx[P]) :
    E[Γ] ⊢ (Δ ++ Θ) ctx[P] := by
  induction hΘ with
  | nil => simpa using hΔ
  | snoc _ hA ih =>
    rw [Tele.append_assoc] at hA
    exact .snoc ih hA

theorem TeleWF.of_append {k : Nat} {Θ : Ctx ζ ℓ m k} (h : E[Γ] ⊢ (Δ ++ Θ) ctx[P]) :
    E[Γ] ⊢ Δ ctx[P] ∧ E[Γ ++ Δ] ⊢ Θ ctx[P] := by
  induction Θ with
  | nil => exact ⟨h, .nil⟩
  | snoc Θ t ih =>
    have .snoc h ht := h
    have ⟨hΔ, hΘ⟩ := ih h
    refine ⟨hΔ, .snoc hΘ ?_⟩
    rw [Tele.append_assoc]
    exact ht

theorem SubstWF.var {Δ : Ctx ζ ℓ 0 n} (v : Var n) :
    E[Γ] ⊢ Subst.id ⊣ Δ →
    E[Γ] ⊢ .var v : Γ.get v := by
  intro h
  exact (Defeq.var_inv (h v)).conv (h v)

theorem SubstWF.id_of_id {Δ : Ctx ζ ℓ 0 n} :
    E[Γ] ⊢ Subst.id ⊣ Δ →
    E[Γ] ⊢ Subst.id ⊣ Γ :=
  fun h v => by rw [Expr.subst_id]; exact h.var v

theorem SubstWF.snoc_id {Δ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} :
    E[Γ] ⊢ Subst.id ⊣ Δ →
    E[Δ] ⊢ t typ →
    E[Γ.snoc t] ⊢ Subst.id ⊣ Δ.snoc t := by
  intro h ht
  simpa [SubstWF] using SubstEq.lift ht h

theorem SubstWF.append_id (hΔ : E[Γ₁] ⊢ Δ ctx[P]) :
    E[Γ] ⊢ Subst.id ⊣ Γ₁ →
    E[Γ ++ Δ] ⊢ Subst.id ⊣ Γ₁ ++ Δ := by
  intro h
  induction hΔ with
  | nil => exact h
  | snoc _ ht ih =>
    have ⟨u, _, ht⟩ := ht
    exact ih.snoc_id ⟨u, ht⟩

theorem SubstCongr.ofAppend {a : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a m} {σ₁ σ₂ : Subst ζ ℓ m n}
    (h : ∀ i : Var m, i.val < a → σ₁ i = σ₂ i) :
    E[Γ₀] ⊢ Δ ctx[P] →
    E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ ++ Δ →
    E[Γ] ⊢ σ₂ ⊣ Γ₀ ++ Δ ∧ SubstCongr E Γ (Γ₀ ++ Δ) σ₁ σ₂ := by
  intro hΔ hσ
  induction hΔ with
  | nil =>
    obtain rfl : σ₁ = σ₂ := funext fun i => h i i.isLt
    exact ⟨hσ.left, .same hσ.left⟩
  | @snoc m Δ t _ ht ih =>
    have ⟨u, _, ht⟩ := ht
    have ⟨h₂, hp⟩ := ih (σ₁ := Subst.wk.comp σ₁) (σ₂ := Subst.wk.comp σ₂)
      (fun i hi => h i.castSucc hi) hσ.wk_comp
    have ha : E[Γ] ⊢ σ₁ (Fin.last m) ≡ σ₂ (Fin.last m) : t.subst (Subst.wk.comp σ₁) := by
      simpa [Expr.wk_subst] using hσ (Fin.last m)
    have ha₂ := Defeq.defeqDF (ht.substitution_congr hp) ha.right
    have hr := SubstEq.extend ha₂ h₂
    have hc := hp.extend ⟨u, ht⟩ ha
    rw [Subst.extend_wk_comp] at hr
    rw [Subst.extend_wk_comp, Subst.extend_wk_comp] at hc
    exact ⟨hr, hc⟩

theorem SubstWF.snoc_congr_id {Γ₂ : Ctx ζ ℓ 0 n} {A₁ A₂ : Expr ζ ℓ n} {u : Level ℓ}
    (h₁ : E[Γ₁] ⊢ Subst.id ⊣ Γ₂) (h₂ : E[Γ₂] ⊢ Subst.id ⊣ Γ₁)
    (h : E[Γ₁] ⊢ A₁ ≡ A₂ : .sort u) :
    E[Γ₁.snoc A₁] ⊢ Subst.id ⊣ Γ₂.snoc A₂ ∧ E[Γ₂.snoc A₂] ⊢ Subst.id ⊣ Γ₁.snoc A₁ := by
  have e : E[Γ₂] ⊢ A₁ ≡ A₂ : .sort u := by simpa using h.substitution h₂
  exact ⟨.snocConv (.ofDefEq h.symm) (h₁.snoc_id ⟨_, e.right⟩),
    .snocConv (.ofDefEq e) (h₂.snoc_id ⟨_, h.left⟩)⟩

/--
Corresponding types are definitionally equal at a common sort in `Γ` extended by
the preceding declarations of `Δ₁`.
-/
def TeleEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ₁ Δ₂ : Ctx ζ ℓ n m) : Prop :=
  Tele.Forall₂ (fun Δ _ A B => ∃ u, E[Γ ++ Δ] ⊢ A ≡ B : .sort u) Δ₁ Δ₂

@[inherit_doc TeleEq] macro:65
  E:term:66 "[" Γ:term "]" " ⊢ " Ξ₁:term:51 " ≡ " Ξ₂:term:arg &" ctx" : term =>
  `(TeleEq $E $Γ $Ξ₁ $Ξ₂)

@[app_unexpander TeleEq]
meta def TeleEq.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $Ξ₁ $Ξ₂) => `($E[$Γ] ⊢ $Ξ₁ ≡ $Ξ₂ ctx)
  | _ => throw ()

theorem TeleWF.substN_congr {k : Nat} {Θ : Ctx ζ ℓ 0 m}
    {Ξ : Ctx ζ ℓ m (m + k)} {ψ₁ ψ₂ : Subst ζ ℓ m n} (hΞ : E[Θ] ⊢ Ξ ctx[P]) (hΘ : E[Θ] ⊢ ok) :
    E[Γ] ⊢ ψ₁ ≡ ψ₂ ⊣ Θ →
    E[Γ] ⊢ Ξ.substN ψ₁ k ≡ (Ξ.substN ψ₂ k) ctx := by
  intro h
  induction Ξ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Ξ t ih =>
    have .snoc hΞ ⟨_, _, ht⟩ := hΞ
    exact .snoc (ih hΞ) ⟨_, ht.substitution_congr (.ofEq (TeleWF.appendCtxWF hΞ hΘ) (h.liftN hΞ))⟩

namespace TeleEq

variable {Δ₁ Δ₂ : Ctx ζ ℓ n m}

theorem left (h : E[Γ] ⊢ Δ₁ ≡ Δ₂ ctx) : E[Γ] ⊢ Δ₁ ctx := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih =>
    have ⟨u, ht⟩ := h
    exact .snoc ih ⟨u, trivial, ht.left⟩

theorem append {k : Nat} {Θ₁ Θ₂ : Ctx ζ ℓ m k}
    (hΔ : E[Γ] ⊢ Δ₁ ≡ Δ₂ ctx) (hΘ : E[Γ ++ Δ₁] ⊢ Θ₁ ≡ Θ₂ ctx) :
    E[Γ] ⊢ Δ₁ ++ Θ₁ ≡ (Δ₂ ++ Θ₂) ctx := by
  induction hΘ with
  | nil => exact hΔ
  | snoc _ h ih =>
    rw [Tele.append_assoc] at h
    exact .snoc ih h

theorem append_id {Γ₂ : Ctx ζ ℓ 0 n} (h : E[Γ₁] ⊢ Δ₁ ≡ Δ₂ ctx)
    (h₁ : E[Γ₁] ⊢ Subst.id ⊣ Γ₂) (h₂ : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) :
    E[Γ₁ ++ Δ₁] ⊢ Subst.id ⊣ Γ₂ ++ Δ₂ ∧ E[Γ₂ ++ Δ₂] ⊢ Subst.id ⊣ Γ₁ ++ Δ₁ := by
  induction h with
  | nil => exact ⟨h₁, h₂⟩
  | snoc _ h ih =>
    have ⟨_, ht⟩ := h
    exact ih.1.snoc_congr_id ih.2 ht

theorem pi {e₁ e₂ : Expr ζ ℓ m} {u : Level ℓ} (h : E[Γ] ⊢ Δ₁ ≡ Δ₂ ctx) :
    E[Γ ++ Δ₁] ⊢ e₁ ≡ e₂ : .sort u →
    ∃ v, E[Γ] ⊢ Δ₁.pi e₁ ≡ Δ₂.pi e₂ : .sort v := by
  intro he
  induction h generalizing u with
  | nil => exact ⟨u, he⟩
  | snoc _ h ih =>
    have ⟨_, ht⟩ := h
    exact ih (.forallEDF ht he (ht.snocConv he))

theorem lam {e₁ e₂ t : Expr ζ ℓ m} (h : E[Γ] ⊢ Δ₁ ≡ Δ₂ ctx) :
    E[Γ ++ Δ₁] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ Δ₁.lam e₁ ≡ Δ₂.lam e₂ : Δ₁.pi t := by
  intro he
  induction h with
  | nil => exact he
  | snoc _ h ih =>
    have ⟨_, hA⟩ := h
    have ⟨_, ht⟩ := he.regular
    exact ih (.lamDF hA ht (hA.snocConv ht) he (hA.snocConv he))

end TeleEq

theorem SubstEq.extendFamily {a b k : Nat} {Γ₀ : Ctx ζ ℓ 0 a} {Γ₁ : Ctx ζ ℓ 0 b}
    {Δ : Ctx ζ ℓ a (a + k)} {σ₁ σ₂ : Subst ζ ℓ a b}
    {xs₁ xs₂ : Fin k → Expr ζ ℓ b} :
    E[Γ₁] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ →
    (∀ p, E[Γ₁] ⊢ xs₁ p ≡ xs₂ p :
      (Δ.proj p).subst
        (Fin.append σ₁ fun previous : Fin p.val =>
          xs₁ (previous.castLE p.isLt.le))) →
    E[Γ₁] ⊢ Fin.append σ₁ xs₁ ≡ Fin.append σ₂ xs₂ ⊣ Γ₀ ++ Δ := by
  intro hσ hxs v
  cases v using Fin.addCases with
  | left p => simpa using hσ p
  | right p => simpa [Ctx.get_subst_append_right] using hxs p

theorem TeleWF.proj_isType {a b k : Nat} {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b}
    {Δ : Ctx ζ ℓ a (a + k)} (hΔ : E[Γ₀] ⊢ Δ ctx[P]) {σ : Subst ζ ℓ a b}
    {xs : Fin k → Expr ζ ℓ b} (p : Fin k) :
    E[Γ] ⊢ σ ⊣ Γ₀ →
    (∀ q : Fin k, q < p → E[Γ] ⊢ xs q :
      (Δ.proj q).subst
        (Fin.append σ fun previous : Fin q.val =>
          xs (previous.castLE q.isLt.le))) →
    E[Γ] ⊢ (Δ.proj p).subst
      (Fin.append σ fun previous : Fin p.val =>
        xs (previous.castLE p.isLt.le)) typ := by
  intro hσ hxs
  induction Δ using Tele.addInduction with
  | nil => exact p.elim0
  | snoc k Δ t ih =>
    have .snoc hΔ hA := hΔ
    cases p using Fin.lastCases with
    | cast p =>
      simpa using ih (xs := fun q => xs q.castSucc) hΔ p
        (fun q hq => by simpa using hxs q.castSucc (by simpa using hq))
    | last =>
      have hfam := SubstEq.extendFamily (xs₁ := fun q => xs q.castSucc)
        hσ fun q => by simpa using hxs q.castSucc (by simp)
      have ⟨u, _, ht⟩ := hA
      refine ⟨u, ?_⟩
      have := ht.substitution hfam
      simpa

theorem TeleWF.entry_isType_nil {m : Nat} {Θ : Ctx ζ ℓ 0 m}
    (hΘ : E[.nil] ⊢ Θ ctx[P]) {xs : Fin m → Expr ζ ℓ n} (p : Nat) (hp : p < m) :
    (∀ q (hq : q < p), E[Γ] ⊢ xs ⟨q, by omega⟩ :
      (Θ.entry (Nat.zero_le q) (by omega)).subst
        fun w : Var q => xs (w.castLE (by omega))) →
    E[Γ] ⊢ (Θ.entry (Nat.zero_le p) hp).subst
      (fun w : Var p => xs (w.castLE (by omega))) typ := by
  intro hxs
  induction hΘ with
  | nil => omega
  | @snoc m Δ t hΔ ht ih =>
    have ⟨u, _, ht⟩ := ht
    simp at ht
    by_cases hpm : p = m
    · subst hpm
      have hσ : E[Γ] ⊢ (fun w : Var p => xs (w.castLE (by omega))) ⊣ Δ := fun v => by
        rw [Ctx.get_subst Δ _ v v.val v.isLt rfl]
        have := hxs v.val v.isLt
        simp only [Ctx.entry, v.isLt.ne] at this
        exact this
      exact ⟨u, by simpa using ht.substitution hσ⟩
    · have := ih (xs := fun w => xs w.castSucc) (by omega) fun q hq => by
        have := hxs q hq
        simpa! [show q ≠ m by omega] using this
      simpa! [hpm] using this

theorem Defeq.wkN {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {e₁ e₂ t : Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ ++ Δ] ⊢ e₁.wkN k ≡ e₂.wkN k : t.wkN k := by
  intro h
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ t ih => simpa! using ih.wk t

theorem CtxWF.pi_congr (hΓ : E[Γ] ⊢ ok) {u v : Expr ζ ℓ n} :
    E[Γ] ⊢ u ≡ v typ →
    E[.nil] ⊢ Γ.pi u ≡ Γ.pi v typ := by
  intro h
  induction hΓ with
  | nil => exact h
  | snoc _ ht ih => exact ih (.forallE_congr ht.typeEq h)

@[typing_rule]
theorem Ctx.pi_isType {e : Expr ζ ℓ m} {l : Level ℓ} :
    E[Γ ++ Δ] ⊢ ok →
    E[Γ ++ Δ] ⊢ e : .sort l →
    ∃ l₁ : Level ℓ, E[Γ] ⊢ Δ.pi e : .sort l₁ := by
  intro hΓΔ he
  induction Δ generalizing l with
  | nil => exact ⟨l, he⟩
  | snoc Δ t ih =>
    have .snoc hΓΔ ⟨l₁, ht⟩ := hΓΔ
    exact ih hΓΔ (.forallEDF ht he he)

theorem Ctx.pi_isType_inv (Δ : Ctx ζ ℓ n m) {e : Expr ζ ℓ m} {l : Level ℓ} :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ Δ.pi e : .sort l →
    E[Γ ++ Δ] ⊢ ok ∧
    E[Γ ++ Δ] ⊢ e typ := by
  intro hΓ h
  induction Δ with
  | nil => exact ⟨hΓ, l, h⟩
  | snoc Δ t ih =>
    have ⟨hΓΔ, v, hforall⟩ := ih h
    have ⟨ht, he⟩ := hforall.forallE_inv
    exact ⟨hΓΔ.snoc ht, he⟩

@[typing_rule]
theorem Ctx.lam_congr {e₁ e₂ t : Expr ζ ℓ m} :
    E[Γ] ⊢ Δ ctx[P] →
    E[Γ ++ Δ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ Δ.lam e₁ ≡ Δ.lam e₂ : Δ.pi t := by
  intro hΓΔ he
  induction Δ with
  | nil => exact he
  | snoc Δ t₁ ih =>
    have .snoc hΓΔ ⟨_, _, ht₁⟩ := hΓΔ
    have ⟨_, ht⟩ := he.regular
    exact ih hΓΔ (.lamDF ht₁ ht ht he he)

@[typing_rule]
theorem Ctx.pi_applyBound {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    {e : Expr ζ ℓ n} {t : Expr ζ ℓ (n + k)} :
    E[Γ ++ Δ] ⊢ ok →
    E[Γ] ⊢ e : Δ.pi t →
    E[Γ ++ Δ] ⊢ e.applyBound k : t := by
  intro hΓΔ he
  induction Δ using Tele.addInduction with
  | nil => exact he
  | snoc k Δ t₁ ih =>
    have .snoc (hΓΔ : E[Γ ++ Δ] ⊢ ok) ht₁ := hΓΔ
    have hf : E[(Γ ++ Δ).snoc t₁] ⊢ (e.applyBound k).wk :
        .forallE t₁.wk (t.wkFrom (n + k)) := by
      simpa [Expr.wk] using (ih hΓΔ he).wk t₁
    simpa! [Expr.inst_wkFrom_last] using hf.app (CtxWF.varLast (hΓΔ.snoc ht₁))

@[typing_rule]
theorem Ctx.pi_applyFamily {k : Nat} {Δ : Ctx ζ ℓ m (m + k)} {σ : Subst ζ ℓ m n}
    {e₁ e₂ : Expr ζ ℓ n} {t : Expr ζ ℓ (m + k)}
    {xs₁ xs₂ : Fin k → Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : (Δ.pi t).subst σ →
    (∀ p, E[Γ] ⊢ xs₁ p ≡ xs₂ p :
      (Δ.proj p).subst
        (Fin.append σ fun previous => xs₁ (previous.castLE p.isLt.le))) →
    E[Γ] ⊢ e₁.apps xs₁ ≡ e₂.apps xs₂ : t.subst (Fin.append σ xs₁) := by
  intro he hxs
  induction Δ using Tele.addInduction with
  | nil => simpa [Ctx.pi] using he
  | snoc k Δ t₁ ih =>
    have hprefix := ih (xs₁ := fun i => xs₁ i.castSucc) he (fun i => by simpa using hxs i.castSucc)
    have hlast := hxs (Fin.last k)
    simp only [Fin.val_last, proj_last] at hlast
    rw [Expr.subst] at hprefix
    rw [Expr.apps_last, Expr.apps_last]
    simpa! [Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using
      hprefix.app hlast

theorem Ctx.lam_applyFamily {k : Nat} {Δ : Ctx ζ ℓ m (m + k)} {σ : Subst ζ ℓ m n}
    {e t : Expr ζ ℓ (m + k)} {xs : Fin k → Expr ζ ℓ n} :
    E[Γ] ⊢ σ ⊣ Γ₂ →
    E[Γ₂] ⊢ Δ ctx[P] →
    (∀ p, E[Γ] ⊢ xs p :
      (Δ.proj p).subst (Fin.append σ fun previous => xs (previous.castLE p.isLt.le))) →
    E[Γ₂ ++ Δ] ⊢ e : t →
    E[Γ] ⊢ ((Δ.lam e).subst σ).apps xs ≡
      e.subst (Fin.append σ xs) : t.subst (Fin.append σ xs) := by
  intro hσ hΔ hxs he
  induction Δ using Tele.addInduction with
  | nil => simpa using he.substitution hσ
  | snoc k Δ₀ t₁ ih =>
    have .snoc hΔ ⟨u₁, _, ht₁⟩ := hΔ
    have ⟨_, ht⟩ := he.regular
    let xs₀ : Fin k → Expr ζ ℓ n := fun p => xs p.castSucc
    have hprefix (p : Fin k) : E[Γ] ⊢ xs₀ p :
        (Ctx.proj p Δ₀).subst (Fin.append σ fun previous => xs₀ (previous.castLE p.isLt.le)) := by
      simpa [xs₀] using hxs p.castSucc
    have hlast := hxs (Fin.last k)
    simp only [Fin.val_last, proj_last] at hlast
    have hfun := ih hΔ hprefix (.lamDF ht₁ ht ht he he)
    have hτ := SubstEq.extendFamily hσ hprefix
    have hbeta := (he.substitution (hτ.lift ⟨u₁, ht₁⟩)).beta_inst hlast
    rw [Expr.subst, Expr.subst] at hfun
    rw [Expr.apps_last]
    simpa! [xs₀, Ctx.lam, Subst.extend, ← Fin.append_snoc,
      ← Fin.init_def] using (hfun.app hlast).trans hbeta

theorem TeleWF.ofEntries {k : Nat} {ts : (i : Fin k) → Expr ζ ℓ (n + i.val)}
    (hts : ∀ i, ∃ u, P u ∧
      E[Γ ++ Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)] ⊢ ts i : .sort u) :
    E[Γ] ⊢ (Ctx.ofEntries ts) ctx[P] := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .snoc (ih fun i => hts i.castSucc) (hts (Fin.last k))

theorem Ctx.get_append_ofEntries {k : Nat} {ts : (i : Fin k) → Expr ζ ℓ (n + i.val)}
    {us : Fin k → Level ℓ}
    (hts : ∀ i, E[Γ ++ Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)] ⊢
      ts i : .sort (us i)) (f : Fin k) :
    E[Γ ++ Ctx.ofEntries ts] ⊢ (Γ ++ Ctx.ofEntries ts).get (Fin.natAdd n f) : .sort (us f) := by
  induction f using Fin.lastInduction with
  | last k =>
    rw [Ctx.ofEntries, Tele.append_snoc, Fin.natAdd_last, Ctx.get_last]
    exact (hts (Fin.last k)).wk _
  | @cast k f ih =>
    rw [Ctx.ofEntries, Tele.append_snoc, Ctx.get_snoc _ _ _ (by simp; omega)]
    exact (ih (ts := fun i => ts i.castSucc) fun i => hts i.castSucc).wk _

theorem TeleWF.ofTypes {k : Nat} {ts : Fin k → Expr ζ ℓ n}
    (hts : ∀ i, ∃ u, P u ∧ E[Γ] ⊢ ts i : .sort u) :
    E[Γ] ⊢ (Ctx.ofTypes ts) ctx[P] := by
  apply TeleWF.ofEntries
  intro i
  have ⟨u, hu, ht⟩ := hts i
  exact ⟨u, hu, by simpa using ht.wkN⟩

theorem Ctx.pi_ofTypes_congr {k : Nat} {ts₁ ts₂ : Fin k → Expr ζ ℓ n}
    {e₁ e₂ : Expr ζ ℓ (n + k)} {u : Level ℓ} :
    (∀ i, ∃ u, E[Γ] ⊢ ts₁ i ≡ ts₂ i : .sort u) →
    E[Γ ++ Ctx.ofTypes ts₁] ⊢ e₁ ≡ e₂ : .sort u →
    ∃ v, E[Γ] ⊢ Ctx.pi e₁ (Ctx.ofTypes ts₁) ≡
      Ctx.pi e₂ (Ctx.ofTypes ts₂) : .sort v := by
  intro hts he
  induction k generalizing u with
  | zero => exact ⟨u, he⟩
  | succ k ih =>
    have ⟨v, ht⟩ := hts (Fin.last k)
    have ht := ht.wkN (Δ := Ctx.ofTypes fun i => ts₁ i.castSucc)
    simp only [Expr.wkN_sort] at ht
    exact ih (fun i => hts i.castSucc) (.forallEDF ht he (ht.snocConv he))

theorem SubstEq.get {σ₁ σ₂ : Subst ζ ℓ n m} (v : Var n) :
    E[Γ₁] ⊢ ok →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    ∃ u, E[Γ₂] ⊢ (Γ₁.get v).subst σ₁ ≡ (Γ₁.get v).subst σ₂ : .sort u :=
  fun hΓ h =>
    have ⟨u, ht⟩ := hΓ.get v
    ⟨u, ht.substitution_congr (.ofEq hΓ h)⟩

namespace SubstEq

variable {σ₁ σ₂ σ₃ : Subst ζ ℓ n m}

theorem symm :
    E[Γ₁] ⊢ ok →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₂ ≡ σ₁ ⊣ Γ₁ :=
  fun hΓ h v => have ⟨_, ht⟩ := h.get v hΓ; .defeqDF ht (h v).symm

theorem trans :
    E[Γ₁] ⊢ ok →
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₂ ≡ σ₃ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₁ ≡ σ₃ ⊣ Γ₁ :=
  fun hΓ h₁ h₂ v => have ⟨_, ht⟩ := h₁.get v hΓ; (h₁ v).trans (.defeqDF ht.symm (h₂ v))

end SubstEq

section

variable {p : Nat} {Γ₃ : Ctx ζ ℓ 0 p}

theorem SubstWF.comp {σ₁ : Subst ζ ℓ n m} {σ₂ : Subst ζ ℓ m p} :
    E[Γ₂] ⊢ σ₁ ⊣ Γ₁ →
    E[Γ₃] ⊢ σ₂ ⊣ Γ₂ →
    E[Γ₃] ⊢ σ₁.comp σ₂ ⊣ Γ₁ := by
  intro hσ₁ hσ₂ v
  simpa using (hσ₁ v).substitution hσ₂

theorem SubstEq.comp {σ₁ σ₁' : Subst ζ ℓ n m} {σ₂ σ₂' : Subst ζ ℓ m p} :
    E[Γ₂] ⊢ ok →
    E[Γ₂] ⊢ σ₁ ≡ σ₁' ⊣ Γ₁ →
    E[Γ₃] ⊢ σ₂ ≡ σ₂' ⊣ Γ₂ →
    E[Γ₃] ⊢ σ₁.comp σ₂ ≡ σ₁'.comp σ₂' ⊣ Γ₁ :=
  fun hΓ₂ hσ₁ hσ₂ v => by
    simpa using (hσ₁ v).substitution_congr (.ofEq hΓ₂ hσ₂)

end

end Metalean
