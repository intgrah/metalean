/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Expansion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)} {Θ : Ctx ζ ℓ 0 m}
  {u : Level ℓ} {σ : Subst ζ ℓ n m} {a A : Expr ζ ℓ n}

theorem Valid.wkN (h : E[Γ] ⊨ a : A) :
    E[Γ ++ Δ] ⊨ a.wkN k : A.wkN k := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ C ih => exact ih.wk C

section
variable (hE : EnvWF E)
include hE

theorem Valid.piTeleLevel {Δ : Ctx ζ ℓ n m} {C : Expr ζ ℓ m}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u) :
    ∃ v, (v = Level.zero ↔ u = .zero) ∧ E[Γ] ⊨ Δ.pi C : .sort v := by
  induction Δ generalizing u with
  | nil => exact ⟨u, Iff.rfl, hc⟩
  | snoc Δ A ih =>
    have .snoc hΔ ha := hΔ
    have ⟨_, hv, ht⟩ := ih hΔ (ha.forallE hE hc)
    exact ⟨_, hv.trans (Level.imax_eq_zero_iff _ _), ht⟩

theorem Valid.piTele {Δ : Ctx ζ ℓ n m} {C : Expr ζ ℓ m}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u) :
    ∃ v, E[Γ] ⊨ Δ.pi C : .sort v := by
  have ⟨_, _, ht⟩ := hc.piTeleLevel hE hΔ
  exact ⟨_, ht⟩

theorem Valid.lamTele {Δ : Ctx ζ ℓ n m} {e C : Expr ζ ℓ m}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (he : E[Γ ++ Δ] ⊨ e : C) :
    E[Γ] ⊨ Δ.lam e : Δ.pi C := by
  induction Δ generalizing u with
  | nil => exact he
  | snoc Δ A ih =>
    have .snoc hΔ ha := hΔ
    exact ih hΔ (ha.forallE hE hc) (ha.lam hE hc he)

theorem DataType.apps {p : Nat} {Δ : Ctx ζ ℓ m (m + p)}
    {σ : Subst ζ ℓ m n} {xs : Fin p → Expr ζ ℓ n} {B : Expr ζ ℓ (m + p)}
    (hΓ : E[Γ] ⊢ ok) (hr : DataType E Γ ((Δ.pi B).subst σ))
    (hxs : ∀ i, E[Γ] ⊩ xs i :
      (Δ.entry (by omega) (by omega)).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))) :
    DataType E Γ (B.subst (Fin.append σ xs)) ∧
    ∀ {f}, E[Γ] ⊩ f : (Δ.pi B).subst σ →
      E[Γ] ⊩ f.apps xs : B.subst (Fin.append σ xs) := by
  induction Δ using Tele.addInduction with
  | nil => simp [Ctx.pi] at hr ⊢; exact hr
  | snoc p Δ A ih =>
    have ⟨hπ, hf⟩ := ih (B := .forallE A B) (xs := fun i => xs i.castSucc)
      hr (fun i => by simpa using hxs i.castSucc)
    have hlast := hxs (Fin.last p)
    simp at hlast
    rw [Expr.subst] at hπ
    have ⟨ht, ha⟩ := hπ.app hE hΓ hlast
    refine ⟨?_, fun h => ?_⟩
    · simpa! [Expr.inst_subst_lift, Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using ht
    rw [Expr.apps_last]
    simpa! [Expr.inst_subst_lift, Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using ha (hf h)

theorem Computable.apps {xs : Fin k → Expr ζ ℓ m} {f : Expr ζ ℓ m} {C : Expr ζ ℓ (n + k)}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs))
    (hf : E[Θ] ⊩ f : (Δ.pi C).subst σ) :
    E[Θ] ⊩ f.apps xs : C.subst (Fin.append σ xs) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => simpa [Ctx.pi] using hf
  | snoc k Δ A ih =>
    have .snoc hΔ ha := hΔ
    have hπ := ha.forallE hE hc
    cases xs using Fin.snocCases
    rw [Fin.append_snoc, ← Subst.extend] at w ⊢
    have ⟨w₀, hx⟩ := w.of_snoc
    have ht := hc.subst w
    rw [← Expr.inst_subst_lift _ C] at ht ⊢
    simpa! [Expr.apps_last] using Computable.app hE w.target (hπ.subst w₀) ht (ih hΔ hπ w₀ hf) hx

end

theorem ComputableSubst.of_append {xs : Fin k → Expr ζ ℓ m}
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs)) :
    ComputableSubst E Γ Θ σ :=
  ⟨w.target, fun i => by simpa using w.var (i.castAdd k)⟩

theorem ComputableSubst.entry {xs : Fin k → Expr ζ ℓ m}
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs)) (i : Fin k) :
    E[Θ] ⊩ xs i :
      (Δ.entry (by omega) (by omega)).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le)) := by
  have h := w.var (i.natAdd n)
  rw [Ctx.get_subst _ _ _ (n + i.val) (by omega) rfl,
    Ctx.entry_append_right Γ _ (by omega) (by simp) (by omega)] at h
  simpa using h

theorem ComputableSubst.snocFamily {l : Nat} {Ω : Ctx ζ ℓ 0 l} {τ : Subst ζ ℓ m l}
    {xs : Fin k → Expr ζ ℓ m} {A : Expr ζ ℓ (n + k)} {a : Expr ζ ℓ l}
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs))
    (hτ : Embedding E Θ Ω τ) (ha : E[Ω] ⊩ a : (A.subst (Fin.append σ xs)).subst τ) :
    let ρ := Fin.append (σ.comp τ) (Fin.snoc (fun i => (xs i).subst τ) a)
    ComputableSubst E (Γ ++ Δ.snoc A) Ω ρ := by
  dsimp only
  rw [Expr.subst_subst] at ha
  have wa := (w.map hτ).snoc (A := A) ha
  rw [Subst.append_comp] at wa
  simpa [Fin.append_snoc, Subst.extend, Subst.comp] using wa

theorem Computable.of_appsData {p : Nat} {f : Expr ζ ℓ n} {Ξ : Ctx ζ ℓ m (m + p)}
    {ρ : Subst ζ ℓ m n} {B : Expr ζ ℓ (m + p)}
    (hE : EnvWF E) (wf : ComputableSubst E Θ Γ ρ) (hr : DataType E Γ ((Ξ.pi B).subst ρ))
    (hf : E[Γ] ⊢ f : (Ξ.pi B).subst ρ)
    (hn : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ {q} {Ξ' : Ctx ζ ℓ m (m + q)}, Initial Ξ' Ξ →
      ∀ xs, ComputableSubst E (Θ ++ Ξ') Δ (Fin.append (ρ.comp σ) xs) →
      ∃ t, E[Δ] ⊢ (f.subst σ).apps xs ↠ t)
    (he : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ xs, ComputableSubst E (Θ ++ Ξ) Δ (Fin.append (ρ.comp σ) xs) →
      let C := B.subst (Fin.append (ρ.comp σ) xs)
      let g := (f.subst σ).apps xs
      DataType E Δ C → E[Δ] ⊢ g : C → E[Δ] ⊩ g : C) :
    E[Γ] ⊩ f : (Ξ.pi B).subst ρ := by
  induction Ξ using Tele.addInduction with
  | nil =>
    have h := he (.id wf.target) Fin.elim0 (by simpa using wf)
    simp at h
    exact h hr hf
  | snoc p Ξ A ih =>
    refine ih (B := .forallE A B) hr hf (fun {_ _ _} hσ {_ _} h => hn hσ (.snoc h)) ?_
    intro j Δ σ hσ xs w C g hπ hg
    simp only [C, Expr.subst] at hg hπ ⊢
    have ⟨_, hb, heq⟩ := hπ.pi_inv hE hσ.target
    rw [heq]
    refine ⟨hg, hn hσ (.snoc .refl) xs w, ?_⟩
    intro l Ω τ hτ a ha
    let ys := fun i => (xs i).subst τ
    have ht := hb hτ a ha
    have happ := (hg.substitution hτ.typed).app ha.typed
    have h := he (hσ.comp hτ) (Fin.snoc ys a) (by
      rw [← Subst.comp_assoc]
      exact w.snocFamily hτ ha)
    simp only [Expr.subst_subst, Subst.lift_comp_extend, Subst.append_comp] at ht ⊢
    simp [g, ys, Expr.apps_last, Fin.append_snoc, Expr.inst_subst_lift, Subst.extend, Subst.comp]
      at h ht happ ⊢
    exact h ht happ

theorem Computable.lamTele {B e : Expr ζ ℓ (m + k)}
    (hE : EnvWF E) (hΔ : E[Γ ++ Δ] ⊨ ok) (w : ComputableSubst E Γ Θ σ)
    (he : ∀ {l} {Ω : Ctx ζ ℓ 0 l} {τ : Subst ζ ℓ m l}, Embedding E Θ Ω τ →
      ∀ xs, ComputableSubst E (Γ ++ Δ) Ω (Fin.append (σ.comp τ) xs) →
      E[Ω] ⊩ B.subst (Fin.append τ xs) : .sort u ∧
      E[Ω] ⊩ e.subst (Fin.append τ xs) : B.subst (Fin.append τ xs)) :
    E[Θ] ⊩ (Δ.substN σ k).lam e : (Δ.substN σ k).pi B := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => simpa using (he (.id w.target) Fin.elim0 (by simpa using w)).2
  | snoc k Δ A ih =>
    have .snoc (u := v) hΔ hd := hΔ
    refine ih (B := .forallE (A.subst (σ.liftN k)) B) (e := .lam (A.subst (σ.liftN k)) e)
      (u := .imax v u) hΔ ?_
    intro l Ω τ hτ xs wx
    simp only [Expr.subst, Expr.subst_subst, Subst.liftN_comp_append]
    refine Computable.lam hE hτ.target (hd.subst wx) ?_
    intro j Ξ ρ hρ a ha
    have hb := he (hτ.comp hρ) (Fin.snoc (fun i => (xs i).subst ρ) a) (by
      rw [← Subst.comp_assoc]
      exact wx.snocFamily hρ ha)
    simp only [Expr.subst_subst, Subst.lift_comp_extend, Subst.append_comp]
    simpa! [Subst.extend, ← Fin.append_snoc] using hb

theorem Valid.applyBound {C : Expr ζ ℓ (n + k)} (hE : EnvWF E)
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (hf : E[Γ] ⊨ a : Δ.pi C) :
    E[Γ ++ Δ] ⊨ a.applyBound k : C := by
  constructor
  intro m Θ σ w
  rw [← Fin.append_castAdd_natAdd (f := σ)] at w ⊢
  simpa [Expr.applyBound_eq_apps] using Computable.apps hE hΔ hc w (hf.subst w.of_append)

theorem ValidCtx.ofTypes {ts : Fin k → Expr ζ ℓ n} (hΓ : E[Γ] ⊨ ok)
    (ht : ∀ i, ∃ u, E[Γ] ⊨ ts i : .sort u) :
    E[Γ ++ Ctx.ofTypes ts] ⊨ ok := by
  induction k with
  | zero => exact hΓ
  | succ k ih =>
    have ⟨u, ha⟩ := ht (Fin.last k)
    refine .snoc (u := u) (ih (ts := fun i => ts i.castSucc) fun i => ht i.castSucc) ?_
    have h := ha.wkN (Δ := Ctx.ofTypes fun i : Fin k => ts i.castSucc)
    rw [Expr.wkN_sort] at h
    exact h

theorem ComputableSubst.extendFamily {xs : Fin k → Expr ζ ℓ m}
    (w : ComputableSubst E Γ Θ σ)
    (hxs : ∀ i, E[Θ] ⊩ xs i : (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))) :
    ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs) := by
  refine ⟨w.target, ?_⟩
  intro i
  cases i using Fin.addCases with
  | left p =>
    simp only [Ctx.get_append, Expr.wkN_subst_append, Fin.append_left]
    exact w.var p
  | right p =>
    rw [Ctx.get_subst _ _ _ (n + p.val) (by omega) rfl,
      Ctx.entry_append_right Γ _ (by omega) (by simp) (by omega)]
    simpa [Ctx.proj_eq_entry] using hxs p

theorem Valid.apps {xs : Fin k → Expr ζ ℓ n} {C : Expr ζ ℓ (n + k)} (hE : EnvWF E)
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (hf : E[Γ] ⊨ a : Δ.pi C)
    (hxs : ∀ i, E[Γ] ⊨ xs i :
      (Δ.proj i).subst (Fin.append Subst.id fun j => xs (j.castLE i.isLt.le))) :
    E[Γ] ⊨ a.apps xs : C.subst (Fin.append Subst.id xs) := by
  constructor
  intro m Θ σ w
  have hw : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ fun i => (xs i).subst σ) := by
    apply w.extendFamily
    intro i
    simpa [Subst.id] using (hxs i).subst w
  simpa [Subst.id] using Computable.apps hE hΔ hc hw (hf.subst w)

structure ValidSubst (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Θ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) : Prop where
  comp : ∀ {p} {Ξ : Ctx ζ ℓ 0 p} {ρ : Subst ζ ℓ m p}, ComputableSubst E Θ Ξ ρ →
    ComputableSubst E Γ Ξ (σ.comp ρ)

theorem Valid.substitution (hw : ValidSubst E Γ Θ σ) (h : E[Γ] ⊨ a : A) :
    E[Θ] ⊨ a.subst σ : A.subst σ := by
  refine ⟨fun w => ?_⟩
  simpa using h.subst (hw.comp w)

namespace ValidSubst

theorem of_valid
    (h : ∀ i, E[Θ] ⊨ σ i : (Γ.get i).subst σ) :
    ValidSubst E Γ Θ σ := by
  refine ⟨fun w => ⟨w.target, fun i => ?_⟩⟩
  simpa using (h i).subst w

theorem lift (h : ValidSubst E Γ Θ σ) (A : Expr ζ ℓ n) :
    ValidSubst E (Γ.snoc A) (Θ.snoc (A.subst σ)) σ.lift := by
  constructor
  intro p Ξ ρ w
  rw [← Subst.extend_wk_comp ρ] at w ⊢
  have ⟨w₀, ha⟩ := w.of_snoc
  rw [Expr.subst_subst] at ha
  rw [Subst.lift_comp_extend]
  exact (h.comp w₀).snoc ha

theorem liftN (h : ValidSubst E Γ Θ σ) (Δ : Ctx ζ ℓ n (n + k)) :
    ValidSubst E (Γ ++ Δ) (Θ ++ Δ.substN σ k) (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ A ih => exact ih.lift A

end ValidSubst

theorem ValidCtx.substN (hΔ : E[Γ ++ Δ] ⊨ ok) (hΘ : E[Θ] ⊨ ok)
    (hσ : ValidSubst E Γ Θ σ) : E[Θ ++ Δ.substN σ k] ⊨ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact hΘ
  | snoc k Δ A ih =>
    have .snoc hΔ ha := hΔ
    exact .snoc (ih hΔ) (ha.substitution (hσ.liftN Δ))

theorem ValidCtx.of_append (h : E[Γ ++ Δ] ⊨ ok) : E[Γ] ⊨ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc _ _ _ ih =>
    have .snoc h _ := h
    exact ih h

theorem ValidCtx.append_empty (h : E[Γ] ⊨ ok) (he : IsEmpty (Fin k)) :
    E[Γ ++ Δ] ⊨ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k => exact he.elim (Fin.last k)

theorem Computable.apps_empty {C : Expr ζ ℓ (n + k)} {f : Expr ζ ℓ m}
    (he : IsEmpty (Fin k)) (xs : Fin k → Expr ζ ℓ m)
    (hf : E[Θ] ⊩ f : (Δ.pi C).subst σ) :
    E[Θ] ⊩ f.apps xs : C.subst (Fin.append σ xs) := by
  induction Δ using Tele.addInduction with
  | nil => simpa [Ctx.pi] using hf
  | snoc k => exact he.elim (Fin.last k)

end Metalean.Normalisation
