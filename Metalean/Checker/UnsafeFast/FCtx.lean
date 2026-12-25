/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Instantiate

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.UnsafeFast

abbrev FCtx := Array FExpr

def FCtx.instTele (ts : FCtx) (us : Array FLevel) (args : FCtx) (n : Nat) : FCtx :=
  Array.ofFn fun j : Fin ts.size => ts[j]{us}.instFVars (args ++ FExpr.fvars n j)

instance (priority := high) : DecidableEq FCtx :=
  fun G₁ G₂ => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) G₁ G₂ fun _ => inferInstance

instance (priority := high) : BEq FCtx := instBEqOfDecidableEq

unsafe def FCtx.addrImpl (G : FCtx) : USize :=
  ptrAddrUnsafe G

@[implemented_by FCtx.addrImpl]
opaque FCtx.addr (G : FCtx) : USize

instance (priority := high) : Hashable FCtx :=
  ⟨fun G => hash G.addr⟩

inductive FCtx.Extends (G₀ : FCtx) : FCtx → Prop where
  | refl :
    FCtx.Extends G₀ G₀
  | push {G : FCtx} (t : FExpr) :
    FCtx.Extends G₀ G →
    FCtx.Extends G₀ (G.push t)

theorem FCtx.Extends.size_le {G₀ G : FCtx} :
    FCtx.Extends G₀ G →
    G₀.size ≤ G.size := by
  intro h
  induction h with
  | refl => rfl
  | push t _ ih => grind

structure FCtx.Ancestors (G : FCtx) where
  arr : Array FCtx
  size_le : arr.size ≤ G.size + 1
  spec : ∀ i (h : i < arr.size), i ≤ arr[i].size ∧ FCtx.Extends arr[i] G

def FCtx.Ancestors.root (G : FCtx) : FCtx.Ancestors G where
  arr := Array.replicate (G.size + 1) G
  size_le := by simp
  spec i h := by
    simp only [Array.size_replicate, Array.getElem_replicate] at h ⊢
    exact ⟨by omega, .refl⟩

def FCtx.Ancestors.push {G : FCtx} (a : FCtx.Ancestors G) (t : FExpr) (G' : FCtx)
    (hG : G' = G.push t) :
    FCtx.Ancestors G' where
  arr := a.arr.push G'
  size_le := by have := a.size_le; grind
  spec i h := by
    subst hG
    by_cases hi : i < a.arr.size
    · rw [Array.getElem_push_lt hi]
      exact ⟨(a.spec i hi).1, (a.spec i hi).2.push t⟩
    · obtain rfl : i = a.arr.size := by grind
      simp only [Array.getElem_push_eq, Array.size_push]
      have := a.size_le
      exact ⟨by omega, .refl⟩

judgement FCtx.Denotes {ℓ a : Nat} {ζ : Sigs} (E : Env ζ) :
    FCtx → {b : Nat} → Ctx ζ ℓ a b → Prop where

  ──────────────────── nil
  FCtx.Denotes E #[] .nil

  FCtx.Denotes E G Γ
  FExpr.Denotes E 0 ft t
  ──────────────────── snoc {G : FCtx} {b} {Γ : Ctx ζ ℓ a b} {ft t}
  FCtx.Denotes E (G.push ft) (Γ.snoc t)

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

namespace FCtx.Denotes

theorem map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : Env.Prefix E₁ E₂) {a b : Nat} {G : FCtx} {Γ : Ctx ζ₁ ℓ a b} :
    FCtx.Denotes E₁ G Γ →
    FCtx.Denotes E₂ G (Γ.map pre.sigs) := by
  intro h
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (ht.map pre)

theorem size {a b : Nat} {ts : Array FExpr} {Δ : Ctx ζ ℓ a b} :
    FCtx.Denotes E ts Δ →
    a + ts.size = b := by
  intro h
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp; omega

theorem entry {a b p : Nat} {ts : Array FExpr} {Δ : Ctx ζ ℓ a b} (hp : a ≤ p) (hp' : p < b) :
    (h : FCtx.Denotes E ts Δ) →
    FExpr.Denotes E 0 (ts[p - a]'(by have := h.size; omega)) (Δ.entry hp hp') := by
  intro h
  induction h with
  | nil => omega
  | @snoc ts b Δ ft t hΔ ht ih =>
    have hb := hΔ.size
    by_cases hpb : p = b
    · subst hpb
      simp
      grind
    · simp!
      grind

theorem proj {a k : Nat} {ts : Array FExpr} {Δ : Ctx ζ ℓ a (a + k)} (i : Fin k) :
    (h : FCtx.Denotes E ts Δ) →
    FExpr.Denotes E 0 (ts[i.val]'(by have := h.size; omega)) (Δ.proj i) := by
  intro h
  simpa [Ctx.proj_eq_entry] using h.entry (Nat.le_add_right a i.val) (Nat.add_lt_add_left i.isLt a)

theorem ofFn {a k k' : Nat} (hk : k' = k) (Δ : Ctx ζ ℓ a (a + k)) (f : Fin k' → FExpr) :
    (∀ i : Fin k',
      FExpr.Denotes E 0 (f i) (Δ.proj (i.cast hk))) →
    FCtx.Denotes E (Array.ofFn f) Δ := by
  intro hent
  subst hk
  induction Δ using Tele.addInduction with
  | nil =>
    simp only [Array.ofFn_zero, Nat.add_zero]
    exact .nil
  | snoc k Δ t ih =>
    rw [Array.ofFn_succ]
    refine .snoc (ih _ fun i => ?_) ?_
    · simpa using hent i.castSucc
    · simpa using! hent (Fin.last k)

theorem append {a b d : Nat} {ts ts' : Array FExpr} {Δ : Ctx ζ ℓ a b} {Δ' : Ctx ζ ℓ b d} :
    FCtx.Denotes E ts Δ →
    FCtx.Denotes E ts' Δ' →
    FCtx.Denotes E (ts ++ ts') (Δ ++ Δ') := by
  intro h h'
  induction h' with
  | nil => exact h
  | snoc _ ht ih =>
    rw [Array.append_push]
    exact .snoc ih ht

theorem piTele {a b : Nat} {ts : Array FExpr} {Δ : Ctx ζ ℓ a b} {fbody : FExpr}
    {body : Expr ζ ℓ b} :
    FCtx.Denotes E ts Δ →
    FExpr.Denotes E 0 fbody body →
    FExpr.Denotes E 0 (FExpr.piTele a ts fbody) (Ctx.pi body Δ) := by
  intro h hbody
  induction h generalizing fbody with
  | nil => exact hbody
  | @snoc ts b Δ ft t hΔ ht ih =>
    have hb := hΔ.size
    simp! only [FExpr.piTele, Array.size_push, FExpr.teleAux, Array.getElem_push_eq,
      Tele.foldr_snoc]
    rw [FExpr.teleAux_push _ a ts ft ts.size le_rfl]
    exact ih (.forallE ht hbody.abstractAt)

theorem lamTele {a b : Nat} {ts : Array FExpr} {Δ : Ctx ζ ℓ a b} {fbody : FExpr}
    {body : Expr ζ ℓ b} :
    FCtx.Denotes E ts Δ →
    FExpr.Denotes E 0 fbody body →
    FExpr.Denotes E 0 (FExpr.lamTele a ts fbody) (Δ.lam body) := by
  intro h hbody
  induction h generalizing fbody with
  | nil => exact hbody
  | @snoc ts b Δ ft t hΔ ht ih =>
    have hb := hΔ.size
    simp! only [FExpr.lamTele, Array.size_push, FExpr.teleAux, Array.getElem_push_eq,
      Tele.foldr_snoc]
    rw [FExpr.teleAux_push _ a ts ft ts.size le_rfl]
    exact ih (.lam ht hbody.abstractAt)

theorem ofTypes {n k k' : Nat} (hk : k' = k) {tys : Fin k' → FExpr}
    {types : Fin k → Expr ζ ℓ n} :
    (∀ i : Fin k', FExpr.Denotes E 0 (tys i) (types (i.cast hk))) →
    FCtx.Denotes E (Array.ofFn tys) (Ctx.ofTypes types) := by
  intro h
  subst hk
  exact FCtx.Denotes.ofFn rfl _ tys fun i => by simpa using (h i).wkN i.val

theorem instTele {a m n k : Nat} {ts : Array FExpr} {Δ : Ctx ζ a m (m + k)} {us : Array FLevel}
    {ls' : Fin a → RawLevel ℓ} (hus : us.size = a) {args : Array FExpr} {σ : Subst ζ ℓ m n} :
    FCtx.Denotes E ts Δ →
    (∀ i, FLevel.Denotes (us[i.val]'(hus.symm ▸ i.isLt)) (ls' i)) →
    ArgsDenote E args σ →
    FCtx.Denotes E (FCtx.instTele ts us args n)
      (Δ{fun i => (⟦ls' i⟧ : Level ℓ)}.substN σ k) := fun h hus' hargs =>
  have hk : ts.size = k := by have := h.size; omega
  FCtx.Denotes.ofFn hk _ _ fun i => by
    rw [Ctx.proj_substN, Ctx.proj_instL]
    exact ((h.proj (i.cast hk)).instL hus hus').instFVars (hargs.liftN i.val)

theorem get {n : Nat} {G : FCtx} {Γ : Ctx ζ ℓ 0 n} (i : Nat) (hi : i < n) :
    (h : FCtx.Denotes E G Γ) →
    FExpr.Denotes E 0 (G[i]'(by have := h.size; omega)) (Γ.get ⟨i, hi⟩) := by
  intro h
  induction h generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | @snoc ts b Δ ft t hΔ ht ih =>
    have hsize : ts.size = b := by have := hΔ.size; omega
    simp only [Array.getElem_push, Ctx.get]
    by_cases hib : i = b
    · simp only [hib, hsize, lt_self_iff_false, ↓reduceDIte]
      exact ht.wk
    · simp only [hsize, show i < b by omega, ↓reduceDIte, hib, Fin.castLT_mk]
      exact (ih i (by omega)).wk

theorem unique {a b : Nat} {G : FCtx} {Δ₁ Δ₂ : Ctx ζ ℓ a b} :
    FCtx.Denotes E G Δ₁ →
    FCtx.Denotes E G Δ₂ →
    Δ₁ = Δ₂ := by
  intro h₁ h₂
  obtain rfl := h₁.size
  exact Ctx.ext Δ₁ Δ₂ fun i => (h₁.proj i).unique (h₂.proj i)

@[elab_as_elim]
theorem push_elim {a : Nat} {G : FCtx} {ft : FExpr} {motive : {b : Nat} → Ctx ζ ℓ a b → Prop}
    {b : Nat} {Δ : Ctx ζ ℓ a b}
    (h : FCtx.Denotes E (G.push ft) Δ)
    (snoc : ∀ {b₀ : Nat} (Γ₀ : Ctx ζ ℓ a b₀) (t : Expr ζ ℓ b₀),
      FCtx.Denotes E G Γ₀ → FExpr.Denotes E 0 ft t → motive (Γ₀.snoc t)) :
    motive Δ := by
  generalize hG : G.push ft = G at h
  induction h with
  | nil => simp at hG
  | snoc hΓ ht =>
    obtain ⟨rfl, rfl⟩ := Array.push_eq_push.mp hG
    exact snoc _ _ hΓ ht

end FCtx.Denotes

end Metalean.Checker.UnsafeFast
