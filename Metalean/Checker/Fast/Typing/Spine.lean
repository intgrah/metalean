/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Spec
public import Metalean.Checker.Fast.Declaration.Environment

import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Typing.Inversion
import Metalean.Injectivity.Inversion
import Metalean.Typing.Structure
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Metalean

section

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem Defeq.appList_inv {f t : Expr ζ ℓ n} {xs : List (Expr ζ ℓ n)} :
    E[Γ] ⊢ f.appList xs : t →
    (∃ u, E[Γ] ⊢ f : u) ∧ ∀ x ∈ xs, ∃ v, E[Γ] ⊢ x : v := by
  intro h
  induction xs generalizing f with
  | nil => exact ⟨⟨_, h⟩, by simp⟩
  | cons x xs ih =>
    have ⟨⟨_, hf⟩, hx⟩ := ih (f := .app f x) h
    have ⟨_, _, hg, hy, _⟩ := hf.app_inv
    exact ⟨⟨_, hg⟩, List.forall_mem_cons.mpr ⟨⟨_, hy⟩, hx⟩⟩

end

section

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n m k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}

open Checker.Acceleration

theorem Ctx.lam_arity {Δ : Ctx ζ ℓ 0 m} {u : Expr ζ ℓ m} {xs : List (Expr ζ ℓ n)}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ht : ∀ v w, ¬ E[Γ] ⊢ t ≡ .forallE v w typ) :
    E[Γ] ⊢ (Δ.lam u).wkClosed.appList xs : t →
    m ≤ xs.length := by
  intro h
  induction Δ with
  | nil => exact Nat.zero_le _
  | @snoc l Δ v ih =>
    rw [Ctx.lam] at h
    have hl := ih (u := .lam v u) h
    by_cases he : l = xs.length
    · subst l
      have hb := Step.lam_apps hE Δ (.lam v u) xs.get
      rw [Expr.apps_eq_appList, List.ofFn_get, Expr.subst] at hb
      have ⟨_, _, _, hπ⟩ := (hb.eq hΓ h).right.lam_inv
      exact False.elim (ht _ _ hπ)
    omega

end

namespace Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat}
  {k : Nat} {i f : ExprId} {args : Array ExprId} {e : Expr ζ ℓ n}

theorem ExprId.Denotes.of_app (hd : Denotes a D ρ k i e) (hn : a.node? i = some (.app f args)) :
    ∃ g xs, Denotes a D ρ k f g ∧ List.Forall₂ (Denotes a D ρ k) args.toList xs ∧
      e = Expr.appList g xs := by
  obtain ⟨g, xs, rfl, hf, hx⟩ := hd.of_app_fin hn
  exact ⟨g, _, hf, Array.forall₂_ofFn.mpr ⟨rfl, hx⟩, Expr.apps_eq_appList _ xs⟩

theorem ExprId.Spine.denotes (hs : Spine a i f args) (hd : Denotes a D ρ k i e) :
    ∃ g xs, Denotes a D ρ k f g ∧ List.Forall₂ (Denotes a D ρ k) args.toList xs ∧
      e = Expr.appList g xs := by
  cases hs with
  | nil => exact ⟨_, [], hd, .nil, rfl⟩
  | app hn => exact hd.of_app hn

theorem ExprId.Spine.typed (hs : Spine a i f args) (hd : Denotes a D ρ 0 i e)
    (ht : ∃ t, E[Γ] ⊢ e : t) :
    ∃ g u, Denotes a D ρ 0 f g ∧ E[Γ] ⊢ g : u ∧
      ∃ xs t, Denotes a D ρ 0 i (Expr.appList g xs) ∧
        List.Forall₂ (Denotes a D ρ 0) args.toList xs ∧ E[Γ] ⊢ g.appList xs : t := by
  obtain ⟨_, _, hf, hx, rfl⟩ := hs.denotes hd
  have ⟨_, ht⟩ := ht
  have ⟨_, hg⟩ := ht.appList_inv.1
  exact ⟨_, _, hf, hg, _, _, hd, hx, ht⟩

variable {idx : Nat} {x : ExprId} {t : Expr ζ ℓ n}

theorem ExprId.Spine.typed_arg (hs : Spine a i f args) (hx : args[idx]? = some x)
    (hi : Denotes a D ρ 0 i e) (ht : E[Γ] ⊢ e : t) :
    ∃ d u, Denotes a D ρ 0 x d ∧ E[Γ] ⊢ d : u := by
  obtain ⟨_, ys, _, hy, rfl⟩ := hs.denotes hi
  have hs : List.Forall₂ (flip (Denotes a D ρ 0)) ys args.toList := .flip hy
  exact hs.forall_mem (Q := fun i => ∃ d u, Denotes a D ρ 0 i d ∧ E[Γ] ⊢ d : u)
    ht.appList_inv.2 (fun h ⟨_, ht⟩ => ⟨_, _, h, ht⟩) x
    (by simpa using Array.mem_of_getElem? hx)

theorem ExprId.Spine.arg (hs : Spine a i f args) (hx : args[idx]? = some x)
    (ht : Caches.Realized a D E i.Typable) :
    Caches.Realized a D E x.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, h⟩ := ht
  exact ⟨_, _, _, _, hρ, hΓ, hs.typed_arg hx hi h⟩

theorem ExprId.Spine.mono (h : Spine a i f args) (he : b.Extends a) : Spine b i f args := by
  cases h with
  | nil => exact .nil
  | app hn => exact .app (he.node hn)

variable {p ℓ' : Nat} {ls : Array LevelId}

theorem ExprId.Spine.const_denotes {u : Expr ζ ℓ' 0} (hs : Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hd : Denotes a D ρ k i e)
    (hcode : D.code p ℓ' = some u) (hl : ls.size = ℓ') :
    ∃ (σ : Param ℓ' → RawLevel ℓ) (xs : List (Expr ζ ℓ n)), LevelId.Arguments a ls σ ∧
      List.Forall₂ (Denotes a D ρ k) args.toList xs ∧
      e = u{fun j => (⟦σ j⟧ : Level ℓ)}.wkClosed.appList xs := by
  subst ℓ'
  obtain ⟨_, _, h, hx, rfl⟩ := hs.denotes hd
  obtain ⟨_, σ, hu, hl, rfl⟩ := h.of_const hf
  cases Option.some.inj (hu.symm.trans hcode)
  exact ⟨σ, _, .inst fun j => ⟨_, Array.getElem?_eq_getElem j.isLt, hl j⟩, hx, rfl⟩

theorem ExprId.Spine.levels_eq {F : FEnv} {c : FConst} (hs : Spine a i f args)
    (hf : a.node? f = some (.const p ls)) (hd : Denotes a D ρ k i e)
    (hD : D.WF F E) (hp : F.get? p = some c) : ls.size = c.nlevels := by
  have ⟨_, _, h, _⟩ := hs.denotes hd
  have ⟨_, _, hu, _⟩ := h.of_const hf
  exact (hD.supported.code_levels hp hu).symm

end Checker.Fast

end Metalean
