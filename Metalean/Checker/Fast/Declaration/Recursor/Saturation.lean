/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Spine

import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Typing.Inversion
import Metalean.Injectivity.Inversion
import Metalean.Typing.Structure
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Metalean.Checker.Fast

open Acceleration

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ ℓ' n m k : Nat}
  {a : LocalArena} {ρ : Nat → Option Nat} {p : Nat} {i f : ExprId}
  {ls : Array LevelId} {args : Array ExprId} {e : Expr ζ ℓ n}

theorem Interpretation.Declares.saturated {u : Expr ζ ℓ' m} (h : D.Declares p u)
    (hE : E ⊢ ok) (hs : ExprId.Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hd : ExprId.Denotes a D ρ k i e) (hl : ls.size = ℓ') (hlen : m ≤ args.size) :
    ∃ (σ : Param ℓ' → RawLevel ℓ) (τ : Metalean.Subst ζ ℓ m n) (ys : List (Expr ζ ℓ n)),
      LevelId.Arguments a ls σ ∧
      List.Forall₂ (ExprId.Denotes a D ρ k) args.toList (List.ofFn τ ++ ys) ∧
      Step E e ((u{fun j => (⟦σ j⟧ : Level ℓ)}.subst τ).appList ys) := by
  have ⟨_, hc⟩ := h
  obtain ⟨σ, xs, hv, hx, rfl⟩ := hs.const_denotes hf hd hc hl
  obtain ⟨τ, ys, rfl⟩ := List.exists_ofFn_append (show m ≤ xs.length by
    simpa [← hx.length_eq] using hlen)
  have ⟨_, hv', hstep⟩ := h.application hE (fun j => (⟦σ j⟧ : Level ℓ)) τ
  cases Option.some.inj (hv'.symm.trans hc)
  refine ⟨σ, τ, ys, hv, hx, ?_⟩
  rw [Expr.appList_append, ← Expr.apps_eq_appList]
  exact hstep.appList hE _

variable {ι : IndSig}

theorem FRecursor.term_subst (R : Eliminator ζ ℓ' m ι) (s : Fin ι.nsorts)
    (us : Param ℓ' → Level ℓ) (ys : Metalean.Subst ζ ℓ (m + ι.nindices s + 1) n) :
    (term R s){us}.subst ys =
      (R{us}.subst (fun i => ys (i.castAdd (ι.nindices s)).castSucc)).apply s
        (fun i => ys (i.natAdd m).castSucc) (ys (Fin.last _)) := by
  simp only [term, Eliminator.apply_instL, Eliminator.apply_subst, Eliminator.instL_subst,
    Eliminator.subst_subst]
  rfl

theorem FRecursor.term_major {Γ : Ctx ζ ℓ 0 n} {t x : Expr ζ ℓ n} {ys : List (Expr ζ ℓ n)}
    {R : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Metalean.Subst ζ ℓ (ι.nindices s) n} :
    E[Γ] ⊢ (R.apply s is x).appList ys : t →
    ∃ (a : IndArgs ζ ℓ n ι) (is' : Metalean.Subst ζ ℓ (ι.nindices s) n),
      E[Γ] ⊢ x : a.ind s is' := by
  intro h
  have ⟨_, h⟩ := h.appList_inv.1
  cases R with
  | mk a _ _ _ _ _ _ _ =>
    cases a
    have .recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx _ := h.generation
    exact ⟨_, _, hx.right⟩

theorem FRecursor.saturated {R : Eliminator ζ ℓ' m ι} {s : Fin ι.nsorts}
    (h : D.Declares p (term R s)) (hE : E ⊢ ok)
    (hs : ExprId.Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hd : ExprId.Denotes a D ρ k i e) (hl : ls.size = ℓ')
    (hlen : m + ι.nindices s < args.size) :
    ∃ (σ : Param ℓ' → RawLevel ℓ) (τ : Metalean.Subst ζ ℓ m n)
      (is : Metalean.Subst ζ ℓ (ι.nindices s) n) (x : Expr ζ ℓ n) (ys : List (Expr ζ ℓ n)),
      LevelId.Arguments a ls σ ∧
      List.Forall₂ (ExprId.Denotes a D ρ k) args.toList
        (List.ofFn τ ++ List.ofFn is ++ x :: ys) ∧
      Step E e (((R{fun j => (⟦σ j⟧ : Level ℓ)}.subst τ).apply s is x).appList ys) := by
  have ⟨σ, τ, ys, hv, hx, ht⟩ := h.saturated hE hs hf hd hl hlen
  rw [List.ofFn_succ_last, List.ofFn_add, List.append_assoc _ [_], List.cons_append] at hx
  rw [term_subst] at ht
  exact ⟨σ, _, _, _, ys, hv, hx, ht⟩

theorem ExprId.Denotes.major {x : ExprId} {vs ys : List (Expr ζ ℓ n)} {e : Expr ζ ℓ n}
    (h : List.Forall₂ (Denotes a D ρ 0) args.toList (vs ++ e :: ys))
    (hx : args[m]? = some x) (hlen : vs.length = m) :
    Denotes a D ρ 0 x e := by
  subst m
  have ⟨hn, hx⟩ := Array.getElem?_eq_some_iff.mp hx
  have hg := h.get (i := vs.length) (by simpa using hn) (by simp)
  simpa [hx, List.getElem_append_right le_rfl] using hg

theorem ExprId.Spine.recr_major {F : FEnv} {Γ : Ctx ζ ℓ 0 n}
    {x : ExprId} {c : FConst} {q : Nat} {r : FRecursor} {t : Expr ζ ℓ n}
    (hs : Spine a i f args) (hw : D.WF F E) (hr : F.Recursors D E)
    (hf : a.node? f = some (.const p ls)) (hc : F.get? p = some c)
    (hq : c.entry = .recr q) (hd : F.recursors[q]? = some r)
    (hx : args[r.common + r.numIndices]? = some x) (he : Denotes a D ρ 0 i e)
    (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ e : t) :
    ∃ (u : Expr ζ ℓ n) (ι : IndSig) (v : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
      (is : Metalean.Subst ζ ℓ (ι.nindices s) n),
      (r.k → ι.isK) ∧ Denotes a D ρ 0 x u ∧ E[Γ] ⊢ u : v.ind s is := by
  have ⟨ι, s, R, hj, hk, h, _⟩ := hr p c hc q hq r hd
  have ⟨_, hcode⟩ := h
  have hl := (hs.levels_eq hf he hw hc).trans (hw.supported.code_levels hc hcode)
  rw [hj] at hx
  have ⟨hn, _⟩ := Array.getElem?_eq_some_iff.mp hx
  have ⟨_, _, _, u, _, _, ha, heq⟩ := FRecursor.saturated h hw.env hs hf he hl hn
  have ⟨_, _, hu⟩ := FRecursor.term_major (heq.eq hΓ ht).right
  exact ⟨u, ι, _, _, _, hk, ExprId.Denotes.major ha hx (by simp), hu⟩

end Metalean.Checker.Fast
