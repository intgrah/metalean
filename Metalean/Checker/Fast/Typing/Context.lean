/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Substitution.Instantiate

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {D : Interpretation ζ} {a : LocalArena} {ℓ n : Nat} {ρ : Nat → Option Nat}
  {G : FCtx}

def Locals.Separated (ρ : Nat → Option Nat) : Prop :=
  ∀ ⦃i j v⦄, ρ i = some v → ρ j = some v → i = j

structure Locals (a : LocalArena) (D : Interpretation ζ) (Γ : Ctx ζ ℓ 0 n)
    (ρ : Nat → Option Nat) : Prop where
  lookup : ∀ i v, ρ i = some v → ∃ (z : Fin n) (j : Nat) (t : ExprId),
    z.val = v ∧ a.node? ⟨i⟩ = some (.fvar j t) ∧ ExprId.Denotes a D ρ 0 t (Γ.get z)
  separated : Locals.Separated ρ

namespace Locals

variable {Γ : Ctx ζ ℓ 0 n}

theorem nil : Locals a D (.nil : Ctx ζ ℓ 0 0) (fun _ => none) :=
  ⟨by simp, by simp [Separated]⟩

theorem mono {b : LocalArena} (h : Locals a D Γ ρ) (he : b.Extends a) :
    Locals b D Γ ρ := by
  refine ⟨?_, h.separated⟩
  intro i v hv
  have ⟨z, j, t, hz, hn, ht⟩ := h.lookup _ _ hv
  exact ⟨z, j, t, hz, he.node hn, ht.mono he⟩

theorem separated_snoc (h : Locals a D Γ ρ) (i : Nat) :
    Separated (Function.update ρ i (some n)) := by
  intro j k v hj hk
  have fresh (y : Nat) (hy : ρ y = some n) : False := by
    have ⟨x, _, _, hx, _⟩ := h.lookup _ _ hy
    exact x.isLt.ne hx
  have hs : ρ j = some v → ρ k = some v → j = k := fun h₁ h₂ => h.separated h₁ h₂
  grind [Function.update_apply]

theorem snoc {x t : ExprId} {j : Nat} {u : Expr ζ ℓ n} (h : Locals a D Γ ρ)
    (ha : a.WF) (hx : a.node? x = some (.fvar j t)) (ht : ExprId.Denotes a D ρ 0 t u)
    (hf : ∀ i v, ρ i = some v → x.FreshFor a j ⟨i⟩) :
    Locals a D (Γ.snoc u) (Function.update ρ x.idx (some n)) := by
  refine ⟨?_, h.separated_snoc x.idx⟩
  intro i v hv
  by_cases hi : i = x.idx
  · subst i
    rw [Function.update_self, Option.some.injEq] at hv
    refine ⟨Fin.last n, j, t, hv, hx, ?_⟩
    rw [Ctx.get_last]
    exact (ht.update ha hx (fun _ _ => .inl (ha.nodeBelow hx)) n).wk
  rw [Function.update_of_ne hi] at hv
  have ⟨z, k, y, hz, hn, hy⟩ := h.lookup _ _ hv
  refine ⟨z.castSucc, k, y, hz, hn, ?_⟩
  rw [Ctx.get_castSucc]
  exact (hy.update ha hx ((hf i v hv).fvar ha hn) n).wk

theorem fresh {b : LocalArena} {x t : ExprId} {j : Nat} {u : Expr ζ ℓ n}
    (h : Locals a D Γ ρ) (he : b.Extends a) (hb : b.WF)
    (ht : ExprId.Denotes a D ρ 0 t u) (hx : b.node? x = some (.fvar j t))
    (hi : a.nodes.size ≤ x.idx) :
    Locals b D (Γ.snoc u) (Function.update ρ x.idx (some n)) := by
  apply (h.mono he).snoc hb hx (ht.mono he)
  intro i v hv _ _
  have ⟨_, _, _, _, hn, _⟩ := h.lookup _ _ hv
  have ⟨_, hu⟩ := LocalArena.info_of_node hn
  exact .inl (Nat.lt_of_lt_of_le (LocalArena.lt_of_info hu) hi)

end Locals

structure FCtx.Binders (a : LocalArena) (D : Interpretation ζ) (Γ : Ctx ζ ℓ 0 n)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) : Prop where
  denotes : FCtx.Denotes a D ρ G (Metalean.Subst.id : Metalean.Subst ζ ℓ n n)
  locals : Locals a D Γ ρ
  live : ∀ i v, ρ i = some v → ExprId.mk i ∈ G
  mask : ∀ y ∈ G, ∃ u, a.info y = some u ∧
    ∀ k, u.localMask.toNat.testBit k → used.toNat.testBit k

namespace FCtx.Binders

variable {Γ : Ctx ζ ℓ 0 n} {used : UInt64}

theorem nil : Binders a D (.nil : Ctx ζ ℓ 0 0) (fun _ => none) #[] 0 :=
  ⟨.id, .nil, by simp, by simp⟩

theorem mono {b : LocalArena} (h : Binders a D Γ ρ G used) (he : b.Extends a) :
    Binders b D Γ ρ G used := by
  refine ⟨h.denotes.mono he, h.locals.mono he, h.live, ?_⟩
  intro y hy
  have ⟨u, hu, hm⟩ := h.mask y hy
  exact ⟨u, he.info hu, hm⟩

theorem push {b : LocalArena} {x t : ExprId} {j : Nat} {u : Expr ζ ℓ n} {d w : Info}
    (h : Binders a D Γ ρ G used) (ha : b.Extends a) (hb : b.WF)
    (ht : ExprId.Denotes a D ρ 0 t u) (hx : b.node? x = some (.fvar j t))
    (hf : a.nodes.size ≤ x.idx ∨ (used ||| w.localMask).toNat.testBit (min j 63) = false)
    (hd : b.info x = some d) :
    Binders b D (Γ.snoc u) (Function.update ρ x.idx (some n)) (G.push x)
      (used ||| d.localMask) := by
  have fresh (y) (hy : y ∈ G) : x.FreshFor b j y := by
    intro v hv
    have ⟨u, hu, hm⟩ := h.mask _ hy
    rcases hf with hi | hj
    · exact .inl (Nat.lt_of_lt_of_le (LocalArena.lt_of_info hu) hi)
    cases Option.some.inj ((ha.info hu).symm.trans hv)
    right
    rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_false_iff] at hj
    exact Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true (hj.1.symm.trans (hm _ h)))
  arena_mono b at h ht
  refine ⟨?_, h.locals.snoc hb hx ht (fun i v hv => fresh _ (h.live i v hv)), ?_, ?_⟩
  · simpa using h.denotes.bind hb hx fresh
  · intro i v hv
    by_cases hi : i = x.idx
    · simp [hi]
    rw [Function.update_of_ne hi] at hv
    exact Array.mem_push.mpr (.inl (h.live i v hv))
  intro y hy
  rcases Array.mem_push.mp hy with hy | rfl
  · have ⟨u, hu, hm⟩ := h.mask y hy
    exact ⟨u, hu, fun k hk => by simp [hm k hk]⟩
  exact ⟨_, hd, fun k hk => by simp [hk]⟩

end FCtx.Binders

end Metalean.Checker.Fast
