/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Substitution.Correctness

import Metalean.Data.Array
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

variable {a : LocalArena} {ℓ₁ ℓ₂ : Nat}

variable {ζ : Sigs} {D : Interpretation ζ} {ρ : Nat → Option Nat}
  {ℓ n m : Nat} {i r : ExprId} {G : FCtx}
  {ls : Array LevelId} {σ : Param ℓ₁ → RawLevel ℓ₂} {τ : Metalean.Subst ζ ℓ₂ m n}

theorem Subst.Image.closed {e : Expr ζ ℓ n} (hd : ExprId.Denotes a D ρ 0 i e) (ha : a.WF) :
    Subst.Image a D ρ 0 (.inr i) e := by
  have ⟨u, hu⟩ := hd.info
  exact .expr hu (Nat.eq_zero_of_le_zero (hd.loose ha hu)) hd

private theorem Subst.Image.fvar {j k : Nat} {t : ExprId} (ha : a.WF) (x : Fin n)
    (hn : a.node? i = some (.fvar j t)) (hv : ρ i.idx = some x.val) (hk : x.val + k < n) :
    Subst.Image a D ρ k (.inr i) (.var x : Expr ζ ℓ n) := by
  have ⟨_, hi⟩ := LocalArena.info_of_node hn
  exact .expr hi (ha.fvarInfo hn hi).1 (.fvar x hn hv hk)

theorem Subst.Maps.inst_of_bound {u : Info} (ha : a.WF) (hl : LevelId.Arguments a ls σ)
    (hg : ∀ j, j < u.loose → InMask j u.looseMask → ∀ x : Fin m, x.val + j + 1 = m →
      ∃ y, G.bound j = some y ∧ ExprId.Denotes a D ρ 0 y (τ x)) :
    Subst.Maps a D ρ ρ σ (Fin.append Metalean.Subst.id τ) m 0 0 (.inst G ls) i u := by
  refine ⟨fun _ => hl, ?_, ?_⟩
  · intro j hj hm _ x hx
    cases x using Fin.addCases with
    | left x => simp at hx; omega
    | right x =>
      have ⟨y, hy, hd⟩ := hg j hj hm x (by simp at hx; omega)
      rw [Fin.append_right, Subst.bvar, ite_eq_right (by omega), Nat.sub_zero, hy]
      exact Image.closed hd ha
  intro y j t _ hn _ x hx hk
  cases x using Fin.addCases with
  | left x =>
    rw [Fin.append_left]
    exact .fvar ha x hn hx (by simp)
  | right x => simp at hk; omega

theorem Subst.Maps.inst {u : Info} (ha : a.WF)
    (hl : LevelId.Arguments a ls σ) (hg : FCtx.Denotes a D ρ G τ) :
    Subst.Maps a D ρ ρ σ (Fin.append Metalean.Subst.id τ) m 0 0 (.inst G ls) i u :=
  inst_of_bound ha hl fun _ _ _ x hx => hg.bound x hx

theorem Subst.Applies.inst {e : Expr ζ ℓ₁ (n + m)} (ha : a.WF)
    (hi : Subst.Applies a (.inst G ls) 0 i r)
    (hl : LevelId.Arguments a ls σ) (hg : FCtx.Denotes a D ρ G τ)
    (hd : ExprId.Denotes a D ρ m i e) :
    ExprId.Denotes a D ρ 0 r
      (e{fun p => (⟦σ p⟧ : Level ℓ₂)}.subst (Fin.append Metalean.Subst.id τ)) := by
  have ⟨_, hu⟩ := hd.info
  exact hi.denotes (.refl _) ha hu (.inst ha hl hg) hd

private theorem Subst.Applies.denotes_id {ρ₁ ρ₂ : Nat → Option Nat} {k₁ k₂ : Nat}
    {s : Subst} {u : Info} {e : Expr ζ ℓ n} (hi : Applies a s 0 i r) (ha : a.WF)
    (hu : a.info i = some u) (hd : ExprId.Denotes a D ρ₁ k₁ i e)
    (hm : Maps a D ρ₁ ρ₂ (RawLevel.param : Param ℓ → _)
      (Metalean.Subst.id : Metalean.Subst ζ ℓ n n) k₁ k₂ 0 s i u) :
    ExprId.Denotes a D ρ₂ k₂ r e := by
  have hr := hi.denotes (.refl _) ha hu hm hd
  change ExprId.Denotes _ _ _ _ _
    (e{(Level.param : Param ℓ → Level ℓ)}.subst Metalean.Subst.id) at hr
  simpa using hr

theorem Subst.Applies.bind {x t : ExprId} {j : Nat} {e : Expr ζ ℓ (n + 1)}
    (h : Applies a (.inst #[x] #[]) 0 i r) (ha : a.WF)
    (hx : a.node? x = some (.fvar j t)) (hρ : ρ x.idx = some n)
    (hd : ExprId.Denotes a D ρ 1 i e) :
    ExprId.Denotes a D ρ 0 r e := by
  have ⟨_, hu⟩ := hd.info
  refine h.denotes_id ha hu hd ⟨fun _ => .nil, ?_, ?_⟩
  · intro k _ _ hk y hy
    have : k = 0 := by omega
    subst k
    exact .fvar ha y hx (by rwa [show y.val = n by omega]) (by omega)
  intro y l u _ hn _ z hz _
  exact .fvar ha z hn hz (by omega)

@[spec] theorem instMany_spec (G : FCtx) (e : ExprId) (ls : Array LevelId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun t => t.ValidReplacements ∧ ∀ r t', Subst.Extends t' t →
      Subst.Applies t'.arena (.inst G ls) 0 e r → post r t' ⦄
    instMany G e ls
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [instMany]
  all_goals try assumption
  case vc1 t hv hp h =>
    obtain ⟨rfl, rfl⟩ : G = #[] ∧ ls = #[] := by simpa using h
    exact hp _ _ (.refl hv) .empty
  case vc2 => trivial
  case vc4 hp _ _ _ he hi =>
    exact hp _ _ he hi

variable {ρ₁ ρ₂ : Nat → Option Nat} {d : Nat}

theorem Subst.Maps.reopen {u : Info} (ha : a.WF)
    (hl : LevelId.Arguments a ls σ) (hg : FCtx.Denotes a D ρ₂ G τ) :
    Subst.Maps a D ρ₁ ρ₂ σ (τ.liftN d) (m + d) d d (.inst G ls) i u := by
  refine ⟨fun _ => hl, ?_, ?_⟩
  · intro j _ _ _ x hx
    cases x using Fin.addCases with
    | left x =>
      simp only [Fin.val_castAdd] at hx
      have ⟨y, hy, hd⟩ := hg.bound x (j := j - d) (by omega)
      have ⟨u, hu⟩ := hd.info
      rw [Metalean.Subst.liftN_castAdd, Subst.bvar, ite_eq_right (by omega), hy]
      exact .expr hu (Nat.eq_zero_of_le_zero (hd.loose ha hu)) (hd.wkN d)
    | right x =>
      simp only [Fin.val_natAdd] at hx
      rw [Metalean.Subst.liftN_var, Subst.bvar_lt _ (by omega)]
      exact .bvar _ (by simp; omega) (by omega)
  intro _ _ _ _ _ _ _ _ hk
  omega

theorem Subst.Applies.reopen {e : Expr ζ ℓ₁ (m + d)} (ha : a.WF)
    (hi : Subst.Applies a (.inst G ls) d i r)
    (hl : LevelId.Arguments a ls σ) (hg : FCtx.Denotes a D ρ₂ G τ)
    (hd : ExprId.Denotes a D ρ₁ (m + d) i e) :
    ExprId.Denotes a D ρ₂ d r
      (e{fun p => (⟦σ p⟧ : Level ℓ₂)}.subst (τ.liftN d)) := by
  have ⟨_, hu⟩ := hd.info
  exact hi.denotes (.refl _) ha hu (.reopen ha hl hg) hd

structure FCtx.Closes (xs : FCtx) (ρ₁ ρ₂ : Nat → Option Nat) (n : Nat) : Prop where
  bound : ∀ (y : ExprId) (j : Nat), xs[j]? = some y → ρ₁ y.idx = some (n + j)
  free : ∀ (y : ExprId) (x : Fin (n + xs.size)), y ∉ xs →
    ρ₁ y.idx = some x.val → ρ₂ y.idx = some x.val ∧ x.val < n

theorem Subst.Maps.close {xs : FCtx} {u : Info} (ha : a.WF)
    (hx : FCtx.Closes xs ρ₁ ρ₂ n) :
    Subst.Maps a D ρ₁ ρ₂ (RawLevel.param : Param ℓ → _)
      (Metalean.Subst.id : Metalean.Subst ζ ℓ (n + xs.size) (n + xs.size)) 0 xs.size 0
      (.close xs m) i u := by
  refine ⟨fun _ => .nil, ?_, ?_⟩
  · intro _ _ _ hj
    omega
  intro y j t _ hn _ x hv _
  rw [Subst.fvar]
  cases he : xs.findIdx? (· == y) with
  | some k =>
    have ⟨hk, hy, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp he
    have hy : xs[k]? = some y := by simp [hk, eq_of_beq hy]
    have hx := hx.bound y k hy
    have := Option.some.inj (hv.symm.trans hx)
    exact .bvar x (by omega) (by omega)
  | none =>
    have hh : y ∉ xs := fun h => by
      have := Array.findIdx?_eq_none_iff.mp he y h
      simp at this
    have ⟨hv, hk⟩ := hx.free y x hh hv
    exact .fvar ha x hn hv (by omega)

theorem Subst.Applies.close {xs : FCtx} {e : Expr ζ ℓ (n + xs.size)} (ha : a.WF)
    (hi : Subst.Applies a (.close xs m) 0 i r)
    (hx : FCtx.Closes xs ρ₁ ρ₂ n) (hd : ExprId.Denotes a D ρ₁ 0 i e) :
    ExprId.Denotes a D ρ₂ xs.size r e := by
  have ⟨_, hu⟩ := hd.info
  exact hi.denotes_id ha hu hd (.close ha hx)

@[spec] theorem closeFVars_spec (xs : Array ExprId) (e : ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun t => t.ValidReplacements ∧ ∀ r t', Subst.Extends t' t →
      ∀ m, Subst.Applies t'.arena (.close xs m) 0 e r → post r t' ⦄
    closeFVars xs e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [closeFVars] invariants
  | inv1 => fun pref _ i t => (∀ x ∈ pref, i ≤ x.idx) ∧ t.ValidReplacements ∧
      ∀ r t', Subst.Extends t' t →
        ∀ m, Subst.Applies t'.arena (.close xs m) 0 e r → post r t'
  all_goals try assumption
  case vc1 => contradiction
  case vc3 hp _ _ _ _ he m ha =>
    exact hp _ _ he m ha
  case vc4 hm _ _ =>
    simpa [Subst.Valid] using hm
  case vc6 hp _ _ he ha =>
    exact hp _ _ he i ha
  case vc7 hm _ _ _ _ _ _ _ x hx =>
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact le_trans (min_le_left _ _) (hm x hx)
    exact min_le_right _ _
  case vc9 hp _ _ _ _ _ _ _ he m ha =>
    exact hp _ _ he m ha
  case vc10 t hv hp _ hn hx =>
    have hs : xs.size = 0 := by
      by_contra! h
      exact hn xs[0] (hx.symm.trans (Array.getElem?_eq_getElem (by omega)))
    apply hp _ _ (.refl hv) (e.idx + 1)
    apply Subst.Applies.of_skip
    · simp [Subst.Valid, Array.eq_empty_of_size_eq_zero hs]
    intro b u _ _
    simp [Subst.skip]

theorem ExprId.Denotes.rebind {k : Nat} {e : Expr ζ ℓ n} {u : Info}
    (h : Denotes a D ρ₁ k i e) (ha : a.WF) (hu : a.info i = some u)
    (hρ : ∀ (y : ExprId) j t, y.idx ≤ i.idx → a.node? y = some (.fvar j t) →
      u.localMask.toNat.testBit (min j 63) → ρ₁ y.idx = ρ₂ y.idx) :
    Denotes a D ρ₂ k i e := by
  refine Subst.Applies.denotes_id .empty ha hu h ⟨fun _ => .nil, ?_, ?_⟩
  · intro j _ _ hj x hx
    rw [Subst.bvar_empty]
    exact .bvar x hx hj
  intro y j t hy hn hb x hx hk
  exact .fvar ha x hn ((hρ y j t hy hn hb).symm.trans hx) hk

theorem ExprId.Denotes.update {k j : Nat} {e : Expr ζ ℓ n} {x t : ExprId}
    (h : Denotes a D ρ k i e) (ha : a.WF) (hx : a.node? x = some (.fvar j t))
    (hf : x.FreshFor a j i) (p : Nat) :
    Denotes a D (Function.update ρ x.idx (some p)) k i e := by
  have ⟨u, hu⟩ := h.info
  apply h.rebind ha hu
  intro y l v hy hn hb
  symm
  apply Function.update_of_ne
  intro he
  have : y = x := congrArg ExprId.mk he
  subst y
  cases Option.some.inj (hn.symm.trans hx)
  exact Bool.false_ne_true ((hf u hu).resolve_left (Nat.not_lt.mpr hy) |>.symm.trans hb)

theorem FCtx.Denotes.bind {τ : Metalean.Subst ζ ℓ m n} {x t : ExprId} {j : Nat}
    (h : Denotes a D ρ G τ) (ha : a.WF) (hx : a.node? x = some (.fvar j t))
    (hf : ∀ y ∈ G, x.FreshFor a j y) :
    Denotes a D (Function.update ρ x.idx (some n)) (G.push x) τ.lift := by
  rw [← Metalean.Subst.extend_comp_wk]
  refine .push ?_ (.fvar (Fin.last n) hx (by simp) (by simp))
  induction h with
  | nil =>
    generalize Metalean.Subst.comp _ _ = τ
    rw [show τ = nofun from Subsingleton.elim _ _]
    exact .nil
  | @push m G σ y e hg hy ih =>
    change Denotes _ _ _ _ ((σ.extend e).comp Metalean.Subst.wk)
    rw [Metalean.Subst.extend_comp, Expr.subst_wk]
    exact .push (ih (fun z hz => hf z (by simp [hz])))
      (hy.update ha hx (hf y (by simp)) n).wk

theorem FCtx.Closes.singleton (x : ExprId) (hρ : ∀ i j, ρ i = some j → j < n) :
    Closes #[x] (Function.update ρ x.idx (some n)) ρ n := by
  constructor
  · intro y j hy
    have hj := (Array.getElem?_eq_some_iff.mp hy).1
    simp at hj
    subst j
    cases hy
    simp
  intro y v hy hv
  have h : y.idx ≠ x.idx := by
    intro he
    have : y = x := congrArg ExprId.mk he
    simp [this] at hy
  rw [Function.update_of_ne h] at hv
  exact ⟨hv, hρ _ _ hv⟩

theorem ExprId.FreshFor.of_mask {x y : ExprId} {l : Nat} {u v : Info} (h : x.FreshFor a l i)
    (hu : a.info i = some u) (hv : a.info y = some v) (hy : y.idx < i.idx)
    (hm : ∀ j, v.localMask.toNat.testBit j → u.localMask.toNat.testBit j) :
    x.FreshFor a l y := by
  intro w hw
  cases Option.some.inj (hv.symm.trans hw)
  rcases h _ hu with h | h
  · exact .inl (hy.trans h)
  exact .inr (Bool.eq_false_iff.mpr fun he => Bool.false_ne_true (h.symm.trans (hm _ he)))

theorem ExprId.FreshFor.fvar {x y t : ExprId} {j k : Nat}
    (h : x.FreshFor a j y) (ha : a.WF) (hy : a.node? y = some (.fvar k t)) :
    x.FreshFor a j t := by
  have ⟨_, hd⟩ := LocalArena.info_of_node hy
  obtain ⟨_, ht, rfl⟩ := ha.fvarTypeInfo hy hd
  apply h.of_mask hd ht (ha.nodeBelow hy)
  intro i hi
  simp [UInt64.toNat_or, Nat.testBit_or, hi]

end Metalean.Checker.Fast
