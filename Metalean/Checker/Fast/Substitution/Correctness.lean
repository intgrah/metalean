/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Substitution.Operations
public import Metalean.Checker.Fast.Arena.Denotation
public import Metalean.Syntax.Structure.Projection

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.Array
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {ℓ : Nat}

structure Ren.Shifts {m n : Nat} (k : Nat) (ρ : Ren m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → (ρ v).val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → (ρ v).val + m = v.val + n

structure Subst.Shifts {ζ : Sigs} {m n : Nat} (k d : Nat) (σ : Metalean.Subst ζ ℓ m n) : Prop where
  free : ∀ v : Var m, v.val + k < m → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  bound : ∀ v : Var m, m ≤ v.val + k → m ≤ v.val + d →
    ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Shifts.lift {ζ : Sigs} {m n k d : Nat} {σ : Metalean.Subst ζ ℓ m n}
    (h : Subst.Shifts k d σ) :
    Subst.Shifts (k + 1) (d + 1) σ.lift where
  free v hv := by
    cases v using Fin.lastCases with
    | last => simp at hv
    | cast v =>
      have ⟨w, hw, hwv⟩ := h.free v (Nat.lt_of_succ_lt_succ hv)
      exact ⟨w.castSucc, by simp [hw], hwv⟩
  bound v hk hd := by
    cases v using Fin.lastCases with
    | last => exact ⟨Fin.last n, by simp, congrArg Nat.succ (Nat.add_comm n m)⟩
    | cast v =>
      have ⟨w, hw, hwv⟩ := h.bound v (Nat.le_of_succ_le_succ hk) (Nat.le_of_succ_le_succ hd)
      exact ⟨w.castSucc, by simp [hw], congrArg Nat.succ hwv⟩

theorem Subst.Shifts.liftN {m n k d : Nat} {σ : Metalean.Subst ζ ℓ m n} (r : Nat)
    (h : Subst.Shifts k d σ) :
    Subst.Shifts (k + r) (d + r) (σ.liftN r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.lift

structure Subst.Instantiates {m n q : Nat} (p d : Nat) (a' : Expr ζ ℓ q)
    (σ : Metalean.Subst ζ ℓ m n) :
    Prop where
  size : p + d + 1 = m
  le : q + d ≤ n
  scope : m ≤ n + 1
  free : ∀ v : Var m, v.val < p → ∃ w : Var n, σ v = .var w ∧ w.val = v.val
  here : ∀ v : Var m, v.val = p → σ v = a'.rename (Fin.castLE (Nat.le_of_add_right_le le))
  bound : ∀ v : Var m, p < v.val → ∃ w : Var n, σ v = .var w ∧ w.val + m = v.val + n

theorem Subst.Instantiates.shifts {m n q p d : Nat} {a : Expr ζ ℓ q}
    {σ : Metalean.Subst ζ ℓ m n}
    (h : Subst.Instantiates p d a σ) :
    Subst.Shifts (d + 1) d σ := by
  have := h.size
  exact ⟨fun v hv => h.free v (by omega), fun v _ hv => h.bound v (by omega)⟩

end

variable {a : LocalArena} {ℓ₁ ℓ₂ : Nat}

theorem LevelId.Arguments.empty {σ : Param ℓ₁ → RawLevel ℓ₂} {i : LevelId} {l : RawLevel ℓ₁}
    (h : Arguments a #[] σ) (hl : Denotes a.level? i l) : Denotes a.level? i l{σ} := by
  cases h with
  | nil => simpa using hl
  | inst hs =>
    induction hl with
    | zero hi hn => exact .zero hi hn
    | param p =>
      have ⟨_, he, _⟩ := hs p
      simp at he
    | succ hi hn _ ih => exact .succ hi hn ih
    | max hi hn _ _ ih₁ ih₂ => exact .max hi hn ih₁ ih₂
    | imax hi hn _ _ ih₁ ih₂ => exact .imax hi hn ih₁ ih₂

namespace Subst

variable {ζ : Sigs} {a a₁ a₂ : LocalArena} {D : Interpretation ζ} {ρ ρ₁ ρ₂ : Nat → Option Nat}
  {ℓ ℓ₁ ℓ₂ n n₁ n₂ k k₁ k₂ d : Nat} {i : ExprId} {s s₁ s₂ : Subst} {u v : Info}

judgement Image (a : LocalArena) (D : Interpretation ζ) (ρ : Nat → Option Nat) (k : Nat) :
    Nat ⊕ ExprId → Expr ζ ℓ n → Prop where

  j < k
  ──────────────────── bvar {j} (x : Fin n) (h : x.val + j + 1 = n)
  Image a D ρ k (.inl j) (.var x)

  a.info i = some u
  u.loose = 0
  ExprId.Denotes a D ρ k i e
  ──────────────────── expr {i u e}
  Image a D ρ k (.inr i) e

theorem Image.mono {x : Nat ⊕ ExprId} {e : Expr ζ ℓ n}
    (h : Image a₁ D ρ k x e) (ha : a₂.Extends a₁) : Image a₂ D ρ k x e := by
  cases h with
  | bvar v he hk => exact .bvar v he hk
  | expr hi hl hd => exact .expr (ha.info hi) hl (hd.mono ha)

theorem Image.wk {x : Nat ⊕ ExprId} {e : Expr ζ ℓ n} (h : Image a D ρ k x e) (ha : a.WF) :
    Image a D ρ (k + 1) (Sum.map Nat.succ id x) e.wk := by
  cases h with
  | bvar v he hk =>
    rw [Expr.wk, Expr.wkFrom_var, ite_eq_left v.isLt]
    exact .bvar _ (by simp; omega) (Nat.succ_lt_succ hk)
  | expr hi hl hd => exact .expr hi hl (hd.wkFrom_of_loose ha hi (by omega) (by omega))

structure Maps (a : LocalArena) (D : Interpretation ζ) (ρ₁ ρ₂ : Nat → Option Nat)
    (σ : Param ℓ₁ → RawLevel ℓ₂) (τ : Metalean.Subst ζ ℓ₂ n₁ n₂) (k₁ k₂ d : Nat)
    (s : Subst) (i : ExprId) (u : Info) : Prop where
  levels : u.param → LevelId.Arguments a s.levels σ
  bvar : ∀ j, j < u.loose → InMask j u.looseMask → j < k₁ →
    ∀ x : Fin n₁, x.val + j + 1 = n₁ → Image a D ρ₂ k₂ (s.bvar d j) (τ x)
  fvar : ∀ (y : ExprId) j t, y.idx ≤ i.idx → a.node? y = some (.fvar j t) →
    u.localMask.toNat.testBit (min j 63) →
    ∀ x : Fin n₁, ρ₁ y.idx = some x.val → x.val + k₁ < n₁ →
      Image a D ρ₂ k₂ (s.fvar d y) (τ x)

variable {σ : Param ℓ₁ → RawLevel ℓ₂} {τ : Metalean.Subst ζ ℓ₂ n₁ n₂}

theorem Maps.subset {y : ExprId} (h : Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s i u)
    (hi : y.idx ≤ i.idx) (hv : v.Subset u) :
    Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s y v where
  levels hp := h.levels (hv.param hp)
  bvar j hl hj := h.bvar j (Nat.lt_of_lt_of_le hl hv.loose) (hv.looseMask _ hj)
  fvar z j t hz hn hb := h.fvar z j t (Nat.le_trans hz hi) hn (hv.localMask _ hb)

theorem Maps.under {y : ExprId} (h : Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s i u)
    (ha : a.WF) (hi : y.idx ≤ i.idx) (hv : v.under.Subset u) :
    Maps a D ρ₁ ρ₂ σ τ.lift (k₁ + 1) (k₂ + 1) (d + 1) s y v := by
  have h' := h.subset hi hv
  refine ⟨h'.levels, ?_, ?_⟩
  · intro j hl hj hk x he
    cases x using Fin.lastCases with
    | last =>
      have : j = 0 := by
        change n₁ + j + 1 = n₁ + 1 at he
        omega
      subst j
      rw [bvar_lt _ (by omega), Metalean.Subst.lift_last]
      exact .bvar _ (by simp) (by omega)
    | cast x =>
      cases j with
      | zero => simp at he; omega
      | succ j =>
        rw [bvar_succ, Metalean.Subst.lift_castSucc]
        exact (h'.bvar j (by simp [Info.under]; omega) hj.under (by omega) x
          (by simp at he; omega)).wk ha
  intro z j t hz hn hb x hx hk
  cases x using Fin.lastCases with
  | last => simp at hk
  | cast x =>
    rw [fvar_succ, Metalean.Subst.lift_castSucc]
    exact (h'.fvar z j t hz hn hb x hx (by simp at hk; omega)).wk ha

private theorem Maps.binder {t b : ExprId} (h : Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s i u)
    (ha : a.WF) (hu : a.info i = some u)
    (hn : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b)) :
    ∃ v w, a.info t = some v ∧ a.info b = some w ∧
      Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s t v ∧
      Maps a D ρ₁ ρ₂ σ τ.lift (k₁ + 1) (k₂ + 1) (d + 1) s b w := by
  obtain ⟨_, _, ht, hb, rfl⟩ := ha.binderInfo hn hu
  have ⟨hbt, hbb⟩ : t.idx < i.idx ∧ b.idx < i.idx := by
    rcases hn with hn | hn <;> exact ha.nodeBelow hn
  exact ⟨_, _, ht, hb, h.subset hbt.le (.left _ _), h.under ha hbb.le (.right _ _)⟩

theorem Maps.of_inputs (h : Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s₂ i u)
    (hs : matchesInputs d u s₁ s₂) :
    Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s₁ i u := by
  refine ⟨fun hp => (levels_eq_of_inputs hs hp).symm ▸ h.levels hp, ?_, ?_⟩
  · intro j hj hm hk x hx
    rw [bvar_eq_of_inputs hs hj hm]
    exact h.bvar j hj hm hk x hx
  intro y j t hy hn hm x hv hk
  rw [fvar_eq_of_inputs hs]
  exact h.fvar y j t hy hn hm x hv hk

theorem Maps.mono (h : Maps a₁ D ρ₁ ρ₂ σ τ k₁ k₂ d s i u)
    (he : a₂.Extends a₁) (hu : a₁.info i = some u) :
    Maps a₂ D ρ₁ ρ₂ σ τ k₁ k₂ d s i u := by
  refine ⟨fun hp => (h.levels hp).mono he, ?_, ?_⟩
  · intro j hj hm hk x hx
    exact (h.bvar j hj hm hk x hx).mono he
  intro y j t hy hn hm x hv hk
  have hi := Nat.lt_of_le_of_lt hy (LocalArena.lt_of_info hu)
  have hc : a₁.get? y = some a₁.nodes[y.idx] := Array.getElem?_eq_getElem hi
  have hn' : a₁.node? y = some (.fvar j t) := by
    rw [LocalArena.node?, he.nodes _ _ hc] at hn
    rwa [LocalArena.node?, hc]
  exact (h.fvar y j t hy hn' hm x hv hk).mono he

def Valid : Subst → Prop
  | .inst .. => True
  | .close xs m => ∀ x ∈ xs, m ≤ x.idx

@[simp] theorem bvar_empty (d j : Nat) : bvar d j (.inst #[] #[]) = .inl j := by
  simp [bvar, FCtx.bound]

theorem Maps.skip (h : Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d s i u)
    (hv : s.Valid) (hs : s.skip i d u) :
    Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d (.inst #[] #[]) i u := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have hl : s.levels = #[] := by
      cases s with
      | close => rfl
      | inst => simpa [Subst.levels, hp] using ((Bool.and_eq_true _ _).mp hs).2
    exact hl ▸ h.levels hp
  · intro j hj hm hk x hx
    have ht := h.bvar j hj hm hk x hx
    rw [bvar_empty]
    cases s with
    | close => exact ht
    | inst G ls =>
      simp only [Subst.skip, Bool.and_eq_true, Bool.or_eq_true, Array.isEmpty_iff,
        decide_eq_true_eq] at hs
      rcases hs.1 with rfl | hl
      · simpa [Subst.bvar, FCtx.bound] using ht
      rw [bvar_lt _ (by omega)] at ht
      exact ht
  intro y j t hy hn hm x hx hk
  have ht := h.fvar y j t hy hn hm x hx hk
  cases s with
  | inst => exact ht
  | close xs m =>
    have hn : xs.findIdx? (· == y) = none := by
      apply Array.findIdx?_eq_none_iff.mpr
      intro z hz
      have : m ≤ z.idx := hv z hz
      simp only [Subst.skip, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      rcases hs with h | h
      · exact beq_eq_false_iff_ne.mpr (fun he => by subst z; omega)
      simp [h] at hm
    rw [Subst.fvar, hn] at ht
    exact ht

theorem Image.denotes {x : Nat ⊕ ExprId} {e : Expr ζ ℓ n} {r : ExprId}
    (h : Image a₂ D ρ k x e) (he : a₂.Extends a₁)
    (hr : Sum.elim (fun j => a₁.node? r = some (.bvar j)) (r = ·) x) :
    ExprId.Denotes a₂ D ρ k r e := by
  cases h with
  | bvar v hv hk => exact .bvar v hv (he.node hr) hk
  | expr _ _ hd =>
    change r = _ at hr
    rwa [hr]

theorem Maps.unchanged {e : Expr ζ ℓ₁ n₁}
    (h : Maps a D ρ₁ ρ₂ σ τ k₁ k₂ d (.inst #[] #[]) i u)
    (ha : a.WF) (hu : a.info i = some u) (he : ExprId.Denotes a D ρ₁ k₁ i e) :
    ExprId.Denotes a D ρ₂ k₂ i (e{fun p => (⟦σ p⟧ : Level ℓ₂)}.subst τ) := by
  induction he generalizing n₂ k₂ d u with
  | bvar x hx hn hk =>
    have ⟨hl, hm⟩ := ha.bvarInfo hn hu
    have hv := h.bvar _ (by omega) hm hk x hx
    rw [bvar_empty] at hv
    exact hv.denotes (.refl _) hn
  | fvar x hn hv hk =>
    have ht := h.fvar _ _ _ le_rfl hn (ha.fvarInfo hn hu).2 x hv hk
    exact ht.denotes (.refl _) rfl
  | @sort n k i j l hn hl =>
    change ExprId.Denotes _ _ _ _ _ (.sort (⟦l⟧ : Level ℓ₁){fun p => (⟦σ p⟧ : Level ℓ₂)})
    rw [← Level.mk_inst]
    apply ExprId.Denotes.sort hn
    cases hp : u.param with
    | true => exact (h.levels hp).empty hl
    | false =>
      have ⟨c, hc, he⟩ := ha.sortInfo hn hu
      exact hl.instClosed ha hc (he.trans hp) _
  | @const n k i p ls t us hn hc hl =>
    simp only [Expr.instL_wkClosed, Expr.wkClosed_subst, Expr.instL_instL,
      InstLevel.inst_tuple, ← Level.mk_inst]
    apply ExprId.Denotes.const hn hc
    intro j
    cases hp : u.param with
    | true => exact (h.levels hp).empty (hl j)
    | false =>
      have ⟨c, hc, he⟩ := ha.constInfo hn hu hp j
      exact (hl j).instClosed ha hc he _
  | app hn _ _ ih ihs =>
    have ⟨⟨_, hf, hs⟩, hx⟩ := ha.appInfo hn hu
    have ⟨hbf, hbx⟩ := ha.nodeBelow hn
    rw [Expr.instL_apps, Expr.subst_apps]
    apply ExprId.Denotes.app hn
    · exact ih (h.subset hbf.le hs) hf
    intro j
    have ⟨_, hv, hs⟩ := hx j
    exact ihs j (h.subset (hbx _ (Array.getElem_mem _)).le hs) hv
  | lam hn _ _ ih₁ ih₂ =>
    have ⟨_, _, ht, hb, hmt, hmb⟩ := h.binder ha hu (.inl hn)
    exact .lam hn (ih₁ hmt ht) (ih₂ hmb hb)
  | forallE hn _ _ ih₁ ih₂ =>
    have ⟨_, _, ht, hb, hmt, hmb⟩ := h.binder ha hu (.inr hn)
    exact .forallE hn (ih₁ hmt ht) (ih₂ hmb hb)
  | letE hn _ _ _ ih₁ ih₂ ih₃ =>
    have ⟨_, _, _, ht, hv, hb, he⟩ := ha.letInfo hn hu
    have ⟨hbt, hbv, hbb⟩ := ha.nodeBelow hn
    subst u
    exact .letE hn (ih₁ (h.subset hbt.le ((Info.Subset.left _ _).trans (.left _ _))) ht)
      (ih₂ (h.subset hbv.le ((Info.Subset.right _ _).trans (.left _ _))) hv)
      (ih₃ (h.under ha hbb.le (.right _ _)) hb)
  | proj hn hj _ ih =>
    exact .proj hn hj (ih (h.subset (Nat.le_of_lt (ha.nodeBelow hn)) (.refl _))
      (ha.projInfo hn hu))
  | natLit hn hη =>
    rw [Expr.natLit_instL, Expr.natLit_subst]
    exact .natLit hn hη
  | strLit hn hη hμ hχ hf hg =>
    convert ExprId.Denotes.strLit hn hη hμ hχ hf hg using 1
    simp [Expr.strLit, Expr.stringOfList]
  | byteArrayLit hn hη hμ hχ hf hα hβ =>
    rw [Expr.byteArrayLit, Expr.byteArrayMk_instL, Expr.byteList_instL,
      Expr.byteArrayMk_subst, Expr.byteList_subst]
    exact .byteArrayLit hn hη hμ hχ hf hα hβ

def AllFVars (a : LocalArena) (P : ExprId → Prop) (d : Nat) (s : Subst) (u : Info) : Prop :=
  ∀ j, j < u.loose → InMask j u.looseMask → ∀ x, s.bvar d j = .inr x → ExprId.AllFVars a P x

variable {P : ExprId → Prop}

theorem AllFVars.subset (h : AllFVars a P d s u) (hv : v.Subset u) :
    AllFVars a P d s v :=
  fun j hl hj => h j (Nat.lt_of_lt_of_le hl hv.loose) (hv.looseMask _ hj)

theorem AllFVars.under (h : AllFVars a P d s u) (hv : v.under.Subset u) :
    AllFVars a P (d + 1) s v := by
  intro j hl hj x hx
  cases j with
  | zero => rw [bvar_lt _ (by omega)] at hx; cases hx
  | succ j =>
    rw [bvar_succ] at hx
    apply (h.subset hv) j (by simp [Info.under]; omega) hj.under x
    cases he : s.bvar d j with
    | inl => rw [he] at hx; cases hx
    | inr => rw [he] at hx; cases hx; rfl

theorem AllFVars.of_inputs (h : AllFVars a P d s₂ u) (hs : matchesInputs d u s₁ s₂) :
    AllFVars a P d s₁ u := by
  intro j hl hj
  rw [bvar_eq_of_inputs hs hl hj]
  exact h j hl hj

structure Applies (a : LocalArena) (s : Subst) (d : Nat) (i r : ExprId) : Prop where
  «scoped» : ∀ {b : LocalArena} {ζ : Sigs} {D : Interpretation ζ} {G : FCtx}
    {ls : Array LevelId} {n : Nat}, s = .inst G ls → b.Extends a → b.WF → d ≤ n →
    ExprId.Linked b D i → ExprId.Scoped b n r → ExprId.Scoped b (n + G.size) i
  linked : ∀ {b : LocalArena} {ζ : Sigs} {D : Interpretation ζ},
    b.Extends a → ExprId.Linked b D r → ExprId.Linked b D i
  allFVars : ∀ {b : LocalArena} {P : ExprId → Prop} {u : Info},
    b.Extends a → b.WF → b.info i = some u → ExprId.AllFVars b P i →
    AllFVars b P d s u → ExprId.AllFVars b P r
  denotes : ∀ {b : LocalArena}, b.Extends a → b.WF →
    ∀ {ζ : Sigs} {D : Interpretation ζ} {ρ₁ ρ₂ : Nat → Option Nat} {ℓ₁ ℓ₂ n₁ n₂ k₁ k₂ : Nat}
      {σ : Param ℓ₁ → RawLevel ℓ₂} {τ : Metalean.Subst ζ ℓ₂ n₁ n₂} {u : Info} {e : Expr ζ ℓ₁ n₁},
    b.info i = some u →
    Maps b D ρ₁ ρ₂ σ τ k₁ k₂ d s i u →
    ExprId.Denotes b D ρ₁ k₁ i e →
    ExprId.Denotes b D ρ₂ k₂ r (e{fun p => (⟦σ p⟧ : Level ℓ₂)}.subst τ)

theorem Applies.mono {r : ExprId} (h : Applies a₁ s d i r) (he : a₂.Extends a₁) :
    Applies a₂ s d i r :=
  ⟨fun hs hb => h.scoped hs (hb.trans he), fun hb => h.linked (hb.trans he),
    fun hb => h.allFVars (hb.trans he),
    fun hb => h.denotes (hb.trans he)⟩

theorem Applies.of_skip (hv : s.Valid)
    (hs : ∀ {b : LocalArena} {u : Info}, b.Extends a → b.info i = some u → s.skip i d u) :
    Applies a s d i i := by
  refine ⟨fun _ _ _ _ _ h => h.of_le (Nat.le_add_right _ _), fun _ => id,
    fun _ _ _ hi _ => hi, ?_⟩
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ v e hi hm hd
  exact (hm.skip hv (hs hb hi)).unchanged ha hi hd

theorem Applies.empty : Applies a (.inst #[] #[]) d i i :=
  of_skip trivial fun _ _ => rfl

theorem Applies.skip (hu : a.info i = some u) (hv : s.Valid) (hs : s.skip i d u) :
    Applies a s d i i := by
  apply of_skip hv
  intro b v hb hi
  cases Option.some.inj ((hb.info hu).symm.trans hi)
  exact hs

theorem Applies.of_inputs {r : ExprId} (h : Applies a s₁ d i r) (hu : a.info i = some u)
    (hs : matchesInputs d u s₁ s₂) : Applies a s₂ d i r := by
  refine ⟨?_, h.linked, ?_, ?_⟩
  · rintro b ζ D G ls n rfl he ha hdn hi hr
    cases s₁ with
    | close => cases hs
    | inst G₁ ls₁ =>
      have hx := (h.scoped rfl he ha hdn hi hr).loose (he.info hu)
      refine ⟨_, he.info hu, hi.bound ha (he.info hu) ?_⟩
      intro j hm hj
      by_cases hlt : j < d
      · omega
      have ⟨hb, hk⟩ := inputs_inst (j := j - d) hs (by rwa [Nat.add_sub_of_le (by omega)])
        (by rwa [Nat.add_sub_of_le (by omega)])
      cases hy : FCtx.bound G₁ (j - d) with
      | none => have := hk hy; omega
      | some y => have := FCtx.lt_of_bound (hb.symm.trans hy); omega
  · intro b P v hb ha hi ht hm
    cases Option.some.inj ((hb.info hu).symm.trans hi)
    exact h.allFVars hb ha hi ht (hm.of_inputs hs)
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ v e hi hm hd
  cases Option.some.inj ((hb.info hu).symm.trans hi)
  exact h.denotes hb ha hi (hm.of_inputs hs) hd

private theorem allFVars_internVar {v : Nat ⊕ ExprId} {r : ExprId} (he : a₂.Extends a₁)
    (hr : Sum.elim (fun j => a₁.node? r = some (.bvar j)) (r = ·) v)
    (hf : ∀ x, v = .inr x → ExprId.AllFVars a₂ P x) : ExprId.AllFVars a₂ P r := by
  cases v with
  | inl => exact .bvar (he.node hr)
  | inr x =>
    change r = x at hr
    exact hr.symm ▸ hf x rfl

theorem Applies.bvar {j : Nat} {r : ExprId}
    (hn : a.node? i = some (.bvar j))
    (hr : Sum.elim (fun x => a.node? r = some (.bvar x)) (r = ·) (s.bvar d j)) :
    Applies a s d i r := by
  refine ⟨?_, fun he _ => .bvar (he.node hn), ?_, ?_⟩
  · intro b ζ D G ls n hs he ha hdn _ h
    subst s
    have ⟨_, hu⟩ := LocalArena.info_of_node (he.node hn)
    refine ⟨_, hu, ?_⟩
    rw [(ha.bvarInfo (he.node hn) hu).1]
    by_cases hj : j < d
    · omega
    rw [bvar, ite_eq_right hj] at hr
    split at hr
    · have := FCtx.lt_of_bound (by assumption)
      omega
    have ⟨_, hv, hlt⟩ := h
    have := (ha.bvarInfo (he.node hr) hv).1
    omega
  · intro b P v hb ha hi _ hm
    have ⟨hl, hx⟩ := ha.bvarInfo (hb.node hn) hi
    exact allFVars_internVar hb hr (hm j (by omega) hx)
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ v e hi hm hd
  have hn := hb.node hn
  have ⟨hl, hx⟩ := ha.bvarInfo hn hi
  cases hd with
  | bvar y he hn' hk =>
    cases Option.some.inj (hn.symm.trans hn')
    exact (hm.bvar _ (by omega) hx hk y he).denotes hb hr
  | _ => grind

theorem Applies.fvar {j : Nat} {t r : ExprId}
    (hn : a.node? i = some (.fvar j t))
    (hr : Sum.elim (fun x => a.node? r = some (.bvar x)) (r = ·) (s.fvar d i)) :
    Applies a s d i r := by
  refine ⟨?_, fun he _ => .fvar (he.node hn), ?_, ?_⟩
  · intro b ζ D G ls n _ he ha _ _ _
    have ⟨_, hu⟩ := LocalArena.info_of_node (he.node hn)
    exact ⟨_, hu, by rw [(ha.fvarInfo (he.node hn) hu).1]; omega⟩
  · intro _ _ _ he _ _ hi _
    apply allFVars_internVar he hr
    intro x hx
    cases s with
    | inst =>
      cases hx
      exact hi
    | close =>
      rw [fvar] at hx
      split at hx <;> cases hx
      exact hi
  intro b hb ha _ _ _ _ _ _ _ _ _ _ _ _ v e hi hm hd
  have hn := hb.node hn
  have hx := (ha.fvarInfo hn hi).2
  cases hd with
  | fvar y _ hv hk => exact (hm.fvar _ _ _ le_rfl hn hx y hv hk).denotes hb hr
  | _ => grind

end Subst

judgement Replacement.Valid (a : LocalArena) : Replacement → Prop where

  ──────────────────── empty
  Replacement.Valid a .empty

  a.info i = some u
  Subst.Applies a s d i r
  ──────────────────── entry {i u d r s}
  Replacement.Valid a (.entry i d s r)

theorem Replacement.Valid.mono {a₁ a₂ : LocalArena} {r : Replacement}
    (h : r.Valid a₁) (he : a₂.Extends a₁) : r.Valid a₂ := by
  cases h with
  | empty => exact .empty
  | entry hu ha => exact .entry (he.info hu) (ha.mono he)

def Caches.ValidReplacements (s : Caches) : Prop :=
  ∀ (i : Nat) (r : Replacement), s.replacements[i]? = some r → r.Valid s.arena

theorem Caches.ValidReplacements.mono {s₁ s₂ : Caches} (h : s₁.ValidReplacements)
    (he : s₂.Extends s₁) : s₂.ValidReplacements := by
  intro i r hr
  rw [he.replacements] at hr
  exact (h _ _ hr).mono he.arena

structure Subst.Extends (s₂ s₁ : Caches) : Prop where
  caches : Caches.Extends { s₂ with replacements := s₁.replacements } s₁
  valid : s₂.ValidReplacements

variable {t t₁ t₂ t₃ : Caches}

theorem Subst.Extends.refl (hv : t.ValidReplacements) : Subst.Extends t t :=
  ⟨.refl _, hv⟩

theorem Subst.Extends.of_caches (h : t₂.Extends t₁) (hv : t₁.ValidReplacements) :
    Subst.Extends t₂ t₁ :=
  ⟨⟨h.arena, h.imports, rfl, h.failed, h.memo⟩, hv.mono h⟩

theorem Subst.Extends.trans (h₂ : Subst.Extends t₃ t₂) (h₁ : Subst.Extends t₂ t₁) :
    Subst.Extends t₃ t₁ :=
  ⟨⟨h₂.caches.arena.trans h₁.caches.arena, h₂.caches.imports.trans h₁.caches.imports,
    rfl, h₂.caches.failed.trans h₁.caches.failed, fun i m h =>
      (h₂.caches.memo i m h).elim (h₁.caches.memo i m) Or.inr⟩, h₂.valid⟩

@[spec] theorem Subst.remember_spec (s : Subst) (d : Nat) (e : ExprId) (i : Nat) (r : ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun t => t.ValidReplacements ∧ Replacement.Valid t.arena (.entry e d s r) ∧
      ∀ t', Subst.Extends t' t → post r t' ⦄
    s.remember d e i r
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro t h r' t' hr
  have ⟨hv, h, hp⟩ := h
  unfold EStateM.run Subst.remember at hr
  split at hr
  · cases hr
    apply hp
    refine ⟨.refl _, ?_⟩
    intro j x hx
    dsimp only at hx
    rw [Array.getElem?_set] at hx
    split at hx
    · cases hx
      exact h
    exact hv _ _ hx
  cases hr

@[spec] theorem Subst.internVar_spec (v : Nat ⊕ ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun t => ∀ r t', Caches.Extends t' t →
      Sum.elim (fun j => t'.arena.node? r = some (.bvar j)) (r = ·) v → post r t' ⦄
    internVar v
    ⦃ post; fun _ _ => True ⦄ := by
  cases v with
  | inl j => exact intern_spec (.bvar j) post
  | inr x =>
    constructor
    intro t h
    rw [internVar, MonadicWP.wp_pure_eq]
    exact h x t (.refl _) rfl

@[spec] theorem Subst.transform_spec (s : Subst) (d : Nat) (e : ExprId) (rebuild : CheckM ExprId)
    (hr : ∀ post : ExprId → Caches → Prop,
      ⦃ fun t => s.Valid ∧ t.ValidReplacements ∧
        (∀ c, t.arena.get? e = some c → s.skip e d c.info = false) ∧
        ∀ r t', Subst.Extends t' t → Subst.Applies t'.arena s d e r → post r t' ⦄
      rebuild
      ⦃ post; fun _ _ => True ⦄)
    (post : ExprId → Caches → Prop) :
    ⦃ fun t => s.Valid ∧ t.ValidReplacements ∧
      ∀ r t', Subst.Extends t' t → Subst.Applies t'.arena s d e r → post r t' ⦄
    s.transform d e rebuild
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hv, ht, hp⟩
  vcgen [Subst.transform, hr]
  case vc1 hc hs =>
    change t.arena.get? e = some c at hc
    exact hp _ _ (.refl ht) (.skip (u := c.info) (by simp [LocalArena.info, hc]) hv hs)
  case vc2 hc _ j hn _ _ he h =>
    change t.arena.get? e = some c at hc
    exact hp _ _ (.of_caches he ht)
      (.bvar (j := j) (he.arena.node (by simp [LocalArena.node?, hc, hn])) h)
  case vc3 hc _ j x hn _ _ he h =>
    change t.arena.get? e = some c at hc
    exact hp _ _ (.of_caches he ht)
      (.fvar (j := j) (t := x) (he.arena.node (by simp [LocalArena.node?, hc, hn])) h)
  case vc4 | vc5 => assumption
  case vc6 hc hs _ _ _ _ _ hc' =>
    change t.arena.get? e = some c at hc
    cases Option.some.inj (hc.symm.trans hc')
    exact Bool.eq_false_iff.mpr hs
  case vc7 he ha => exact hp _ _ he ha

theorem CheckM.mapM_spec {α β : Type} (P : Caches → Prop) (H : Caches → Caches → Prop)
    (hr : ∀ {s}, P s → H s s) (ht : ∀ {s₁ s₂ s₃}, H s₃ s₂ → H s₂ s₁ → H s₃ s₁)
    (hv : ∀ {s t}, H t s → P t) (ha : ∀ {s t : Caches}, H t s → t.arena.Extends s.arena)
    (xs : Array α) (f : α → CheckM β)
    (R : LocalArena → α → β → Prop)
    (hR : ∀ {a₁ a₂ : LocalArena} {x y}, R a₁ x y → a₂.Extends a₁ → R a₂ x y)
    (hf : ∀ x (post : β → Caches → Prop),
      ⦃ fun t => P t ∧ ∀ y t', H t' t → R t'.arena x y → post y t' ⦄
      f x
      ⦃ post; fun _ _ => True ⦄)
    (post : Array β → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ ys t', H t' t → List.Forall₂ (R t'.arena) xs.toList ys.toList → post ys t' ⦄
    xs.mapM f
    ⦃ post; fun _ _ => True ⦄ := by
  have go (xs : List α) (post : List β → Caches → Prop) :
      ⦃ fun t => P t ∧ ∀ ys t', H t' t → List.Forall₂ (R t'.arena) xs ys → post ys t' ⦄
      xs.mapM f
      ⦃ post; fun _ _ => True ⦄ := by
    induction xs generalizing post with
    | nil =>
      rw [List.mapM_nil]
      vcgen
      rename_i h hp
      exact hp _ _ (hr h) .nil
    | cons x xs ih =>
      rw [List.mapM_cons]
      vcgen [hf, ih]
      case vc1 => assumption
      case vc2 => exact hv (by assumption)
      case vc3 hp _ _ he h _ _ he' hs =>
        exact hp _ _ (ht he' he) (.cons (hR h (ha he')) hs)
  cases xs with
  | mk xs =>
    rw [List.mapM_toArray]
    vcgen [go]
    case vc1 => assumption
    case vc2 hp _ _ he hs => exact hp _ _ he (by simpa using hs)

theorem Subst.mapM_spec {α β : Type} (xs : Array α) (f : α → CheckM β)
    (R : LocalArena → α → β → Prop)
    (hR : ∀ {a₁ a₂ : LocalArena} {x y}, R a₁ x y → a₂.Extends a₁ → R a₂ x y)
    (hf : ∀ x (post : β → Caches → Prop),
      ⦃ fun t => t.ValidReplacements ∧
        ∀ y t', Subst.Extends t' t → R t'.arena x y → post y t' ⦄
      f x
      ⦃ post; fun _ _ => True ⦄)
    (post : Array β → Caches → Prop) :
    ⦃ fun t => t.ValidReplacements ∧ ∀ ys t', Subst.Extends t' t →
      List.Forall₂ (R t'.arena) xs.toList ys.toList → post ys t' ⦄
    xs.mapM f
    ⦃ post; fun _ _ => True ⦄ :=
  CheckM.mapM_spec Caches.ValidReplacements Subst.Extends Subst.Extends.refl Subst.Extends.trans
    Subst.Extends.valid (fun h => h.caches.arena) xs f R hR hf post

variable {s : Subst} {d : Nat} {i r : ExprId}

def LevelId.Applies (ls : Array LevelId) (a : LocalArena) (i j : LevelId) : Prop :=
  ∀ {b : LocalArena}, b.Extends a → b.WF →
    ∀ {ℓ₁ ℓ₂ : Nat} {l : RawLevel ℓ₁} (σ : Param ℓ₁ → RawLevel ℓ₂),
    LevelId.Arguments b ls σ → LevelId.Denotes b.level? i l → LevelId.Denotes b.level? j l{σ}

theorem LevelId.Applies.mono {ls : Array LevelId} {a₁ a₂ : LocalArena} {i j : LevelId}
    (h : Applies ls a₁ i j) (he : a₂.Extends a₁) : Applies ls a₂ i j :=
  fun hb => h (hb.trans he)

@[spec] theorem Subst.instLevel_spec (s : Subst) (i : LevelId)
    (post : LevelId → Caches → Prop) :
    ⦃ fun t => ∀ j t', Caches.Extends t' t → LevelId.Applies s.levels t'.arena i j → post j t' ⦄
    s.instLevel i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [Subst.instLevel]
  case vc1 hp hs =>
    apply hp i _ (.refl _)
    intro _ _ _ _ _ _ σ hσ hi
    rw [Array.isEmpty_iff.mp hs] at hσ
    exact hσ.empty hi
  case vc2 hp hs j t he hi =>
    apply hp _ _ he
    intro _ hb ha _ _ _ σ hσ hd
    generalize s.levels = ls at hσ hs hi
    cases hσ with
    | nil => contradiction
    | inst h => exact hi hb ha σ hd h

theorem LocalArena.WF.levelInfo {u : Info} {n : ExprNode}
    (ha : a.WF) (hn : a.node? i = some n) (hu : a.info i = some u)
    (hl : n matches .sort .. | .const ..) (hs : s.skip i d u = false) :
    u.param := by
  have ⟨_, _, h⟩ := ha.nodeInfo hn hu
  cases n <;> cases hl
  all_goals
    rw [analyze] at h
    have ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases u
    cases h
    cases s with
    | close => simp [Subst.skip] at hs
    | inst =>
      simp only [Subst.skip, Nat.zero_le, decide_true, Bool.or_true, Bool.true_and,
        Bool.or_eq_false_iff] at hs
      simpa using hs.2

theorem Subst.Applies.sort {u : Info} {l l' : LevelId}
    (hn : a.node? i = some (.sort l)) (hu : a.info i = some u)
    (hs : s.skip i d u = false) (hl : LevelId.Applies s.levels a l l')
    (hr : a.node? r = some (.sort l')) :
    Subst.Applies a s d i r := by
  refine ⟨fun _ he ha _ _ _ => .closed ha (he.node hn) rfl, fun he _ => .sort (he.node hn),
    fun he _ _ _ _ => .sort (he.node hr), ?_⟩
  intro b he ha ζ _ _ _ ℓ₁ ℓ₂ _ _ _ _ σ _ _ _ hi hm hd
  arena_mono b at hn hu hr
  cases Option.some.inj (hu.symm.trans hi)
  have hp := ha.levelInfo hn hi rfl hs
  cases hd with
  | @sort n k i j x hn' hd =>
    cases Option.some.inj (hn.symm.trans hn')
    change ExprId.Denotes _ _ _ _ _ (.sort (⟦x⟧ : Level ℓ₁){fun p => (⟦σ p⟧ : Level ℓ₂)})
    rw [← Level.mk_inst]
    exact .sort hr (hl he ha σ (hm.levels hp) hd)
  | _ => grind

theorem Subst.Applies.const {u : Info} {p : Nat} {ls ls' : Array LevelId}
    (hn : a.node? i = some (.const p ls)) (hu : a.info i = some u)
    (hs : s.skip i d u = false)
    (hl : List.Forall₂ (LevelId.Applies s.levels a) ls.toList ls'.toList)
    (hr : a.node? r = some (.const p ls')) :
    Subst.Applies a s d i r := by
  have ⟨hsize, hl⟩ := Array.forall₂_toList.mp hl
  constructor
  · exact fun _ he ha _ _ _ => .closed ha (he.node hn) rfl
  · intro b ζ D he h
    arena_mono b at hn hr
    have ⟨_, ht⟩ : ∃ e, D.code p ls.size = some e := by
      rw [← hsize]
      exact h.of_const hr
    exact .const hn ht
  · exact fun he _ _ _ _ => .const (he.node hr)
  intro b he ha _ _ _ _ ℓ₁ ℓ₂ _ _ _ _ σ _ _ _ hi hm hd
  arena_mono b at hn hu hr
  cases Option.some.inj (hu.symm.trans hi)
  have hp := ha.levelInfo hn hi rfl hs
  obtain ⟨_, vs, hc, hvs, rfl⟩ := hd.of_const hn
  simp only [Expr.instL_wkClosed, Expr.wkClosed_subst, Expr.instL_instL,
    InstLevel.inst_tuple, ← Level.mk_inst]
  apply ExprId.Denotes.const_of_size hr hc hsize
  intro j
  exact hl j he ha σ (hm.levels hp) (hvs j)

theorem Subst.Applies.app {f f' : ExprId} {xs ys : Array ExprId}
    (hn : a.node? i = some (.app f xs)) (hf : Subst.Applies a s d f f')
    (hx : List.Forall₂ (Subst.Applies a s d) xs.toList ys.toList)
    (hr : ExprId.Apps a f' ys r) :
    Subst.Applies a s d i r := by
  have ⟨heq, hxy⟩ := Array.forall₂_toList.mp hx
  constructor
  · intro b ζ D G ls n hs he ha hdn hi h
    arena_mono b at hn hr
    have ⟨hf', hx'⟩ := hr.scoped ha h
    have ⟨hfi, hxi⟩ := hi.of_app hn
    refine .app ha hn (hf.scoped hs he ha hdn hfi hf') ?_
    rw [Array.forall_mem_iff_forall_getElem]
    intro j hj
    exact (hxy ⟨j, hj⟩).scoped hs he ha hdn
      (hxi _ (Array.getElem_mem _)) (hx' _ (Array.getElem_mem _))
  · intro b ζ D he h
    arena_mono b at hn hr
    have ⟨hf', hx'⟩ := hr.linked h
    refine .app hn (hf.linked he hf') ?_
    rw [Array.forall_mem_iff_forall_getElem]
    intro j hj
    exact (hxy ⟨j, hj⟩).linked he (hx' _ (Array.getElem_mem _))
  · intro b _ _ he ha hu h hm
    arena_mono b at hn hr
    have ⟨hf', hx'⟩ := h.of_app hn
    have ⟨⟨_, huf, hsf⟩, hus⟩ := ha.appInfo hn hu
    apply hr.allFVars (hf.allFVars he ha huf hf' (hm.subset hsf))
    rw [Array.forall_mem_iff_forall_getElem]
    intro j hj
    have hj' : j < xs.size := heq ▸ hj
    have ⟨_, hu, hs⟩ := hus ⟨j, hj'⟩
    exact (hxy ⟨j, hj'⟩).allFVars he ha hu (hx' _ (Array.getElem_mem _)) (hm.subset hs)
  intro b he ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hm hd
  arena_mono b at hn hr
  have ⟨hbf, hbx⟩ := ha.nodeBelow hn
  have ⟨⟨_, huf, hsf⟩, hus⟩ := ha.appInfo hn hu
  obtain ⟨_, _, rfl, hf', hx'⟩ := hd.of_app_fin hn
  rw [Expr.instL_apps, Expr.subst_apps]
  have hf := hf.denotes he ha huf (hm.subset hbf.le hsf) hf'
  refine hr.denotes_of_size hf heq ?_
  intro j
  have ⟨_, hu, hs⟩ := hus j
  exact (hxy j).denotes he ha hu
    (hm.subset (hbx _ (Array.getElem_mem _)).le hs) (hx' j)

theorem Subst.Applies.binder_scoped {t b t' b' : ExprId}
    (hn : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b))
    (ht : Subst.Applies a s d t t') (hb : Subst.Applies a s (d + 1) b b')
    (hr : a.node? r = some (.lam t' b') ∨ a.node? r = some (.forallE t' b'))
    {c : LocalArena} {ζ : Sigs} {D : Interpretation ζ} {G : FCtx} {ls : Array LevelId} {n : Nat}
    (hs : s = .inst G ls) (he : c.Extends a) (ha : c.WF) (hdn : d ≤ n)
    (hi : ExprId.Linked c D i) (h : ExprId.Scoped c n r) : ExprId.Scoped c (n + G.size) i := by
  arena_mono c at hn hr
  have ⟨ht', hb'⟩ := hi.of_binder hn
  have ⟨hs₁, hs₂⟩ := (ExprId.Scoped.binder_iff ha hr).mp h
  apply (ExprId.Scoped.binder_iff ha hn).mpr
  refine ⟨ht.scoped hs he ha hdn ht' hs₁, ?_⟩
  simpa [Nat.succ_add] using hb.scoped hs he ha (Nat.succ_le_succ hdn) hb' hs₂

theorem Subst.Applies.binder {t b t' b' : ExprId}
    (ht : Subst.Applies a s d t t') (hb : Subst.Applies a s (d + 1) b b')
    (h : a.node? i = some (.lam t b) ∧ a.node? r = some (.lam t' b') ∨
      a.node? i = some (.forallE t b) ∧ a.node? r = some (.forallE t' b')) :
    Subst.Applies a s d i r := by
  have hi := h.imp And.left And.left
  have hr := h.imp And.right And.right
  constructor
  · exact binder_scoped hi ht hb hr
  · intro c _ _ he hd
    arena_mono c at hi hr
    have ⟨ht', hb'⟩ := hd.of_binder hr
    have ht := ht.linked he ht'
    have hb := hb.linked he hb'
    rcases hi with hn | hn
    · exact .lam hn ht hb
    exact .forallE hn ht hb
  · intro c _ _ he ha hu hd hm
    arena_mono c at hi hr
    obtain ⟨_, _, hut, hub, rfl⟩ := ha.binderInfo hi hu
    have ⟨ht', hb'⟩ := hd.of_binder hi
    have ht := ht.allFVars he ha hut ht' (hm.subset (.left _ _))
    have hb := hb.allFVars he ha hub hb' (hm.under (.right _ _))
    rcases hr with hn | hn
    · exact .lam hn ht hb
    exact .forallE hn ht hb
  intro c he ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hm hd
  arena_mono c at hi
  have ⟨_, _, hut, hub, hmt, hmb⟩ := hm.binder ha hu hi
  have ht {e} := ht.denotes (e := e) he ha hut hmt
  have hb {e} := hb.denotes (e := e) he ha hub hmb
  rcases h with ⟨hi, hr⟩ | ⟨hi, hr⟩ <;> arena_mono c at hi hr
  · obtain ⟨_, _, rfl, ht', hb'⟩ := hd.of_lam hi
    exact .lam hr (ht ht') (hb hb')
  obtain ⟨_, _, rfl, ht', hb'⟩ := hd.of_forallE hi
  exact .forallE hr (ht ht') (hb hb')

theorem Subst.Applies.letE {t v b t' v' b' : ExprId}
    (hn : a.node? i = some (.letE t v b)) (ht : Subst.Applies a s d t t')
    (hv : Subst.Applies a s d v v') (hb : Subst.Applies a s (d + 1) b b')
    (hr : a.node? r = some (.letE t' v' b')) :
    Subst.Applies a s d i r := by
  constructor
  · intro c ζ D G ls n hs he ha hdn hi h
    arena_mono c at hn hr
    have ⟨ht', hv', hb'⟩ := hi.of_letE hn
    have ⟨hs₁, hs₂, hs₃⟩ := (ExprId.Scoped.letE_iff ha hr).mp h
    apply (ExprId.Scoped.letE_iff ha hn).mpr
    refine ⟨ht.scoped hs he ha hdn ht' hs₁, hv.scoped hs he ha hdn hv' hs₂, ?_⟩
    simpa [Nat.succ_add] using hb.scoped hs he ha (Nat.succ_le_succ hdn) hb' hs₃
  · intro c _ _ he h
    arena_mono c at hn hr
    have ⟨ht', hv', hb'⟩ := h.of_letE hr
    exact .letE hn (ht.linked he ht') (hv.linked he hv') (hb.linked he hb')
  · intro c _ _ he ha hu hi hm
    arena_mono c at hn hr
    obtain ⟨_, _, _, hut, huv, hub, rfl⟩ := ha.letInfo hn hu
    have ⟨ht', hv', hb'⟩ := hi.of_letE hn
    have htv := hm.subset (.left _ _)
    exact .letE hr (ht.allFVars he ha hut ht' (htv.subset (.left _ _)))
      (hv.allFVars he ha huv hv' (htv.subset (.right _ _)))
      (hb.allFVars he ha hub hb' (hm.under (.right _ _)))
  intro c he ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hm hd
  arena_mono c at hn hr
  obtain ⟨_, _, _, hut, huv, hub, rfl⟩ := ha.letInfo hn hu
  have ⟨hbt, hbv, hbb⟩ := ha.nodeBelow hn
  obtain ⟨_, _, _, rfl, ht', hv', hb'⟩ := hd.of_letE hn
  exact .letE hr
    (ht.denotes he ha hut (hm.subset hbt.le ((Info.Subset.left _ _).trans (.left _ _))) ht')
    (hv.denotes he ha huv (hm.subset hbv.le ((Info.Subset.right _ _).trans (.left _ _))) hv')
    (hb.denotes he ha hub (hm.under ha hbb.le (.right _ _)) hb')

theorem Subst.Applies.proj {p j : Nat} {x x' : ExprId}
    (hn : a.node? i = some (.proj p j x)) (hx : Subst.Applies a s d x x')
    (hr : a.node? r = some (.proj p j x')) :
    Subst.Applies a s d i r := by
  constructor
  · intro b ζ D G ls n hs he ha hdn hi h
    arena_mono b at hn hr
    have ⟨_, _, hx'⟩ := hi.of_proj hn
    exact (ExprId.Scoped.proj_iff ha hn).mpr
      (hx.scoped hs he ha hdn hx' ((ExprId.Scoped.proj_iff ha hr).mp h))
  · intro b _ _ he h
    arena_mono b at hn hr
    have ⟨_, hj, hx'⟩ := h.of_proj hr
    exact .proj hn hj (hx.linked he hx')
  · intro b _ _ he ha hu hi hm
    arena_mono b at hn hr
    exact .proj hr (hx.allFVars he ha (ha.projInfo hn hu) (hi.of_proj hn) hm)
  intro b he ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hm hd
  arena_mono b at hn hr
  have hb : x.idx < i.idx := ha.nodeBelow hn
  obtain ⟨_, _, hj, hx', rfl⟩ := hd.of_proj hn
  exact .proj hr hj (hx.denotes he ha (ha.projInfo hn hu) (hm.subset hb.le (.refl _)) hx')

@[spec] theorem Subst.mapLevels_spec (s : Subst) (ls : Array LevelId)
    (post : Array LevelId → Caches → Prop) :
    ⦃ fun t => t.ValidReplacements ∧ ∀ ys t', Subst.Extends t' t →
      List.Forall₂ (LevelId.Applies s.levels t'.arena) ls.toList ys.toList → post ys t' ⦄
    ls.mapM s.instLevel
    ⦃ post; fun _ _ => True ⦄ := by
  apply Subst.mapM_spec ls _ (LevelId.Applies s.levels) LevelId.Applies.mono
  intro x post
  vcgen
  rename_i hv hp _ _ he hi
  exact hp _ _ (.of_caches he hv) hi

theorem Subst.mapArgs_spec (s : Subst) (d : Nat) (xs : Array ExprId)
    (f : {x // x ∈ xs} → CheckM ExprId)
    (hr : ∀ x (post : ExprId → Caches → Prop),
      ⦃ fun t => s.Valid ∧ t.ValidReplacements ∧
        ∀ r t', Subst.Extends t' t → Subst.Applies t'.arena s d x.val r → post r t' ⦄
      f x
      ⦃ post; fun _ _ => True ⦄)
    (post : Array ExprId → Caches → Prop) :
    ⦃ fun t => s.Valid ∧ t.ValidReplacements ∧
      ∀ ys t', Subst.Extends t' t →
      List.Forall₂ (Subst.Applies t'.arena s d) xs.toList ys.toList → post ys t' ⦄
    xs.attach.mapM f
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hs, hv, hp⟩
  refine (Subst.mapM_spec xs.attach f
    (fun a (x : {x // x ∈ xs}) y => Subst.Applies a s d x.val y)
    (fun h he => h.mono he) (fun x p => ⟨fun u hu => (hr x p).le_wp u ⟨hs, hu⟩⟩)
    post).le_wp t ⟨hv, ?_⟩
  intro zs t'' he h
  apply hp _ _ he
  have h := (List.forall₂_map_left_iff (f := Subtype.val) (R := Subst.Applies t''.arena s d)).mpr h
  simpa using h

@[spec] theorem Subst.cached_spec (s : Subst) (d : Nat) (e : ExprId) (u : Info)
    (rebuild : CheckM ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun t => t.ValidReplacements ∧ t.arena.info e = some u ∧
      (∀ r t', Subst.Extends t' t → Subst.Applies t'.arena s d e r → post r t') ∧
      wp rebuild (fun r t' => Subst.Extends t' t ∧ Subst.Applies t'.arena s d e r)
        (fun _ _ => True) t ⦄
    s.cached d e u rebuild
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨hv, hu, hp, hw⟩
  vcgen (jp := true) -errorOnMissingSpec [Subst.cached]
  case vc1 hx h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
    cases hv _ _ hx with
    | entry _ ha => exact hp _ _ (.refl hv) (ha.of_inputs hu hs)
  case vc2 h =>
    obtain ⟨rfl, _⟩ := h
    refine WP.wp_mono_post (x := rebuild) ?_ _ hw
    intro r t' ⟨he, ha⟩
    exact (Subst.remember_spec s d e _ r post).le_wp t'
      ⟨he.valid, .entry (he.caches.arena.info hu) ha,
        fun _ he' => hp _ _ (he'.trans he) (ha.mono he'.caches.arena)⟩

@[spec] theorem Subst.rebuild_spec (s : Subst) (d : Nat) (e : ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun t => s.Valid ∧ t.ValidReplacements ∧
      (∀ c, t.arena.get? e = some c → s.skip e d c.info = false) ∧
      ∀ r t', Subst.Extends t' t → Subst.Applies t'.arena s d e r → post r t' ⦄
    s.rebuild d e
    ⦃ post; fun _ _ => True ⦄ := by
  induction e using (measure ExprId.idx).wf.induction generalizing d post with
  | h e ih =>
    have hv (x : ExprId) (hx : x.idx < e.idx) (d : Nat) post :=
      Subst.transform_spec s d x _ (ih x hx d) post
    rw [Subst.rebuild]
    vcgen [Subst.mapArgs_spec s d, hv, apps_result_spec]
    all_goals try assumption
    case vc2 c _ =>
      simp [LocalArena.info, c.property]
    case vc3 | vc7 | vc8 | vc12 | vc18 | vc19 | vc26 | vc27 | vc34 | vc36 |
        vc37 | vc44 | vc47 | vc50 =>
      grind only [→ Extends.valid, → Extends.of_caches, → Extends.trans]
    all_goals
      let c := ‹{ x // st.arena.get? e = some x }›
      have hn := ‹c.val.node = _›
      have hn' := (show st.arena.node? e = some c.val.node from by
        simp [LocalArena.node?, c.property]).trans (congrArg some hn)
      have h := st.arenaWF.nodeBelow hn'
    case vc13 x _ _ _ _ _ =>
      exact h.2 _ x.property
    case vc14 | vc22 | vc30 | vc41 => exact h.1
    case vc21 | vc29 => exact h.2
    case vc39 =>
      have ⟨_, _, hb⟩ := h
      exact hb
    case vc40 => exact h.2.1
    case vc46 => exact h
    case vc9 hf _ _ _ hys _ t _ hr =>
      arena_mono t at hn' hf hys
      exact Applies.app hn' hf hys hr
    case vc20 ht _ _ _ hb _ t _ hr =>
      arena_mono t at hn' ht hb
      exact Applies.binder ht hb (.inl ⟨hn', hr⟩)
    case vc28 ht _ _ _ hb _ t _ hr =>
      arena_mono t at hn' ht hb
      exact Applies.binder ht hb (.inr ⟨hn', hr⟩)
    case vc38 ht _ _ hv _ _ _ hb _ t _ hr =>
      arena_mono t at hn' ht hv hb
      exact Applies.letE hn' ht hv hb hr
    case vc45 hx _ t _ hr =>
      arena_mono t at hn' hx
      exact Applies.proj hn' hx hr
    all_goals
      have hs := ‹∀ c, st.arena.get? e = some c → s.skip e d c.info = false› _ c.property
      have hu : st.arena.info e = some c.val.info := by simp [LocalArena.info, c.property]
    case vc48 hi _ t _ hr =>
      arena_mono t at hn' hu hi
      exact Applies.sort hn' hu hs hi hr
    case vc51 hl _ t _ hr =>
      arena_mono t at hn' hu hl
      exact Applies.const hn' hu hs hl hr

@[spec] theorem Subst.visit_spec (s : Subst) (d : Nat) (e : ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun t => s.Valid ∧ t.ValidReplacements ∧
      ∀ r t', Subst.Extends t' t → Subst.Applies t'.arena s d e r → post r t' ⦄
    s.visit d e
    ⦃ post; fun _ _ => True ⦄ :=
  Subst.transform_spec s d e _ (Subst.rebuild_spec s d e) post

end Metalean.Checker.Fast
