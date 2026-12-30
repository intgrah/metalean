/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Arena

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Metalean.Checker.Fast

def LevelNode.Below (n : Nat) : LevelNode → Prop
  | .zero | .param _ => True
  | .succ i => i.idx < n
  | .max i j | .imax i j => i.idx < n ∧ j.idx < n

def ExprNode.Below (n : Nat) : ExprNode → Prop
  | .app f xs => f.idx < n ∧ ∀ x ∈ xs, x.idx < n
  | .lam t b | .forallE t b => t.idx < n ∧ b.idx < n
  | .letE t v b => t.idx < n ∧ v.idx < n ∧ b.idx < n
  | .fvar _ t | .proj _ _ t => t.idx < n
  | .const .. | .sort _ | .bvar _ | .natLit _ | .strLit _ | .byteArrayLit _ => True

namespace LocalArena

structure Extends (a₂ a₁ : LocalArena) : Prop where
  levels : ∀ i c, a₁.level? i = some c → a₂.level? i = some c
  nodes : ∀ i c, a₁.get? i = some c → a₂.get? i = some c

structure WF (a : LocalArena) : Prop where
  levels : ∀ i c, a.level? i = some c →
    ∃ b, a.Extends b ∧ b.levels.size = i.idx ∧ c.node.analyze b.level? = some c
  nodes : ∀ i c, a.get? i = some c →
    ∃ b, a.Extends b ∧ b.nodes.size = i.idx ∧ b.analyze c.node = some c
  levelIndex : ∀ u i, a.levelIndex[u]? = some i → ∃ c, a.level? i = some c ∧ c.node = u

variable {a a₁ a₂ a₃ : LocalArena}

theorem Extends.refl (a : LocalArena) : a.Extends a :=
  ⟨fun _ _ => id, fun _ _ => id⟩

theorem Extends.trans (h₂ : a₃.Extends a₂) (h₁ : a₂.Extends a₁) : a₃.Extends a₁ :=
  ⟨fun i c h => h₂.levels i c (h₁.levels i c h), fun i c h => h₂.nodes i c (h₁.nodes i c h)⟩

theorem Extends.node (h : a₂.Extends a₁) {i : ExprId} {n : ExprNode}
    (hn : a₁.node? i = some n) : a₂.node? i = some n := by
  have ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hn
  exact Option.map_eq_some_iff.mpr ⟨c, h.nodes _ _ hc, he⟩

theorem lt_of_level? {i : LevelId} {c : LevelCell} (h : a.level? i = some c) :
    i.idx < a.levels.size := (Array.getElem?_eq_some_iff.mp h).1

theorem lt_of_get? {i : ExprId} {c : Cell} (h : a.get? i = some c) :
    i.idx < a.nodes.size := (Array.getElem?_eq_some_iff.mp h).1

theorem lt_of_info {i : ExprId} {d : Info} (h : a.info i = some d) :
    i.idx < a.nodes.size := by
  have ⟨_, hi, _⟩ := Option.map_eq_some_iff.mp h
  exact lt_of_get? hi

private theorem WF.levelSpec (ha : a.WF) {i : LevelId} {c : LevelCell} (h : a.level? i = some c) :
    c.node.Below i.idx ∧ c.node.analyze a.level? = some c := by
  have ⟨b, he, hn, hd⟩ := ha.levels i c h
  rw [← hn]
  cases hu : c.node <;> rw [hu] at hd <;>
    simp only [LevelNode.analyze, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd ⊢
  case zero | param => exact ⟨trivial, hd⟩
  case succ =>
    have ⟨x, hx, hr⟩ := hd
    exact ⟨lt_of_level? hx, x, he.levels _ _ hx, hr⟩
  all_goals
    have ⟨x, hx, y, hy, hr⟩ := hd
    exact ⟨⟨lt_of_level? hx, lt_of_level? hy⟩, x, he.levels _ _ hx, y, he.levels _ _ hy, hr⟩

theorem WF.levelBelow (ha : a.WF) {i : LevelId} {c : LevelCell} (h : a.level? i = some c) :
    c.node.Below i.idx :=
  (ha.levelSpec h).1

private theorem analyzeArgs_spec {n : ExprNode} {xs : Array ExprId} {d : Cell}
    {l k : Nat} {m u : UInt64} {p : Bool} (h : a.analyzeArgs n xs l m p u k = some d) :
    d.node = n ∧ Info.Subset ⟨l, m, p, u⟩ d.info ∧
      (∀ j, j < k → ∀ hj : j < xs.size, ∃ v, a.info xs[j] = some v ∧ v.Subset d.info) ∧
      ∀ b, l ≤ b → (∀ j : Fin xs.size, ∀ c, a.get? xs[j] = some c → c.loose ≤ b) → d.loose ≤ b := by
  induction k generalizing l m p u with
  | zero =>
    rw [analyzeArgs] at h
    cases h
    exact ⟨rfl, .refl _, fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ hl _ => hl⟩
  | succ k ih =>
    rw [analyzeArgs] at h
    have ⟨x, he, ht⟩ := Option.bind_eq_some_iff.mp h
    have ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp he
    have ⟨hn, hs, hx, hb⟩ := ih hr
    refine ⟨hn, (Info.Subset.left _ c.info).trans hs, ?_,
      fun b hl h => hb b (max_le hl (h ⟨k, hk⟩ _ hc)) h⟩
    intro j hj h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hx j hlt h
    exact ⟨c.info, by simp [info, hc], (Info.Subset.right ⟨l, m, p, u⟩ _).trans hs⟩

private theorem analyze_app {f : ExprId} {xs : Array ExprId} {d : Cell}
    (h : a.analyze (.app f xs) = some d) :
    ∃ c, a.get? f = some c ∧
      a.analyzeArgs (.app f xs) xs c.loose c.localMask c.param c.looseMask xs.size = some d := by
  rw [analyze] at h
  have ⟨c, hc, ht⟩ := Option.bind_eq_some_iff.mp h
  have ⟨_, _, hx⟩ := Option.bind_eq_some_iff.mp ht
  exact ⟨c, hc, hx⟩

private theorem analyze_spec {n : ExprNode} {d : Cell} (h : a.analyze n = some d) :
    d.node = n ∧ n.Below a.nodes.size := by
  cases n with
  | app f xs =>
    have ⟨_, hf, hx⟩ := analyze_app h
    have ⟨hn, _, hs, _⟩ := analyzeArgs_spec hx
    refine ⟨hn, lt_of_get? hf, Array.forall_mem_iff_forall_getElem.mpr ?_⟩
    intro j hj
    have ⟨_, hv, _⟩ := hs j hj hj
    exact lt_of_info hv
  | _ =>
    simp [analyze, Option.bind_eq_some_iff, Cell.ofInfo] at h
    grind [ExprNode.Below, lt_of_info]

theorem WF.below (ha : a.WF) {i : ExprId} {c : Cell} (h : a.get? i = some c) :
    c.node.Below i.idx := by
  have ⟨_, _, hn, hd⟩ := ha.nodes i c h
  exact hn ▸ (analyze_spec hd).2

theorem WF.nodeBelow (ha : a.WF) {i : ExprId} {n : ExprNode} (h : a.node? i = some n) :
    n.Below i.idx := by
  have ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp h
  exact he ▸ ha.below hc

theorem WF.empty {index : Array Nat} : WF { index } := by
  constructor
  · simp [level?]
  · simp [get?]
  · simp

theorem analyze_eq {n : ExprNode} {d : Cell} (h : a.analyze n = some d) : d.node = n :=
  (analyze_spec h).1

theorem WF.push {n : ExprNode} {d : Cell} (ha : a.WF) (h : a.analyze n = some d)
    (index : Array Nat) :
    let b := { a with nodes := a.nodes.push d, index }
    b.Extends a ∧ b.WF ∧ b.node? ⟨a.nodes.size⟩ = some n := by
  intro b
  have hn := analyze_eq h
  have he : b.Extends a := by
    refine ⟨fun _ _ => id, ?_⟩
    intro i c hi
    change (a.nodes.push _)[i.idx]? = some c
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_get? hi))]
    exact hi
  refine ⟨he, ⟨?_, ?_, ha.levelIndex⟩, by simp [b, node?, get?, hn]⟩
  · intro i c hi
    have ⟨b', hb, hsize, hc⟩ := ha.levels i c hi
    exact ⟨b', he.trans hb, hsize, hc⟩
  · intro i c hi
    change (a.nodes.push _)[i.idx]? = some c at hi
    rw [Array.getElem?_push] at hi
    split at hi
    · next hsize =>
      cases hi
      refine ⟨a, he, hsize.symm, ?_⟩
      rwa [hn]
    have ⟨b', hb, hsize, hc⟩ := ha.nodes i c hi
    exact ⟨b', he.trans hb, hsize, hc⟩

theorem WF.pushLevel {u : LevelNode} {c : LevelCell} (ha : a.WF)
    (h : u.analyze a.level? = some c) :
    let i : LevelId := ⟨a.levels.size⟩
    let b := { a with levels := a.levels.push c, levelIndex := a.levelIndex.insert u i }
    b.Extends a ∧ b.WF ∧ ∃ l, b.level? i = some l ∧ l.node = u := by
  intro i b
  have he : b.Extends a := by
    refine ⟨?_, fun _ _ => id⟩
    intro j l hj
    change (a.levels.push c)[j.idx]? = some l
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_level? hj))]
    exact hj
  have hn : c.node = u := by
    cases u <;> simp [LevelNode.analyze, Option.bind_eq_some_iff] at h <;> grind
  have hl : b.level? i = some c := by simp [b, level?, i]
  refine ⟨he, ⟨?_, ?_, ?_⟩, c, hl, hn⟩
  · intro j l hj
    change (a.levels.push c)[j.idx]? = some l at hj
    rw [Array.getElem?_push] at hj
    split at hj
    · next hsize =>
      cases hj
      exact ⟨a, he, hsize.symm, hn.symm ▸ h⟩
    have ⟨b', hb, hsize, hc⟩ := ha.levels j l hj
    exact ⟨b', he.trans hb, hsize, hc⟩
  · intro j l hj
    have ⟨b', hb, hsize, hc⟩ := ha.nodes j l hj
    exact ⟨b', he.trans hb, hsize, hc⟩
  · intro v j hj
    simp only [b, Std.HashMap.getElem?_insert, beq_iff_eq] at hj
    split at hj
    · cases hj
      exact ⟨c, hl, hn.trans (by assumption)⟩
    have ⟨l, hm, hv⟩ := ha.levelIndex v j hj
    exact ⟨l, he.levels _ _ hm, hv⟩

theorem WF.intern {n : ExprNode} {i : ExprId} (ha : a₁.WF)
    (h : a₁.intern n = some (i, a₂)) :
    a₂.Extends a₁ ∧ a₂.WF ∧ a₂.node? i = some n := by
  unfold LocalArena.intern at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact ⟨.refl _, ha, by assumption⟩
  · have ⟨d, hd, he⟩ := Option.bind_eq_some_iff.mp h
    split at he
    · have ⟨index, _, hindex⟩ := Option.bind_eq_some_iff.mp he
      cases hindex
      exact ha.push hd index
    cases he
    exact ha.push hd _

theorem WF.level {u : LevelNode} {i : LevelId} (ha : a₁.WF)
    (h : a₁.level u = some (i, a₂)) :
    a₂.Extends a₁ ∧ a₂.WF ∧ ∃ c, a₂.level? i = some c ∧ c.node = u := by
  unfold LocalArena.level at h
  split at h
  · next hi =>
    cases h
    exact ⟨.refl _, ha, ha.levelIndex _ _ hi⟩
  have ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  exact ha.pushLevel hc

end LocalArena

theorem LevelId.Denotes.mono {a₁ a₂ : LocalArena} {ℓ : Nat} {i : LevelId} {l : RawLevel ℓ}
    (h : i.Denotes a₁.level? l) (ha : a₂.Extends a₁) : i.Denotes a₂.level? l := by
  induction h with
  | zero hi hn => exact .zero (ha.levels _ _ hi) hn
  | param p hi hn => exact .param p (ha.levels _ _ hi) hn
  | succ hi hn _ ih => exact .succ (ha.levels _ _ hi) hn ih
  | max hi hn _ _ ih₁ ih₂ => exact .max (ha.levels _ _ hi) hn ih₁ ih₂
  | imax hi hn _ _ ih₁ ih₂ => exact .imax (ha.levels _ _ hi) hn ih₁ ih₂

variable {a : LocalArena} {ℓ ℓ₁ ℓ₂ : Nat} {i : LevelId} {c : LevelCell}

theorem LocalArena.Extends.info {a₁ a₂ : LocalArena} (h : a₂.Extends a₁)
    {i : ExprId} {d : Info} (hd : a₁.info i = some d) : a₂.info i = some d := by
  have ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hd
  exact Option.map_eq_some_iff.mpr ⟨c, h.nodes _ _ hc, he⟩

theorem LocalArena.WF.nodeInfo (ha : a.WF) {i : ExprId} {n : ExprNode} {d : Info}
    (hn : a.node? i = some n) (hd : a.info i = some d) :
    ∃ b, a.Extends b ∧ b.analyze n = some (.ofInfo n d) := by
  have ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hn
  have ⟨b, hb, _, h⟩ := ha.nodes i c hc
  rw [LocalArena.info, hc, Option.map_some, Option.some.injEq] at hd
  subst n d
  exact ⟨b, hb, h⟩

theorem LocalArena.analyzeArgs_loose {n : ExprNode} {xs : Array ExprId} {d : Cell}
    {l k i : Nat} {m u : UInt64} {p : Bool}
    (h : a.analyzeArgs n xs l m p u i = some d) (hl : l ≤ k)
    (hx : ∀ j : Fin xs.size, ∀ c, a.get? xs[j] = some c → c.loose ≤ k) : d.loose ≤ k := by
  have ⟨_, _, _, hb⟩ := analyzeArgs_spec h
  exact hb k hl hx

theorem LocalArena.analyzeArgs_subset {n : ExprNode} {xs : Array ExprId} {d : Cell}
    {l k : Nat} {m u : UInt64} {p : Bool} (h : a.analyzeArgs n xs l m p u k = some d) :
    Info.Subset ⟨l, m, p, u⟩ d.info ∧
    ∀ j, j < k → ∀ hj : j < xs.size, ∃ v, a.info xs[j] = some v ∧ v.Subset d.info := by
  have ⟨_, hs, hx, _⟩ := analyzeArgs_spec h
  exact ⟨hs, hx⟩

theorem LocalArena.WF.appInfo {i f : ExprId} {xs : Array ExprId} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.app f xs)) (hd : a.info i = some d) :
    (∃ v, a.info f = some v ∧ v.Subset d) ∧
    ∀ j : Fin xs.size, ∃ v, a.info xs[j] = some v ∧ v.Subset d := by
  have ⟨b, he, hb⟩ := ha.nodeInfo hn hd
  have ⟨c, hc, hx⟩ := analyze_app hb
  have ⟨hsub, hs⟩ := analyzeArgs_subset hx
  refine ⟨⟨c.info, by simp [info, he.nodes _ _ hc], hsub⟩, ?_⟩
  intro j
  have ⟨v, hv, h⟩ := hs j j.isLt j.isLt
  exact ⟨v, he.info hv, h⟩

theorem LocalArena.WF.bvarInfo {i : ExprId} {j : Nat} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.bvar j)) (hd : a.info i = some d) :
    d.loose = j + 1 ∧ InMask j d.looseMask := by
  have ⟨_, _, h⟩ := ha.nodeInfo hn hd
  rw [analyze] at h
  cases d
  cases h
  exact ⟨rfl, .single _⟩

theorem LocalArena.WF.fvarTypeInfo {i t : ExprId} {j : Nat} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.fvar j t)) (hd : a.info i = some d) :
    ∃ v, a.info t = some v ∧ d = { localMask := v.localMask ||| (1 <<< (min j 63).toUInt64) } := by
  have ⟨_, he, h⟩ := ha.nodeInfo hn hd
  rw [analyze] at h
  have ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  have ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨v, he.info hv, congrArg Cell.info (Option.some.inj h).symm⟩

theorem LocalArena.WF.fvarInfo {i t : ExprId} {j : Nat} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.fvar j t)) (hd : a.info i = some d) :
    d.loose = 0 ∧ d.localMask.toNat.testBit (min j 63) := by
  obtain ⟨v, _, rfl⟩ := ha.fvarTypeInfo hn hd
  refine ⟨rfl, ?_⟩
  change (v.localMask ||| ((1 : UInt64) <<< (min j 63).toUInt64)).toNat.testBit (min j 63) = true
  rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]
  exact .inr (testBit_mask j)

theorem LocalArena.WF.binderInfo {i t b : ExprId} {d : Info} (ha : a.WF)
    (hn : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b))
    (hd : a.info i = some d) :
    ∃ u v, a.info t = some u ∧ a.info b = some v ∧ d = u.merge v.under := by
  rcases hn with h | h
  all_goals
    have ⟨_, he, h⟩ := ha.nodeInfo h hd
    rw [analyze] at h
    have ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨u, v, he.info hu, he.info hv, congrArg Cell.info (Option.some.inj h).symm⟩

theorem LocalArena.WF.letInfo {i t v b : ExprId} {d : Info} (ha : a.WF)
    (hn : a.node? i = some (.letE t v b)) (hd : a.info i = some d) :
    ∃ x y z, a.info t = some x ∧ a.info v = some y ∧ a.info b = some z ∧
      d = (x.merge y).merge z.under := by
  have ⟨_, he, h⟩ := ha.nodeInfo hn hd
  rw [analyze] at h
  have ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  have ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
  have ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x, y, z, he.info hx, he.info hy, he.info hz, congrArg Cell.info (Option.some.inj h).symm⟩

theorem LocalArena.WF.projInfo {i x : ExprId} {p j : Nat} {d : Info} (ha : a.WF)
    (hn : a.node? i = some (.proj p j x)) (hd : a.info i = some d) : a.info x = some d := by
  have ⟨_, he, h⟩ := ha.nodeInfo hn hd
  rw [analyze] at h
  have ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  have heq : v = d := congrArg Cell.info (Option.some.inj h)
  exact heq ▸ he.info hv

theorem LocalArena.WF.sortInfo {i : ExprId} {j : LevelId} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.sort j)) (hd : a.info i = some d) :
    ∃ c, a.level? j = some c ∧ c.hasParam = d.param := by
  have ⟨_, he, h⟩ := ha.nodeInfo hn hd
  rw [analyze] at h
  have ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨c, he.levels _ _ hc, congrArg Cell.param (Option.some.inj h)⟩

private theorem LocalArena.levels_param {ls : List LevelId} {p r : Bool}
    (h : ls.foldlM (fun p i => do pure (p || (← a.level? i).hasParam)) p = some r) :
    (p → r) ∧ ∀ i ∈ ls, ∃ c, a.level? i = some c ∧ (c.hasParam → r) := by
  induction ls generalizing p with
  | nil => simp at h; simp [h]
  | cons i ls ih =>
    rw [List.foldlM_cons] at h
    have ⟨_, he, hr⟩ := Option.bind_eq_some_iff.mp h
    have ⟨c, hc, he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    have ⟨hp, hs⟩ := ih hr
    refine ⟨fun h => hp (by simp [h]), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, hc, fun h => hp (by simp [h])⟩
    exact hs _ hj

theorem LocalArena.WF.constLevel {i : ExprId} {p : Nat} {ls : Array LevelId} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.const p ls)) (hd : a.info i = some d)
    (j : Fin ls.size) :
    ∃ c, a.level? ls[j] = some c ∧ (c.hasParam → d.param) := by
  have ⟨b, he, h⟩ := ha.nodeInfo hn hd
  rw [analyze] at h
  have ⟨p, hl, h⟩ := Option.bind_eq_some_iff.mp h
  have heq : p = d.param := congrArg Cell.param (Option.some.inj h)
  rw [heq, ← Array.foldlM_toList] at hl
  have ⟨_, hc, hp⟩ := (levels_param hl).2 ls[j] (Array.mem_toList_iff.mpr (Array.getElem_mem _))
  exact ⟨_, he.levels _ _ hc, hp⟩

theorem LocalArena.WF.constInfo {i : ExprId} {p : Nat} {ls : Array LevelId} {d : Info}
    (ha : a.WF) (hn : a.node? i = some (.const p ls)) (hd : a.info i = some d)
    (hp : d.param = false) (j : Fin ls.size) :
    ∃ c, a.level? ls[j] = some c ∧ c.hasParam = false := by
  have ⟨c, hc, hv⟩ := ha.constLevel hn hd j
  exact ⟨c, hc, by simpa [hp] using hv⟩

theorem LocalArena.WF.levelAnalysis (ha : a.WF) (h : a.level? i = some c) :
    c.node.analyze a.level? = some c :=
  (ha.levelSpec h).2

def LocalArena.DenotesLevels (a : LocalArena) (ℓ : Nat) : Prop :=
  ∀ i c, a.level? i = some c → ∃ l : RawLevel ℓ, LevelId.Denotes a.level? i l

theorem LocalArena.WF.denotesLevels (ha : a.WF) (ℓ : Nat) :
    ∃ ℓ' ≥ ℓ, a.DenotesLevels ℓ' := by
  let bound (i : Fin a.levels.size) :=
    match a.levels[i].node with
    | .param p => p + 1
    | _ => 0
  refine ⟨max ℓ (Finset.univ.sup bound), le_max_left _ _, ?_⟩
  intro i c hi
  induction i using (measure LevelId.idx).wf.induction generalizing c with
  | h i ih =>
    have ⟨hb, h⟩ := ha.levelSpec hi
    generalize hn : c.node = u at h hb
    cases u with
    | zero => exact ⟨_, .zero hi hn⟩
    | param p =>
      have ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hi
      have hle := Finset.le_sup (f := bound) (Finset.mem_univ (⟨i.idx, hlt⟩ : Fin a.levels.size))
      rw [show bound ⟨i.idx, hlt⟩ = p + 1 by simp [bound, he, hn]] at hle
      exact ⟨_, .param ⟨p, hle.trans (le_max_right _ _)⟩ hi hn⟩
    | succ j =>
      have ⟨_, hj, _⟩ := Option.bind_eq_some_iff.mp h
      have ⟨_, hd⟩ := ih j hb _ hj
      exact ⟨_, .succ hi hn hd⟩
    | max j k =>
      have ⟨_, hj, h⟩ := Option.bind_eq_some_iff.mp h
      have ⟨_, hk, _⟩ := Option.bind_eq_some_iff.mp h
      have ⟨_, hd⟩ := ih j hb.1 _ hj
      have ⟨_, he⟩ := ih k hb.2 _ hk
      exact ⟨_, .max hi hn hd he⟩
    | imax j k =>
      have ⟨_, hj, h⟩ := Option.bind_eq_some_iff.mp h
      have ⟨_, hk, _⟩ := Option.bind_eq_some_iff.mp h
      have ⟨_, hd⟩ := ih j hb.1 _ hj
      have ⟨_, he⟩ := ih k hb.2 _ hk
      exact ⟨_, .imax hi hn hd he⟩

private theorem LocalArena.WF.levelAnalysis_of_node {d : LevelCell} {u : LevelNode}
    (ha : a.WF) (hc : a.level? i = some c) (hi : a.level? i = some d) (hn : d.node = u) :
    u.analyze a.level? = some c := by
  rw [← hn, Option.some.inj (hi.symm.trans hc)]
  exact ha.levelAnalysis hc

theorem LevelId.Denotes.instClosed {l : RawLevel ℓ₁} (h : i.Denotes a.level? l) (ha : a.WF)
    (hc : a.level? i = some c) (hp : c.hasParam = false) (σ : Param ℓ₁ → RawLevel ℓ₂) :
    i.Denotes a.level? l{σ} := by
  induction h generalizing c with
  | zero hi hn => exact .zero hi hn
  | param p hi hn =>
    have he := ha.levelAnalysis_of_node hc hi hn
    rw [LevelNode.analyze] at he
    cases he
    cases hp
  | succ hi hn _ ih =>
    have ⟨_, hx, hr⟩ := Option.bind_eq_some_iff.mp (ha.levelAnalysis_of_node hc hi hn)
    cases hr
    exact .succ hi hn (ih hx hp)
  | max hi hn _ _ ih₁ ih₂ | imax hi hn _ _ ih₁ ih₂ =>
    have ⟨_, hx, hxy⟩ := Option.bind_eq_some_iff.mp (ha.levelAnalysis_of_node hc hi hn)
    have ⟨_, hy, hr⟩ := Option.bind_eq_some_iff.mp hxy
    cases hr
    have ⟨hp₁, hp₂⟩ := Bool.or_eq_false_iff.mp hp
    constructor
    · exact hi
    · exact hn
    · exact ih₁ hx hp₁
    exact ih₂ hy hp₂

theorem LevelId.Denotes.flags {l : RawLevel ℓ} (h : i.Denotes a.level? l) (ha : a.WF)
    (hc : a.level? i = some c) :
    (c.alwaysZero ↔ l.eval (fun _ => 1) = 0) ∧ (c.isNotZero ↔ l.eval (fun _ => 0) ≠ 0) := by
  induction h generalizing c with
  | zero hi hn | param _ hi hn =>
    have he := ha.levelAnalysis_of_node hc hi hn
    rw [LevelNode.analyze] at he
    cases he
    simp
  | succ hi hn _ _ =>
    have ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp (ha.levelAnalysis_of_node hc hi hn)
    cases hr
    simp
  | max hi hn _ _ ih₁ ih₂ | imax hi hn _ _ ih₁ ih₂ =>
    have ⟨_, hx, hxy⟩ := Option.bind_eq_some_iff.mp (ha.levelAnalysis_of_node hc hi hn)
    have ⟨_, hy, hr⟩ := Option.bind_eq_some_iff.mp hxy
    cases hr
    have ⟨hz₁, hn₁⟩ := ih₁ hx
    have ⟨hz₂, hn₂⟩ := ih₂ hy
    simp [*, imp_iff_not_or]

variable {a : LocalArena} {i : ExprId}

theorem LocalArena.info_of_node {n : ExprNode} (hn : a.node? i = some n) :
    ∃ u, a.info i = some u := by
  have ⟨c, hc, _⟩ := Option.map_eq_some_iff.mp hn
  exact ⟨c.info, by simp [info, hc]⟩

variable {n : Nat}

def ExprId.Scoped (a : LocalArena) (n : Nat) (i : ExprId) : Prop :=
  ∃ u, a.info i = some u ∧ u.loose ≤ n

theorem ExprId.Scoped.loose {i : ExprId} {u : Info}
    (h : Scoped a n i) (hu : a.info i = some u) : u.loose ≤ n := by
  have ⟨_, hu', h⟩ := h
  cases Option.some.inj (hu'.symm.trans hu)
  exact h

theorem ExprId.Scoped.of_app {i f : ExprId} {xs : Array ExprId} (h : Scoped a n i)
    (ha : a.WF) (hi : a.node? i = some (.app f xs)) :
    Scoped a n f ∧ ∀ x ∈ xs, Scoped a n x := by
  have ⟨_, hu, hl⟩ := h
  have ⟨⟨v, hv, hs⟩, hx⟩ := ha.appInfo hi hu
  refine ⟨⟨v, hv, hs.loose.trans hl⟩, ?_⟩
  intro x h
  have ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp h
  subst x
  have ⟨w, hw, hs⟩ := hx ⟨j, hj⟩
  exact ⟨w, hw, hs.loose.trans hl⟩

theorem ExprId.Scoped.app {i f : ExprId} {xs : Array ExprId} (ha : a.WF)
    (hi : a.node? i = some (.app f xs)) (hf : Scoped a n f) (hx : ∀ x ∈ xs, Scoped a n x) :
    Scoped a n i := by
  have ⟨u, hu⟩ := LocalArena.info_of_node hi
  have ⟨_, he, h⟩ := ha.nodeInfo hi hu
  have ⟨c, hc, ht⟩ := LocalArena.analyze_app h
  refine ⟨u, hu, LocalArena.analyzeArgs_loose ht ?_ ?_⟩
  · exact hf.loose (u := c.info) (Option.map_eq_some_iff.mpr ⟨c, he.nodes _ _ hc, rfl⟩)
  intro j v hv
  exact (hx _ (Array.getElem_mem _)).loose (u := v.info)
    (Option.map_eq_some_iff.mpr ⟨v, he.nodes _ _ hv, rfl⟩)

theorem ExprId.Scoped.of_apps {r f : ExprId} {xs : Array ExprId} {v : ExprNode}
    (h : Scoped a n r) (ha : a.WF) (hn : a.node? f = some v)
    (hr : a.node? r = some (v.apps f xs)) : Scoped a n f ∧ ∀ x ∈ xs, Scoped a n x := by
  cases v
  case app g ys =>
    have ⟨hg, hx⟩ := h.of_app ha hr
    exact ⟨.app ha hn hg (fun x h => hx x (Array.mem_append.mpr (.inl h))),
      fun x h => hx x (Array.mem_append.mpr (.inr h))⟩
  all_goals exact h.of_app ha hr

theorem ExprId.Scoped.binder_iff {t b : ExprId} (ha : a.WF)
    (hn : a.node? i = some (.lam t b) ∨ a.node? i = some (.forallE t b)) :
    Scoped a n i ↔ Scoped a n t ∧ Scoped a (n + 1) b := by
  have ⟨_, hu⟩ := hn.elim LocalArena.info_of_node LocalArena.info_of_node
  obtain ⟨_, _, ht, hb, rfl⟩ := ha.binderInfo hn hu
  simp [Scoped, hu, ht, hb, Info.merge, Info.under, Nat.sub_le_iff_le_add]

theorem ExprId.Scoped.letE_iff {t x b : ExprId} (ha : a.WF)
    (hn : a.node? i = some (.letE t x b)) :
    Scoped a n i ↔ Scoped a n t ∧ Scoped a n x ∧ Scoped a (n + 1) b := by
  have ⟨_, hu⟩ := LocalArena.info_of_node hn
  obtain ⟨_, _, _, ht, hx, hb, rfl⟩ := ha.letInfo hn hu
  simp [Scoped, hu, ht, hx, hb, Info.merge, Info.under, Nat.sub_le_iff_le_add]

theorem ExprId.Scoped.of_le {m : Nat} (h : Scoped a n i) (hn : n ≤ m) : Scoped a m i := by
  have ⟨_, hu, hl⟩ := h
  exact ⟨_, hu, hl.trans hn⟩

theorem ExprId.Scoped.proj_iff {p j : Nat} {x : ExprId} (ha : a.WF)
    (hn : a.node? i = some (.proj p j x)) : Scoped a n i ↔ Scoped a n x := by
  have ⟨_, hu⟩ := LocalArena.info_of_node hn
  simp [Scoped, hu, ha.projInfo hn hu]

theorem ExprId.Scoped.closed {v : ExprNode} (ha : a.WF) (hn : a.node? i = some v)
    (h : v matches .sort .. | .const .. | .natLit .. | .strLit .. | .byteArrayLit ..) :
    Scoped a n i := by
  have ⟨u, hu⟩ := LocalArena.info_of_node hn
  have ⟨_, _, hb⟩ := ha.nodeInfo hn hu
  refine ⟨_, hu, ?_⟩
  cases v <;> cases h
  all_goals rw [LocalArena.analyze] at hb
  case sort | const =>
    have ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hb
    cases u
    cases he
    exact Nat.zero_le _
  all_goals
    cases u
    cases hb
    exact Nat.zero_le _

end Metalean.Checker.Fast
