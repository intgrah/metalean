/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Level.Quot
public import Metalean.Checker.Export.Source
public import Std.Data.HashMap

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

structure LevelId where
  idx : Nat
deriving DecidableEq, Hashable, Inhabited, Repr

inductive LevelNode where
  | zero
  | succ (l : LevelId)
  | max (l₁ l₂ : LevelId)
  | imax (l₁ l₂ : LevelId)
  | param (p : Nat)
deriving DecidableEq, Hashable, Inhabited, Repr

structure LevelCell where
  node : LevelNode
  hasParam : Bool
  alwaysZero : Bool
  isNotZero : Bool

def LevelNode.analyze (get : LevelId → Option LevelCell) : LevelNode → Option LevelCell
  | .zero => some ⟨.zero, false, true, false⟩
  | .param p => some ⟨.param p, true, false, false⟩
  | .succ i => do return ⟨.succ i, (← get i).hasParam, false, true⟩
  | .max i j => do
    let a ← get i
    let b ← get j
    return ⟨.max i j, a.hasParam || b.hasParam, a.alwaysZero && b.alwaysZero,
      a.isNotZero || b.isNotZero⟩
  | .imax i j => do
    let a ← get i
    let b ← get j
    return ⟨.imax i j, a.hasParam || b.hasParam, b.alwaysZero, b.isNotZero⟩

judgement LevelId.Denotes (get : LevelId → Option LevelCell) {ℓ : Nat} :
    LevelId → RawLevel ℓ → Prop where

  get i = some c
  c.node = .zero
  ──────────────────── zero {i c}
  LevelId.Denotes get i .zero

  get i = some c
  c.node = .param p
  ──────────────────── param {i c} (p : Fin ℓ)
  LevelId.Denotes get i (.param p)

  get i = some c
  c.node = .succ j
  LevelId.Denotes get j l
  ──────────────────── succ {i c j l}
  LevelId.Denotes get i (.succ l)

  get i = some c
  c.node = .max j k
  LevelId.Denotes get j l₁
  LevelId.Denotes get k l₂
  ──────────────────── max {i c j k l₁ l₂}
  LevelId.Denotes get i (.max l₁ l₂)

  get i = some c
  c.node = .imax j k
  LevelId.Denotes get j l₁
  LevelId.Denotes get k l₂
  ──────────────────── imax {i c j k l₁ l₂}
  LevelId.Denotes get i (.imax l₁ l₂)

theorem LevelId.Denotes.unique {get : LevelId → Option LevelCell} {ℓ : Nat} {i : LevelId}
    {l₁ l₂ : RawLevel ℓ} (h₁ : Denotes get i l₁) (h₂ : Denotes get i l₂) :
    l₁ = l₂ := by
  induction h₁ generalizing l₂ <;> cases h₂ <;> grind

theorem LevelId.Denotes.castLE {get : LevelId → Option LevelCell} {ℓ₁ ℓ₂ : Nat} {i : LevelId}
    {u : RawLevel ℓ₁} (h : Denotes get i u) (hl : ℓ₁ ≤ ℓ₂) :
    Denotes get i u{RawLevel.param ∘ Fin.castLE hl} := by
  induction h with
  | zero hi hn => exact .zero hi hn
  | param p hi hn => exact .param (p.castLE hl) hi hn
  | succ hi hn _ ih => exact .succ hi hn ih
  | max hi hn _ _ ih₁ ih₂ => exact .max hi hn ih₁ ih₂
  | imax hi hn _ _ ih₁ ih₂ => exact .imax hi hn ih₁ ih₂

structure ExprId where
  idx : Nat
deriving DecidableEq, Hashable, Inhabited, Repr

inductive ExprNode where
  | bvar (i : Nat)
  | fvar (i : Nat) (t : ExprId)
  | sort (l : LevelId)
  | const (pos : Nat) (ls : Array LevelId)
  | app (f : ExprId) (args : Array ExprId)
  | lam (t b : ExprId)
  | forallE (t b : ExprId)
  | letE (t v b : ExprId)
  | proj (pos idx : Nat) (e : ExprId)
  | natLit (n : Nat)
  | strLit (s : String)
  | byteArrayLit (bs : ByteArray)
deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Inhabited

@[inline] def ExprNode.apps (f : ExprId) (xs : Array ExprId) : ExprNode → ExprNode
  | .app g ys => .app g (ys ++ xs)
  | _ => .app f xs

@[inline] def ExprNode.mix (h : UInt64) (i : Nat) : UInt64 :=
  (h * 0xc2b2ae3d27d4eb4f ^^^ i.toUInt64) * 0x9e3779b97f4a7c15

def ExprNode.digest : ExprNode → UInt64
  | .bvar i => mix 1 i
  | .fvar i t => mix (mix 2 i) t.idx
  | .sort i => mix 3 i.idx
  | .const p ls => ls.foldl (fun h l => mix h l.idx) (mix 4 p)
  | .app f xs => xs.foldl (fun h a => mix h a.idx) (mix 5 f.idx)
  | .lam t b => mix (mix 6 t.idx) b.idx
  | .forallE t b => mix (mix 7 t.idx) b.idx
  | .letE t v b => mix (mix (mix 8 t.idx) v.idx) b.idx
  | .proj p i e => mix (mix (mix 9 p) i) e.idx
  | .natLit n => mixHash 10 (hash n)
  | .strLit s => mixHash 11 (hash s)
  | .byteArrayLit bs => mixHash 12 (hash bs)

instance : Hashable ExprNode := ⟨ExprNode.digest⟩

def InMask (i : Nat) (m : UInt64) : Prop :=
  (i < 63 ∧ m.toNat.testBit i) ∨ m.toNat.testBit 63

theorem testBit_mask (i : Nat) :
    ((1 : UInt64) <<< (min i 63).toUInt64).toNat.testBit (min i 63) := by
  rw [UInt64.toNat_shiftLeft, Nat.toUInt64, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show min i 63 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show min i 63 < 64 by omega), Nat.testBit_mod_two_pow]
  simp [show min i 63 < 64 by omega]

namespace InMask

variable {i : Nat} {m m₁ m₂ : UInt64}

theorem high (h : m.toNat.testBit 63) : m >>> 63 ≠ 0 := by
  intro he
  have hh : (m >>> 63).toNat.testBit 0 := by
    rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
    exact h
  simp [he] at hh

theorem left (h : InMask i m₁) : InMask i (m₁ ||| m₂) := by
  simp only [InMask, UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]
  rcases h with (⟨hi, h⟩ | h)
  · exact .inl ⟨hi, .inl h⟩
  exact .inr (.inl h)

theorem right (h : InMask i m₂) : InMask i (m₁ ||| m₂) := by
  rw [UInt64.or_comm]
  exact h.left

theorem under (h : InMask (i + 1) m) : InMask i (maskUnder m) := by
  rcases h with (⟨hi, h⟩ | h)
  · apply left
    refine .inl ⟨by omega, ?_⟩
    rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
    change m.toNat.testBit (1 + i) = true
    rwa [Nat.add_comm]
  apply right
  right
  rw [UInt64.toNat_and, Nat.testBit_and, h]
  decide

theorem single (i : Nat) : InMask i (1 <<< (min i 63).toUInt64) := by
  have h := testBit_mask i
  by_cases hi : i < 63
  · rw [Nat.min_eq_left hi.le] at h ⊢
    exact .inl ⟨hi, h⟩
  rw [Nat.min_eq_right (show 63 ≤ i by omega)] at h ⊢
  exact .inr h

theorem of_or (h : InMask i (m₁ ||| m₂)) :
    InMask i m₁ ∨ InMask i m₂ := by
  simp only [InMask, UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with (⟨hi, h | h⟩ | h | h)
  · exact .inl (.inl ⟨hi, h⟩)
  · exact .inr (.inl ⟨hi, h⟩)
  · exact .inl (.inr h)
  exact .inr (.inr h)

theorem of_under (h : InMask i (maskUnder m)) : InMask (i + 1) m := by
  rcases h.of_or with h | h
  · rw [InMask, UInt64.toNat_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at h
    change (i < 63 ∧ m.toNat.testBit (1 + i)) ∨ m.toNat.testBit 64 at h
    rw [Nat.testBit_lt_two_pow m.toNat_lt] at h
    have ⟨hi, he⟩ := h.resolve_right (by decide)
    rw [Nat.add_comm] at he
    by_cases hk : i + 1 < 63
    · exact .inl ⟨hk, he⟩
    exact .inr (by rwa [show i + 1 = 63 by omega] at he)
  rw [InMask, UInt64.toNat_and, Nat.testBit_and, Nat.testBit_and] at h
  rcases h with ⟨hi, h⟩ | h
  · have := (Bool.and_eq_true _ _ |>.mp h).2
    change (2 ^ 63 : Nat).testBit i = true at this
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at this
    exact (hi.ne this.symm).elim
  exact .inr ((Bool.and_eq_true _ _).mp h).1

end InMask

structure Info where
  loose : Nat := 0
  localMask : UInt64 := 0
  param : Bool := false
  looseMask : UInt64 := 0
deriving Inhabited

@[inline] def Info.merge (a b : Info) : Info :=
  ⟨max a.loose b.loose, a.localMask ||| b.localMask, a.param || b.param,
    a.looseMask ||| b.looseMask⟩

@[inline] def Info.under (a : Info) : Info :=
  { a with loose := a.loose - 1, looseMask := maskUnder a.looseMask }

namespace Info

structure Subset (d₁ d₂ : Info) : Prop where
  loose : d₁.loose ≤ d₂.loose
  looseMask : ∀ i, InMask i d₁.looseMask → InMask i d₂.looseMask
  localMask : ∀ i, d₁.localMask.toNat.testBit i → d₂.localMask.toNat.testBit i
  param : d₁.param → d₂.param

namespace Subset

theorem refl (d : Info) : d.Subset d := ⟨Nat.le_refl _, fun _ => id, fun _ => id, id⟩

theorem trans {d₁ d₂ d₃ : Info} (h₁ : d₁.Subset d₂) (h₂ : d₂.Subset d₃) : d₁.Subset d₃ :=
  ⟨Nat.le_trans h₁.loose h₂.loose, fun i h => h₂.looseMask i (h₁.looseMask i h),
    fun i h => h₂.localMask i (h₁.localMask i h), fun h => h₂.param (h₁.param h)⟩

theorem left (d₁ d₂ : Info) : d₁.Subset (d₁.merge d₂) := by
  refine ⟨Nat.le_max_left _ _, fun i h => h.left, ?_, ?_⟩
  · intro i h
    simp [merge, h]
  intro h
  simp [merge, h]

theorem right (d₁ d₂ : Info) : d₂.Subset (d₁.merge d₂) := by
  refine ⟨Nat.le_max_right _ _, fun i h => h.right, ?_, ?_⟩
  · intro i h
    simp [merge, h]
  intro h
  simp [merge, h]

end Subset

def Bounded (u : Info) (n : Nat) : Prop :=
  ∀ j, InMask j u.looseMask → j < u.loose → j < n

theorem Bounded.subset {u v : Info} {n : Nat} (h : Bounded u n) (hs : v.Subset u) :
    Bounded v n :=
  fun j hj hl => h j (hs.looseMask j hj) (hl.trans_le hs.loose)

theorem Bounded.under {u : Info} {n : Nat} (h : Bounded u.under n) : Bounded u (n + 1) := by
  intro j hj hl
  cases j with
  | zero => omega
  | succ j =>
    apply Nat.succ_lt_succ
    exact h j hj.under (by simp only [Info.under]; omega)

end Info

structure Cell where
  node : ExprNode
  loose : Nat
  localMask : UInt64
  param : Bool
  looseMask : UInt64
deriving Inhabited

@[inline] def Cell.ofInfo (node : ExprNode) (a : Info) : Cell :=
  ⟨node, a.loose, a.localMask, a.param, a.looseMask⟩

@[inline] def Cell.info (c : Cell) : Info :=
  ⟨c.loose, c.localMask, c.param, c.looseMask⟩

structure LocalArena where
  nodes : Array Cell := #[]
  index : Array Nat := Array.replicate 131072 0
  levels : Array LevelCell := #[]
  levelIndex : Std.HashMap LevelNode LevelId := ∅

namespace LocalArena

@[inline] def get? (a : LocalArena) (e : ExprId) : Option Cell :=
  a.nodes[e.idx]?

def node? (a : LocalArena) (i : ExprId) : Option ExprNode :=
  (a.get? i).map Cell.node

@[inline] def level? (a : LocalArena) (u : LevelId) : Option LevelCell :=
  a.levels[u.idx]?

@[inline] def level (u : LevelNode) (a : LocalArena) : Option (LevelId × LocalArena) := do
  if let some i := a.levelIndex[u]? then return (i, a)
  let c ← u.analyze a.level?
  let i : LevelId := ⟨a.levels.size⟩
  return (i, { a with levels := a.levels.push c, levelIndex := a.levelIndex.insert u i })

@[inline] def info (a : LocalArena) (e : ExprId) : Option Info :=
  (a.get? e).map Cell.info

def analyzeArgs (a : @& LocalArena) (n : ExprNode) (xs : @& Array ExprId)
    (loose : Nat) (localMask : UInt64) (param : Bool) (looseMask : UInt64) : Nat → Option Cell
  | 0 => some ⟨n, loose, localMask, param, looseMask⟩
  | k + 1 => do
    let x ← xs[k]?
    let d ← a.get? x
    a.analyzeArgs n xs (max loose d.loose) (localMask ||| d.localMask) (param || d.param)
      (looseMask ||| d.looseMask) k

@[inline] def analyzeArgsImpl (a : @& LocalArena) (n : ExprNode) (xs : @& Array ExprId)
    (loose : Nat) (localMask : UInt64) (param : Bool) (looseMask : UInt64) (k : Nat) :
    Option Cell :=
  if hk : k.toUSize.toNat = k ∧ k ≤ xs.size then
    go loose localMask param looseMask k.toUSize (hk.1.le.trans hk.2)
  else a.analyzeArgs n xs loose localMask param looseMask k
where
  go (l : Nat) (m : UInt64) (p : Bool) (u : UInt64) (i : USize) (hi : i.toNat ≤ xs.size) :
      Option Cell :=
    if h : 1 ≤ i then do
      have hl := USize.lt_iff_toNat_lt.mp (USize.sub_lt USize.zero_lt_one h)
      let d ← a.get? (xs.uget (i - 1) (hl.trans_le hi))
      go (max l d.loose) (m ||| d.localMask) (p || d.param) (u ||| d.looseMask)
        (i - 1) (hl.le.trans hi)
    else some ⟨n, l, m, p, u⟩
  termination_by i.toNat
  decreasing_by exact hl

@[csimp] theorem analyzeArgs_eq : @analyzeArgs = @analyzeArgsImpl := by
  funext a n xs loose localMask param looseMask k
  have ha (i : USize) (hi : i.toNat ≤ xs.size) (l : Nat) (m : UInt64) (p : Bool) (u : UInt64) :
      a.analyzeArgs n xs l m p u i.toNat = analyzeArgsImpl.go a n xs l m p u i hi := by
    induction i using (measure USize.toNat).wf.induction generalizing l m p u with
    | h i ih =>
      rw [analyzeArgsImpl.go]
      split
      next h =>
        have hl := USize.lt_iff_toNat_lt.mp (USize.sub_lt USize.zero_lt_one h)
        have he : i.toNat = (i - 1).toNat + 1 := by
          rw [USize.toNat_sub_of_le _ _ h, USize.toNat_one]
          omega
        conv => lhs; rw [he, analyzeArgs, Array.getElem?_eq_getElem (hl.trans_le hi)]
        exact congrArg (Option.bind (a.get? (xs.uget (i - 1) (hl.trans_le hi))))
          (funext fun d => ih _ hl _ _ _ _ _)
      next h =>
        rw [USize.le_iff_toNat_le, USize.toNat_one] at h
        rw [show i.toNat = 0 by omega, analyzeArgs]
  unfold analyzeArgsImpl
  split
  next h =>
    conv => lhs; rw [← h.1]
    exact ha _ _ _ _ _ _
  rfl

@[inline] def analyze (a : LocalArena) : ExprNode → Option Cell
  | n@(.bvar i) => some (.ofInfo n { loose := i + 1, looseMask := 1 <<< (min i 63).toUInt64 })
  | n@(.fvar i t) => do
    let d ← a.info t
    guard (d.loose == 0)
    return .ofInfo n { localMask := d.localMask ||| ((1 : UInt64) <<< (min i 63).toUInt64) }
  | n@(.sort i) => do return .ofInfo n { param := (← a.level? i).hasParam }
  | n@(.const _ us) => do
    let param ← us.foldlM (fun p i => do pure (p || (← a.level? i).hasParam)) false
    return .ofInfo n { param }
  | n@(.app fn args) => do
    let f ← a.get? fn
    guard (!args.isEmpty && !(f.node matches .app ..))
    a.analyzeArgs n args f.loose f.localMask f.param f.looseMask args.size
  | n@(.lam t b) | n@(.forallE t b) => do
    return .ofInfo n ((← a.info t).merge (← a.info b).under)
  | n@(.letE t v b) => do
    return .ofInfo n (((← a.info t).merge (← a.info v)).merge (← a.info b).under)
  | n@(.proj _ _ e) => do return .ofInfo n (← a.info e)
  | n@(.natLit _) | n@(.strLit _) | n@(.byteArrayLit _) => some (.ofInfo n {})

@[inline] def bucket (h : UInt64) (size : Nat) : Nat :=
  ((h >>> 32) &&& (size - 1).toUInt64).toNat

@[inline] def slot (i : Nat) (h : UInt64) : Nat :=
  (i <<< 17) ||| (65536 ||| (h &&& 65535)).toNat

inductive Slot (a : LocalArena) (n : ExprNode) where
  | hit (e : ExprId) (h : a.node? e = some n)
  | free (i : Fin a.index.size)
  | invalid

@[inline] def probe (a : LocalArena) (n : ExprNode) (h : UInt64) (i : Nat)
    (next : Nat → Slot a n) : Slot a n := Id.run do
  if hi : i < a.index.size then
    let j := a.index[i]
    if j == 0 then return .free ⟨i, hi⟩
    if (j.toUInt64 ^^^ h) &&& 65535 == 0 then
      let e : ExprId := ⟨j >>> 17⟩
      let some ⟨c, hc⟩ := (a.get? e).attach | return .invalid
      if hn : c.node == n then
        return .hit e (by simp [node?, hc, eq_of_beq hn])
    return next ((i + 1) &&& (a.index.size - 1))
  else return .invalid

@[inline] def find (a : LocalArena) (n : ExprNode) (h : UInt64) (i : Nat) : Slot a n :=
  a.probe n h i fun j => go j (a.index.size - 1)
where
  go (i : Nat) : Nat → Slot a n
    | 0 => .invalid
    | k + 1 => a.probe n h i fun j => go j k

def vacancy (index : Array Nat) (i : Nat) : Nat → Nat
  | 0 => index.size
  | k + 1 =>
    if hi : i < index.size then
      if index[i] == 0 then i else vacancy index ((i + 1) &&& (index.size - 1)) k
    else index.size

def grow (nodes : Array Cell) (size : Nat) : Option (Array Nat) := do
  let mut index := Array.replicate size 0
  for c in nodes, j in [:nodes.size] do
    let digest := c.node.digest
    let i := vacancy index (bucket digest size) size
    if h : i < index.size then index := index.set i (slot j digest)
    else failure
  return index

@[noinline] def append (a : LocalArena) (i : Fin a.index.size) (e : ExprId) (c : Cell)
    (h : UInt64) : LocalArena :=
  let j := slot e.idx h
  { a with nodes := a.nodes.push c, index := a.index.set i j }

@[inline] def intern (n : ExprNode) (a : LocalArena) : Option (ExprId × LocalArena) := do
  let h := n.digest
  match a.find n h (bucket h a.index.size) with
  | .invalid => none
  | .hit e _ => return (e, a)
  | .free i =>
    let c ← a.analyze n
    let e : ExprId := ⟨a.nodes.size⟩
    let mask := a.index.size - 1
    let a := a.append i e c h
    if e.idx ≥ mask - (mask >>> 2) then
      return (e, { a with index := ← grow a.nodes (a.index.size * 2) })
    return (e, a)

end LocalArena

end Metalean.Checker.Fast
