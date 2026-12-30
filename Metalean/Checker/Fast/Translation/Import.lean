/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Translation.Constant
public import Metalean.Checker.Acceleration.Nat.Limit

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.Fast

open Export (ExprRef)
open Std.WP

set_option experimental.vcgen true

section

variable (F : @& FEnv) (lps : @& List Lean.Name) (ls : @& Array LevelId)

variable {ζ : Sigs} {D : Interpretation ζ}

variable (args : @& FCtx)

def remember (d : Nat) (e : ExprRef) (i : Nat) (v : ExprId) (mask : UInt64)
    (param : Bool) : CheckM {r : Import // r ≠ .empty} := fun s => Id.run do
  let inputs := if mask == 0 then #[] else args
  let lps := if param then lps else []
  let ls := if param then ls else #[]
  let r := Import.entry e lps ls d inputs v mask param
  if h : i < s.imports.size then
    return .ok ⟨r, by simp [r]⟩ { s with imports := s.imports.set i r }
  return .error () .empty

def rememberNode (d : Nat) (e : ExprRef) (i : Nat) (n : ExprNode) (mask : UInt64)
    (param : Bool) : CheckM {r : Import // r ≠ .empty} :=
  internWith n (remember lps ls args d e i · mask param)

@[inline] def Import.matchesLevels (params : List Lean.Name) (levels : Array LevelId) : Bool :=
  withPtrEq params lps (fun _ => params == lps) (fun h => by simp [h]) &&
    withPtrEq levels ls (fun _ => levels == ls) (fun h => by simp [h])

@[inline] def FCtx.resolve (G : @& FCtx) (d j : Nat) : Nat ⊕ ExprId :=
  if j < d then .inl j else
    match G.bound (j - d) with
    | none => .inl j
    | some x => .inr x

def FCtx.matchesDepths (G₁ G₂ : @& FCtx) (d₁ d₂ : @& Nat) (m : UInt64) : Bool :=
  let k := min (min d₁ d₂) 63
  let used := m >>> k.toUInt64
  m >>> 63 == 0 && (used == 0 || go k used)
where
  go (k : Nat) (bits : UInt64) : Bool :=
    if h : bits = 0 then true
    else
      let j := k + bits.trailingZeros
      G₁.resolve d₁ j == G₂.resolve d₂ j && go k (bits &&& (bits - 1))
  termination_by bits.toNat
  decreasing_by exact and_sub_one_lt h

@[noinline] def Import.matchesInputs (d : @& Nat) : (r : @& Import) → Bool
  | .empty => false
  | .entry _ params levels depth inputs _ mask param =>
    (!param || Import.matchesLevels lps ls params levels) &&
      (mask == 0 || (inputs.isEmpty && args.isEmpty) ||
        (if depth == d then FCtx.matchesMask args inputs d mask
          else FCtx.matchesDepths args inputs d depth mask))

@[inline] def Import.salt (ls : @& Array LevelId) : UInt64 :=
  if h : 0 < ls.size then
    ((ls[0].idx.toUInt64 + 1) * 2654435769) ^^^ (ls[ls.size - 1].idx.toUInt64 * 2246822519)
  else 0

section

variable (salt : UInt64)

@[inline] def Import.index (imports : @& Array Import) (e : ExprRef) : Nat :=
  ((e.idx.toUInt64 ^^^ salt) &&& (imports.size.toUInt64 - 1)).toNat

@[inline] def readExpr {α : Type} (d : Nat) (e : ExprRef)
    (load : Nat → CheckM {r : Import // r ≠ .empty})
    (k : ExprId → UInt64 → Bool → CheckM α) : CheckM α := do
  if !args.isEmpty then
    if let some j := F.source.packedBVar? e then
      if j ≥ d then
        return ← k (← args.bound (j - d)) (1 <<< (min j 63).toUInt64) false
  let i := Import.index salt (← get).imports e
  if let some r@(.entry x _ _ _ _ v mask param) := (← get).imports[i]? then
    if x == e && Import.matchesInputs lps ls args d r then return ← k v mask param
  let ⟨v, mask, param⟩ := Import.result (← load i)
  k v mask param

def appArity (n : Nat) (e : ExprRef) : Nat :=
  match h : F.source.packedApp? e with
  | some (f, _) => appArity (n + 1) f
  | none => n
termination_by e.idx
decreasing_by exact (Export.Source.below (Export.Source.get?_of_packedApp? h)).1

theorem appArity_succ (n : Nat) (e : ExprRef) :
    appArity F (n + 1) e = appArity F n e + 1 := by
  induction e using (measure ExprRef.idx).wf.induction generalizing n with
  | h e ih =>
    conv_lhs => rw [appArity]
    conv_rhs => rw [appArity]
    split
    · next f a h =>
      exact ih f (Export.Source.below (Export.Source.get?_of_packedApp? h)).1 _
    rfl

theorem appArity_app {e f a : ExprRef} (h : F.source.packedApp? e = some (f, a)) :
    appArity F 0 e = appArity F 0 f + 1 := by
  rw [appArity]
  split
  · next g b hg =>
    cases hg.symm.trans h
    exact appArity_succ F 0 _
  grind

mutual

def translateNode (d : @& Nat) (e : @& ExprRef) (i : @& Nat) :
    CheckM {r : Import // r ≠ .empty} := do
  let save := remember lps ls args d e i
  match _hn : F.source.get? e with
  | none => failure
  | some (.bvar j) =>
    let v ← if !args.isEmpty && j ≥ d then args.bound (j - d) else intern (.bvar j)
    save v (1 <<< (min j 63).toUInt64) false
  | some (.sort l) => save (← intern (.sort (← translateLevel lps ls l))) 0 (hasLevelParam l)
  | some (.const name us) => save (← translateConst F lps ls name us) 0 (us.any hasLevelParam)
  | some (.app f a) =>
    readExpr F lps ls args salt d a (translateNode d a) fun x mask param =>
      let n := appArity F 0 f
      translateApp d e i (Array.replicate (n + 1) x) n mask param f rfl (by simp)
  | some (.lam t b) =>
    readExpr F lps ls args salt d t (translateNode d t) fun u m₁ p₁ =>
      readExpr F lps ls args salt (d + 1) b (translateNode (d + 1) b) fun v m₂ p₂ => do
        rememberNode lps ls args d e i (.lam u v) (m₁ ||| maskUnder m₂) (p₁ || p₂)
  | some (.forallE t b) =>
    readExpr F lps ls args salt d t (translateNode d t) fun u m₁ p₁ =>
      readExpr F lps ls args salt (d + 1) b (translateNode (d + 1) b) fun v m₂ p₂ => do
        rememberNode lps ls args d e i (.forallE u v) (m₁ ||| maskUnder m₂) (p₁ || p₂)
  | some (.letE t v b) =>
    readExpr F lps ls args salt d t (translateNode d t) fun u m₁ p₁ =>
      readExpr F lps ls args salt d v (translateNode d v) fun x m₂ p₂ =>
        readExpr F lps ls args salt (d + 1) b (translateNode (d + 1) b) fun r m₃ p₃ => do
          rememberNode lps ls args d e i (.letE u x r) (m₁ ||| m₂ ||| maskUnder m₃) (p₁ || p₂ || p₃)
  | some (.proj name j x) =>
    readExpr F lps ls args salt d x (translateNode d x) fun a mask param => do
      rememberNode lps ls args d e i (.proj (← F.lookup name) j a) mask param
  | some (.natLit k) =>
    Acceleration.Nat.Limit.check k
    save (← intern (.natLit k)) 0 false
  | some (.stringLit s) => save (← intern (.strLit s)) 0 false
  | some (.byteArrayLit bs) => save (← intern (.byteArrayLit bs)) 0 false
  | some (.mdata x) => readExpr F lps ls args salt d x (translateNode d x) save
termination_by (e.idx, 0)
decreasing_by
  all_goals
    have hb := Export.Source.below _hn
    simp only [Export.ExprNode.Below] at hb
    apply Prod.Lex.left
    omega

def translateApp (d : Nat) (app : ExprRef) (i : Nat) (xs : Array ExprId) (k : Nat)
    (mask : UInt64) (param : Bool) (e : ExprRef) (hk : k = appArity F 0 e)
    (hxs : k < xs.size) : CheckM {r : Import // r ≠ .empty} := do
  match _hn : F.source.packedApp? e with
  | some (f, a) =>
    have hk' := hk.trans (appArity_app F _hn)
    readExpr F lps ls args salt d a (translateNode d a) fun x m p =>
      translateApp d app i (xs.set (k - 1) x (by omega)) (k - 1) (mask ||| m) (param || p) f
        (by omega) (by simp; omega)
  | none =>
    readExpr F lps ls args salt d e (translateNode d e) fun x m p => do
      rememberNode lps ls args d app i ((← node x).apps x xs) (mask ||| m) (param || p)
termination_by (e.idx, 1)
decreasing_by
  · exact Prod.Lex.left _ _ (Export.Source.below (Export.Source.get?_of_packedApp? _hn)).2
  · exact Prod.Lex.left _ _ (Export.Source.below (Export.Source.get?_of_packedApp? _hn)).1
  · exact Prod.Lex.right _ (by decide)

end

end

@[inline] def translate {α : Type} (d : Nat) (e : ExprRef)
    (k : ExprId → UInt64 → Bool → CheckM α) : CheckM α :=
  let salt := Import.salt ls
  readExpr F lps ls args salt d e (translateNode F lps ls args salt d e) k

def translateClosed (e : ExprRef) : CheckM ExprId :=
  translate F lps ls args 0 e fun v _ _ => do
    guard ((← info v).loose == 0)
    return v

end

variable {G G₁ G₂ : FCtx} {d d₁ d₂ : Nat} {m m₁ m₂ : UInt64}

theorem FCtx.resolve_succ (G : FCtx) (d j : Nat) :
    G.resolve (d + 1) (j + 1) = Sum.map Nat.succ id (G.resolve d j) := by
  simp only [resolve, Nat.succ_lt_succ_iff, Nat.add_sub_add_right]
  split
  · rfl
  split <;> rfl

def Translation.Maps {ζ : Sigs} {ℓ n k : Nat} (a : LocalArena) (D : Interpretation ζ)
    (ρ : Nat → Option Nat) (q : Nat) (G : FCtx) (d : Nat) (m : UInt64)
    (τ : Metalean.Subst ζ ℓ n k) : Prop :=
  ∀ j, InMask j m → ∀ x : Fin n, x.val + j + 1 = n → Subst.Image a D ρ q (G.resolve d j) (τ x)

variable {ζ : Sigs} {a a₁ a₂ : LocalArena} {D : Interpretation ζ} {ρ : Nat → Option Nat}
  {ℓ n k q : Nat} {τ : Metalean.Subst ζ ℓ n k}

theorem Translation.Maps.of_resolve (h : Maps a D ρ q G₁ d₁ m₁ τ)
    (hm : ∀ j, InMask j m₂ → InMask j m₁)
    (he : ∀ j, InMask j m₂ → G₁.resolve d₁ j = G₂.resolve d₂ j) :
    Maps a D ρ q G₂ d₂ m₂ τ := by
  intro j hj x hx
  rw [← he j hj]
  exact h j (hm j hj) x hx

theorem Translation.Maps.mono (h : Maps a D ρ q G d m₁ τ)
    (hm : ∀ j, InMask j m₂ → InMask j m₁) : Maps a D ρ q G d m₂ τ :=
  h.of_resolve hm fun _ _ => rfl

theorem Translation.Maps.under (h : Maps a D ρ q G d (maskUnder m) τ) (ha : a.WF) :
    Maps a D ρ (q + 1) G (d + 1) m τ.lift := by
  intro j hj x hx
  cases x using Fin.lastCases with
  | last =>
    have : j = 0 := by simp at hx; omega
    subst j
    rw [Metalean.Subst.lift_last]
    simpa [FCtx.resolve] using (Subst.Image.bvar (a := a) (D := D) (ρ := ρ) (k := q + 1)
      (ℓ := ℓ) (j := 0) (Fin.last k) (by simp) (by omega))
  | cast x =>
    cases j with
    | zero => simp at hx; omega
    | succ j =>
      rw [FCtx.resolve_succ, Metalean.Subst.lift_castSucc]
      exact (h _ hj.under x (by simp at hx; omega)).wk ha

theorem Translation.Maps.of_args {τ : Metalean.Subst ζ ℓ n k} (ha : a.WF)
    (hg : FCtx.Denotes a D ρ G τ) : Maps a D ρ 0 G 0 m τ := by
  intro j _ x hx
  have ⟨i, hi, hd⟩ := hg.bound x hx
  simp only [FCtx.resolve, Nat.not_lt_zero, ite_false, Nat.sub_zero, hi]
  exact .closed hd ha

theorem FCtx.resolve_of_project (hm : G₁.matchesMask G₂ d m)
    (j : Nat) (hj : InMask j m) : G₁.resolve d j = G₂.resolve d j := by
  rw [resolve, resolve]
  split
  · rfl
  next h =>
    rw [bound_of_matchesMask hm (j := j - d) (by rwa [Nat.add_sub_of_le (by omega)])]

theorem FCtx.resolve_of_matchesDepths {j : Nat}
    (hm : G₁.matchesDepths G₂ d₁ d₂ m) (hj : InMask j m) :
    G₁.resolve d₁ j = G₂.resolve d₂ j := by
  have hg {bits : UInt64} {k i : Nat} (h : matchesDepths.go G₁ G₂ d₁ d₂ k bits)
      (hi : bits.toNat.testBit i) : G₁.resolve d₁ (k + i) = G₂.resolve d₂ (k + i) := by
    induction bits using (measure UInt64.toNat).wf.induction with
    | h bits ih =>
      rw [matchesDepths.go] at h
      split at h
      · next he => simp [he] at hi
      next he =>
        have ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp h
        cases hb : (bits &&& (bits - 1)).toNat.testBit i with
        | false => rw [← UInt64.trailingZeros_eq_of_testBit hi hb]; exact eq_of_beq hr
        | true => exact ih _ (and_sub_one_lt he) ht hb
  let k := min (min d₁ d₂) 63
  by_cases h : j < k
  · simp [resolve, show j < d₁ by omega, show j < d₂ by omega]
  have ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp hm
  have ⟨hj', hb⟩ := hj.resolve_right fun he => InMask.high he (eq_of_beq hl)
  have hi : (m >>> k.toUInt64).toNat.testBit (j - k) := by
    rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_sub_of_le (by omega)]
    exact hb
  rcases Bool.or_eq_true_iff.mp hu with h₀ | hg'
  · have h₀ : m >>> k.toUInt64 = 0 := eq_of_beq h₀
    simp [h₀] at hi
  have hr := hg (k := k) hg' hi
  rwa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] at hr

variable {F F₁ F₂ : FEnv} {lps lps₁ lps₂ : List Lean.Name} {ls ls₁ ls₂ : Array LevelId}
  {i : ExprRef} {r : ExprId} {v : Translation}

namespace Translation

def Scope (G : FCtx) (d : Nat) (m : UInt64) (n : Nat) : Prop :=
  ∀ j, InMask j m → n ≤ j → G.resolve d j = .inl j

theorem Scope.mono (h : Scope G d m₂ n) (hm : ∀ j, InMask j m₁ → InMask j m₂) :
    Scope G d m₁ n :=
  fun j hj => h j (hm j hj)

theorem Scope.under (h : Scope G d (maskUnder m) n) : Scope G (d + 1) m (n + 1) := by
  intro j hj hn
  cases j with
  | zero => omega
  | succ j =>
    rw [FCtx.resolve_succ, h j hj.under (Nat.le_of_succ_le_succ hn)]
    rfl

theorem Scope.of_size (h : d + G.size ≤ n) : Scope G d m n := by
  intro j _ hj
  simp [FCtx.resolve, FCtx.bound, show ¬j < d by omega, show ¬j - d < G.size by omega]

def AllFVars (a : LocalArena) (P : ExprId → Prop) (G : FCtx) (d : Nat) (m : UInt64) : Prop :=
  ∀ j, InMask j m → ∀ x, G.resolve d j = .inr x → ExprId.AllFVars a P x

variable {P : ExprId → Prop}

theorem AllFVars.mono (h : AllFVars a P G d m₂) (hm : ∀ j, InMask j m₁ → InMask j m₂) :
    AllFVars a P G d m₁ :=
  fun j hj => h j (hm j hj)

theorem AllFVars.under (h : AllFVars a P G d (maskUnder m)) : AllFVars a P G (d + 1) m := by
  intro j hj x hx
  cases j with
  | zero => simp [FCtx.resolve] at hx
  | succ j =>
    rw [FCtx.resolve_succ] at hx
    apply h j hj.under x
    cases he : G.resolve d j with
    | inl => rw [he] at hx; cases hx
    | inr => rw [he] at hx; cases hx; rfl

theorem AllFVars.of_args (hg : FCtx.Denotes a D ρ G τ) :
    AllFVars a (fun x => (ρ x.idx).isSome) G 0 m := by
  intro j hj x hx
  clear hj
  induction hg generalizing j with
  | nil => simp [FCtx.resolve, FCtx.bound] at hx
  | @push _ G _ i _ _ hd ih =>
    cases j with
    | zero =>
      have h : i = x := by simpa [FCtx.resolve] using hx
      exact h ▸ hd.allFVars
    | succ j =>
      apply ih j
      cases h : G.bound j with
      | none => simp [FCtx.resolve, h] at hx
      | some => simpa [FCtx.resolve, h] using hx

structure Valid (F : FEnv) (a : LocalArena) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (d : Nat) (i : ExprRef) (v : Translation) : Prop where
  allFVars : ∀ {b : LocalArena} {P : ExprId → Prop}, b.Extends a → b.WF →
    AllFVars b P G d v.mask → ExprId.AllFVars b P v.value
  reads : ∀ {b : LocalArena} {F' : FEnv} {ζ : Sigs} {D : Interpretation ζ}
    {n : Nat} {lps' : List Lean.Name}, b.Extends a → b.WF → F'.source.Extends F.source →
    (∀ name p, F.lookup name = some p → F'.lookup name = some p) →
    (v.param → lps = lps') → Scope G d v.mask n → ExprId.Linked b D v.value →
    ExprId.Scoped b n v.value → ∃ e : Expr ζ lps'.length n, F'.Reads D lps' i e
  denotes : ∀ {b : LocalArena} {F' : FEnv} {ζ : Sigs} {D : Interpretation ζ}
    {ρ : Nat → Option Nat} {q ℓ n k : Nat} {lps' : List Lean.Name} {ls' : Array LevelId}
    {σ : Param lps'.length → RawLevel ℓ} {τ : Metalean.Subst ζ ℓ n k} {e : Expr ζ lps'.length n},
    b.Extends a → b.WF → F'.source.Extends F.source →
    (∀ name p, F.lookup name = some p → F'.lookup name = some p) →
    (v.param → lps = lps' ∧ ls = ls') →
    LevelId.Arguments b ls' σ → Maps b D ρ q G d v.mask τ →
    F'.Reads D lps' i e → ExprId.Denotes b D ρ q v.value (e{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ)

namespace Valid

theorem mono (h : Valid F₁ a₁ lps ls G d i v) (ha : a₂.Extends a₁)
    (hs : F₂.source.Extends F₁.source) (hp : ∀ name p, F₁.lookup name = some p →
      F₂.lookup name = some p) : Valid F₂ a₂ lps ls G d i v := by
  refine ⟨fun hb => h.allFVars (hb.trans ha), ?_, ?_⟩
  · intro b F' _ _ _ _ hb hw hs' hp'
    exact h.reads (hb.trans ha) hw (hs'.trans hs) fun name p h => hp' name p (hp name p h)
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb hw hs' hp'
  exact h.denotes (hb.trans ha) hw (hs'.trans hs) fun name p h => hp' name p (hp name p h)

theorem arena (h : Valid F a₁ lps ls G d i v) (ha : a₂.Extends a₁) :
    Valid F a₂ lps ls G d i v :=
  h.mono ha (.refl _) fun _ _ => id

theorem bvar {j : Nat} (hn : F.source.get? i = some (.bvar j))
    (hr : Sum.elim (fun j => a.node? r = some (.bvar j)) (r = ·) (G.resolve d j)) :
    Valid F a lps ls G d i ⟨r, 1 <<< (min j 63).toUInt64, false⟩ := by
  constructor
  · intro _ _ hb _ hm
    cases he : G.resolve d j with
    | inl =>
      rw [he] at hr
      exact .bvar (hb.node hr)
    | inr x =>
      rw [he] at hr
      change r = x at hr
      exact hr.symm ▸ hm j (.single j) x he
  · intro b F' _ _ n _ hb hw hs _ _ hscope _ hsc
    have hj : j < n := by
      by_contra! hk
      rw [hscope j (.single j) hk] at hr
      have ⟨_, hu, hl⟩ := hsc
      have ⟨he, _⟩ := hw.bvarInfo (hb.node hr) hu
      omega
    exact ⟨_, .bvar ⟨n - 1 - j, by omega⟩ (by simp; omega) (hs _ _ hn)⟩
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb _ hs _ _ _ hm he
  have hi := hs _ _ hn
  cases he with
  | bvar x hx h =>
    cases Option.some.inj (h.symm.trans hi)
    exact (hm _ (.single j) x hx).denotes hb hr
  | _ => grind

theorem bound {j : Nat} (hn : F.source.get? i = some (.bvar j))
    (hj : d ≤ j) (hr : G.bound (j - d) = some r) :
    Valid F a lps ls G d i ⟨r, 1 <<< (min j 63).toUInt64, false⟩ := by
  apply bvar hn
  simp [FCtx.resolve, Nat.not_lt.mpr hj, hr]

theorem sort {l : ELevel} {u : LevelId}
    (hn : F.source.get? i = some (.sort l)) (hu : LevelId.Translates a lps ls l u)
    (hr : a.node? r = some (.sort u)) :
    Valid F a lps ls G d i ⟨r, 0, hasLevelParam l⟩ := by
  refine ⟨fun he _ _ => .sort (he.node hr), ?_, ?_⟩
  · intro _ _ _ _ _ _ hb _ hs _ hl _ _ _
    have ⟨_, hu, _⟩ := hu hb (ls' := ls) fun h => ⟨hl h, rfl⟩
    exact ⟨_, .sort (hs _ _ hn) hu⟩
  intro b F' _ _ _ _ ℓ _ _ lps' _ σ _ _ hb _ hs _ hl hσ _ he
  have hi := hs _ _ hn
  cases he with
  | @sort _ _ _ x h ht =>
    cases Option.some.inj (h.symm.trans hi)
    have ⟨_, hv, hd⟩ := hu hb hl
    cases Option.some.inj (hv.symm.trans ht)
    change ExprId.Denotes _ _ _ _ _ (.sort (⟦x⟧ : Level lps'.length){fun p => (⟦σ p⟧ : Level ℓ)})
    rw [← Level.mk_inst]
    exact .sort (hb.node hr) (hd σ hσ)
  | _ => grind

theorem const {name : Lean.Name} {es : List ELevel} {is : List LevelId} {p : Nat}
    (hn : F.source.get? i = some (.const name es)) (hp : F.lookup name = some p)
    (hu : List.Forall₂ (LevelId.Translates a lps ls) es is)
    (hr : a.node? r = some (.const p is.toArray)) :
    Valid F a lps ls G d i ⟨r, 0, es.any hasLevelParam⟩ := by
  refine ⟨fun he _ _ => .const (he.node hr), ?_, ?_⟩
  · intro b _ _ D _ lps' hb _ hs hpos hl _ hd _
    have hr := hb.node hr
    have ⟨_, ht⟩ : ∃ e, D.code p es.length = some e := by
      rw [hu.length_eq, ← List.size_toArray]
      exact hd.of_const hr
    have ⟨_, hv, _⟩ := LevelId.Translates.const (lps := lps') (ls := ls)
      hu hb (fun h => ⟨hl h, rfl⟩) hr ht
    exact ⟨_, .const (hs _ _ hn) (hpos _ _ hp) ht hv⟩
  intro b F' _ _ ρ q ℓ n k lps' ls' σ τ _ hb _ hs hpos hl hσ _ he
  have hi := hs _ _ hn
  cases he with
  | @const _ _ _ _ _ t vs h hq hc ht =>
    cases Option.some.inj (h.symm.trans hi)
    cases Option.some.inj (hq.symm.trans (hpos _ _ hp))
    have ⟨us, hv, hd⟩ := LevelId.Translates.const hu hb hl (hb.node hr) hc
    have he : vs = us := funext fun j => Option.some.inj ((ht j).symm.trans (hv j))
    simpa [he, InstLevel.inst_tuple, Level.mk_inst] using hd (n := k) (k := q) σ ρ hσ
  | _ => grind

theorem mdata {x : ExprRef} (hn : F.source.get? i = some (.mdata x))
    (hx : Valid F a lps ls G d x v) : Valid F a lps ls G d i v := by
  refine ⟨hx.allFVars, ?_, ?_⟩
  · intro _ _ _ _ _ _ hb hw hs hp hl hm hd hsc
    have ⟨_, h⟩ := hx.reads hb hw hs hp hl hm hd hsc
    exact ⟨_, .mdata (hs _ _ hn) h⟩
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb hw hs hp hl hσ hm he
  exact hx.denotes hb hw hs hp hl hσ hm ((FEnv.Reads.mdata_iff (hs _ _ hn)).mp he)

theorem proj {name : Lean.Name} {p j : Nat} {x : ExprRef}
    (hn : F.source.get? i = some (.proj name j x))
    (hp : F.lookup name = some p) (hx : Valid F a lps ls G d x v)
    (hr : a.node? r = some (.proj p j v.value)) :
    Valid F a lps ls G d i ⟨r, v.mask, v.param⟩ := by
  constructor
  · exact fun he hw hm => .proj (he.node hr) (hx.allFVars he hw hm)
  · intro _ _ _ _ _ _ hb hw hs hpos hl hm hd hsc
    have hr := hb.node hr
    have ⟨_, hf, hx'⟩ := hd.of_proj hr
    have ⟨_, he⟩ := hx.reads hb hw hs hpos hl hm hx' ((ExprId.Scoped.proj_iff hw hr).mp hsc)
    exact ⟨_, .proj (hs _ _ hn) (hpos _ _ hp) hf he⟩
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb hw hs hpos hl hσ hm he
  have hi := hs _ _ hn
  cases he with
  | proj h hq hf hx' =>
    cases Option.some.inj (h.symm.trans hi)
    cases Option.some.inj (hq.symm.trans (hpos _ _ hp))
    exact .proj (hb.node hr) hf (hx.denotes hb hw hs hpos hl hσ hm hx')
  | _ => grind

theorem natLit {z : Nat} (hn : F.source.get? i = some (.natLit z))
    (hr : a.node? r = some (.natLit z)) : Valid F a lps ls G d i ⟨r, 0, false⟩ := by
  refine ⟨fun he _ _ => .natLit (he.node hr), ?_, ?_⟩
  · intro _ _ _ _ _ _ hb _ hs _ _ _ hd _
    have hr := hb.node hr
    cases hd with
    | natLit _ hη => exact ⟨_, .natLit (hs _ _ hn) hη⟩
    | _ => grind
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb _ hs _ _ _ _ he
  have hi := hs _ _ hn
  cases he with
  | natLit h hη =>
    cases Option.some.inj (h.symm.trans hi)
    rw [Expr.natLit_instL, Expr.natLit_subst]
    exact .natLit (hb.node hr) hη
  | _ => grind

theorem strLit {s : String} (hn : F.source.get? i = some (.stringLit s))
    (hr : a.node? r = some (.strLit s)) : Valid F a lps ls G d i ⟨r, 0, false⟩ := by
  refine ⟨fun he _ _ => .strLit (he.node hr), ?_, ?_⟩
  · intro _ _ _ _ _ _ hb _ hs _ _ _ hd _
    have hr := hb.node hr
    cases hd with
    | strLit _ hη hμ hχ hf hg => exact ⟨_, .strLit (hs _ _ hn) hη hμ hχ hf hg⟩
    | _ => grind
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb _ hs _ _ _ _ he
  have hi := hs _ _ hn
  cases he with
  | strLit h hη hμ hχ hf hg =>
    cases Option.some.inj (h.symm.trans hi)
    convert ExprId.Denotes.strLit (hb.node hr) hη hμ hχ hf hg using 1
    simp [Expr.strLit, Expr.stringOfList]
  | _ => grind

theorem byteArrayLit {bs : ByteArray}
    (hn : F.source.get? i = some (.byteArrayLit bs)) (hr : a.node? r = some (.byteArrayLit bs)) :
    Valid F a lps ls G d i ⟨r, 0, false⟩ := by
  refine ⟨fun he _ _ => .byteArrayLit (he.node hr), ?_, ?_⟩
  · intro _ _ _ _ _ _ hb _ hs _ _ _ hd _
    have hr := hb.node hr
    cases hd with
    | byteArrayLit _ hη hμ hχ hf hα hβ =>
      exact ⟨_, .byteArrayLit (hs _ _ hn) hη hμ hχ hf hα hβ⟩
    | _ => grind
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb _ hs _ _ _ _ he
  have hi := hs _ _ hn
  cases he with
  | byteArrayLit h hη hμ hχ hf hα hβ =>
    cases Option.some.inj (h.symm.trans hi)
    rw [Expr.byteArrayLit, Expr.byteArrayMk_instL, Expr.byteList_instL,
      Expr.byteArrayMk_subst, Expr.byteList_subst]
    exact .byteArrayLit (hb.node hr) hη hμ hχ hf hα hβ
  | _ => grind

variable {t b x : ExprRef} {u w : Translation}

theorem binder
    (ht : Valid F a lps ls G d t u) (hb : Valid F a lps ls G (d + 1) b v)
    (h : F.source.get? i = some (.lam t b) ∧ a.node? r = some (.lam u.value v.value) ∨
      F.source.get? i = some (.forallE t b) ∧ a.node? r = some (.forallE u.value v.value)) :
    Valid F a lps ls G d i ⟨r, u.mask ||| maskUnder v.mask, u.param || v.param⟩ := by
  constructor
  · intro _ _ he hw hm
    have ht := ht.allFVars he hw (hm.mono fun _ h => h.left)
    have hb := hb.allFVars he hw (hm.mono fun _ h => h.right).under
    rcases h with ⟨_, hr⟩ | ⟨_, hr⟩
    · exact .lam (he.node hr) ht hb
    exact .forallE (he.node hr) ht hb
  · intro a' _ _ _ _ _ he hw hs hp hl hm hd hsc
    have hr := h.imp And.right And.right
    arena_mono a' at hr
    have ⟨ht', hb'⟩ := hd.of_binder hr
    have ⟨hs₁, hs₂⟩ := (ExprId.Scoped.binder_iff hw hr).mp hsc
    have ⟨_, ht⟩ := ht.reads he hw hs hp (fun h => hl (by simp [h]))
      (hm.mono fun _ h => h.left) ht' hs₁
    have ⟨_, hb⟩ := hb.reads he hw hs hp (fun h => hl (by simp [h]))
      (hm.mono fun _ h => h.right).under hb' hs₂
    rcases h with ⟨hn, _⟩ | ⟨hn, _⟩
    · exact ⟨_, .lam (hs _ _ hn) ht hb⟩
    exact ⟨_, .forallE (hs _ _ hn) ht hb⟩
  intro a' F' _ _ _ _ _ _ _ _ _ _ _ _ he hw hs hp hl hσ hm hd
  have ht {e} := ht.denotes (e := e) he hw hs hp (fun h => hl (by simp [h])) hσ
    (hm.mono fun _ h => h.left)
  have hb {e} := hb.denotes (e := e) he hw hs hp (fun h => hl (by simp [h])) hσ
    ((hm.mono fun _ h => h.right).under hw)
  rcases h with ⟨hn, hr⟩ | ⟨hn, hr⟩
  · obtain ⟨_, _, rfl, ht', hb'⟩ := hd.of_lam (hs _ _ hn)
    exact .lam (he.node hr) (ht ht') (hb hb')
  have hi := hs _ _ hn
  cases hd with
  | forallE h ht' hb' =>
    cases Option.some.inj (h.symm.trans hi)
    exact .forallE (he.node hr) (ht ht') (hb hb')
  | _ => grind

theorem letE (hn : F.source.get? i = some (.letE t x b))
    (ht : Valid F a lps ls G d t u) (hx : Valid F a lps ls G d x w)
    (hb : Valid F a lps ls G (d + 1) b v) (hr : a.node? r = some (.letE u.value w.value v.value)) :
    Valid F a lps ls G d i
      ⟨r, u.mask ||| w.mask ||| maskUnder v.mask, u.param || w.param || v.param⟩ := by
  constructor
  · intro _ _ he hw hm
    exact .letE (he.node hr) (ht.allFVars he hw (hm.mono fun _ h => h.left.left))
      (hx.allFVars he hw (hm.mono fun _ h => h.right.left))
      (hb.allFVars he hw (hm.mono fun _ h => h.right).under)
  · intro _ _ _ _ _ _ he hw hs hp hl hm hd hsc
    have hr := he.node hr
    have ⟨ht', hx', hb'⟩ := hd.of_letE hr
    have ⟨hs₁, hs₂, hs₃⟩ := (ExprId.Scoped.letE_iff hw hr).mp hsc
    have ⟨_, ht⟩ := ht.reads he hw hs hp (fun h => hl (by simp [h]))
      (hm.mono fun _ h => h.left.left) ht' hs₁
    have ⟨_, hx⟩ := hx.reads he hw hs hp (fun h => hl (by simp [h]))
      (hm.mono fun _ h => h.right.left) hx' hs₂
    have ⟨_, hb⟩ := hb.reads he hw hs hp (fun h => hl (by simp [h]))
      (hm.mono fun _ h => h.right).under hb' hs₃
    exact ⟨_, .letE (hs _ _ hn) ht hx hb⟩
  intro a' F' _ _ _ _ _ _ _ _ _ _ _ _ he hw hs hp hl hσ hm hd
  have hi := hs _ _ hn
  cases hd with
  | letE h ht' hx' hb' =>
    cases Option.some.inj (h.symm.trans hi)
    exact .letE (he.node hr)
      (ht.denotes he hw hs hp (fun h => hl (by simp [h])) hσ (hm.mono fun _ h => h.left.left) ht')
      (hx.denotes he hw hs hp (fun h => hl (by simp [h])) hσ (hm.mono fun _ h => h.right.left) hx')
      (hb.denotes he hw hs hp (fun h => hl (by simp [h])) hσ
        ((hm.mono fun _ h => h.right).under hw) hb')
  | _ => grind

end Valid

structure Spine (F : FEnv) (a : LocalArena) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (d : Nat) (i f : ExprRef) (xs : List ExprId) (m : UInt64) (p : Bool) : Prop where
  allFVars : ∀ {b : LocalArena} {P : ExprId → Prop}, b.Extends a → b.WF →
    AllFVars b P G d m → ∀ x ∈ xs, ExprId.AllFVars b P x
  reads : ∀ {b : LocalArena} {F' : FEnv} {ζ : Sigs} {D : Interpretation ζ}
    {n : Nat} {lps' : List Lean.Name}, b.Extends a → b.WF → F'.source.Extends F.source →
    (∀ name p, F.lookup name = some p → F'.lookup name = some p) →
    (p → lps = lps') → Scope G d m n →
    (∀ x ∈ xs, ExprId.Linked b D x ∧ ExprId.Scoped b n x) →
    (∃ e : Expr ζ lps'.length n, F'.Reads D lps' f e) →
    ∃ e : Expr ζ lps'.length n, F'.Reads D lps' i e
  denotes : ∀ {b : LocalArena} {F' : FEnv} {ζ : Sigs} {D : Interpretation ζ}
    {ρ : Nat → Option Nat} {q ℓ n k : Nat} {lps' : List Lean.Name} {ls' : Array LevelId}
    {σ : Param lps'.length → RawLevel ℓ} {τ : Metalean.Subst ζ ℓ n k} {e : Expr ζ lps'.length n},
    b.Extends a → b.WF → F'.source.Extends F.source →
    (∀ name p, F.lookup name = some p → F'.lookup name = some p) →
    (p → lps = lps' ∧ ls = ls') →
    LevelId.Arguments b ls' σ → Maps b D ρ q G d m τ →
    F'.Reads D lps' i e → ∃ u es, F'.Reads D lps' f u ∧
      e{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ =
        List.foldl Expr.app (u{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ) es ∧
      List.Forall₂ (ExprId.Denotes b D ρ q) xs es

namespace Spine

variable {f g x : ExprRef} {xs : List ExprId} {p : Bool}

theorem nil : Spine F a lps ls G d i i [] 0 false := by
  refine ⟨by simp, ?_, ?_⟩
  · intros
    assumption
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨_, [], h, rfl, .nil⟩

theorem mono (h : Spine F a₁ lps ls G d i f xs m p) (ha : a₂.Extends a₁) :
    Spine F a₂ lps ls G d i f xs m p := by
  refine ⟨fun hb => h.allFVars (hb.trans ha), ?_, ?_⟩
  · intro _ _ _ _ _ _ hb
    exact h.reads (hb.trans ha)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
  exact h.denotes (hb.trans ha)

theorem push (h : Spine F a lps ls G d i f xs m p)
    (hn : F.source.get? f = some (.app g x)) (hx : Valid F a lps ls G d x v) :
    Spine F a lps ls G d i g (v.value :: xs) (m ||| v.mask) (p || v.param) := by
  constructor
  · intro _ _ hb hw hm y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.allFVars hb hw (hm.mono fun _ h => h.right)
    exact h.allFVars hb hw (hm.mono fun _ h => h.left) y hy
  · intro _ _ _ _ _ _ hb hw hs hp hl hm hd ⟨_, hg⟩
    have ⟨h₁, h₂⟩ := hd v.value (.head _)
    have ⟨_, hx⟩ := hx.reads hb hw hs hp (fun h => hl (by simp [h]))
      (hm.mono fun _ h => h.right) h₁ h₂
    exact h.reads hb hw hs hp (fun h => hl (by simp [h])) (hm.mono fun _ h => h.left)
      (fun _ h => hd _ (.tail _ h)) ⟨_, .app (hs _ _ hn) hg hx⟩
  intro b F' _ _ _ _ ℓ _ _ _ _ σ τ _ hb hw hs hp hl hσ hm he
  have ⟨u, es, hu, he, hes⟩ := h.denotes hb hw hs hp (fun h => hl (by simp [h])) hσ
    (hm.mono fun _ h => h.left) he
  obtain ⟨w, x, rfl, hw', hx'⟩ := hu.of_app (hs _ _ hn)
  exact ⟨w, x{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ :: es, hw', he,
    .cons (hx.denotes hb hw hs hp (fun h => hl (by simp [h])) hσ (hm.mono fun _ h => h.right) hx')
      hes⟩

theorem apps {xs : Array ExprId} (h : Spine F a lps ls G d i f xs.toList m p)
    (hf : Valid F a lps ls G d f v)
    (hr : ExprId.Apps a v.value xs r) :
    Valid F a lps ls G d i ⟨r, m ||| v.mask, p || v.param⟩ := by
  constructor
  · intro _ _ hb hw hm
    have hf' := hf.allFVars hb hw (hm.mono fun _ h => h.right)
    apply (hr.mono hb).allFVars hf'
    intro x hx
    exact h.allFVars hb hw (hm.mono fun _ h => h.left) x (by simpa using hx)
  · intro b _ _ D n _ hb hw hs hp hl hm hd hsc
    have ⟨hd, hx⟩ := (hr.mono hb).linked hd
    have ⟨hsc, hy⟩ := (hr.mono hb).scoped hw hsc
    exact h.reads hb hw hs hp (fun h => hl (by simp [h])) (hm.mono fun _ h => h.left)
      (fun x h => ⟨hx x (by simpa using h), hy x (by simpa using h)⟩)
      (hf.reads hb hw hs hp (fun h => hl (by simp [h])) (hm.mono fun _ h => h.right) hd hsc)
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb hw hs hp hl hσ hm he
  have ⟨u, es, hu, he, hes⟩ := h.denotes hb hw hs hp (fun h => hl (by simp [h])) hσ
    (hm.mono fun _ h => h.left) he
  rw [he]
  exact (hf.denotes hb hw hs hp (fun h => hl (by simp [h])) hσ
    (hm.mono fun _ h => h.right) hu).apps_list (hr.mono hb) hes

end Spine

theorem Valid.remap (h : Valid F a lps₁ ls₁ G₁ d₁ i v)
    (hp : v.param → lps₁ = lps₂ ∧ ls₁ = ls₂)
    (he : ∀ j, InMask j v.mask → G₂.resolve d₂ j = G₁.resolve d₁ j) :
    Valid F a lps₂ ls₂ G₂ d₂ i v := by
  constructor
  · intro _ _ hb hw hm
    apply h.allFVars hb hw
    intro j hj
    rw [← he j hj]
    exact hm j hj
  · intro _ _ _ _ _ _ hb hw hs hn hl hm
    exact h.reads hb hw hs hn (fun h => (hp h).1.trans (hl h))
      (fun j hj hk => (he j hj).symm.trans (hm j hj hk))
  intro b F' _ _ _ _ _ _ _ _ _ _ _ _ hb hw hs hn hl hσ hm hd
  apply h.denotes hb hw hs hn _ hσ (hm.of_resolve (fun _ => id) he) hd
  intro h
  exact ⟨(hp h).1.trans (hl h).1, (hp h).2.trans (hl h).2⟩

end Translation

judgement Import.Valid (F : FEnv) (a : LocalArena) : Import → Prop where

  ──────────────────── empty
  Import.Valid F a .empty

  Translation.Valid F a lps ls G d i ⟨r, m, p⟩
  ──────────────────── entry {i d r m p} (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx)
  Import.Valid F a (.entry i (if p then lps else []) (if p then ls else #[]) d G r m p)

theorem Import.Valid.mono {x : Import} (h : x.Valid F₁ a₁) (ha : a₂.Extends a₁)
    (hs : F₂.source.Extends F₁.source) (hp : ∀ name p, F₁.lookup name = some p →
      F₂.lookup name = some p) : x.Valid F₂ a₂ := by
  cases h with
  | empty => exact .empty
  | entry lps ls G hv => exact .entry lps ls G (hv.mono ha hs hp)

structure Caches.ValidTranslations (F : FEnv) (s : Caches) : Prop where
  replacements : s.ValidReplacements
  imports : ∀ (j : Nat) (x : Import), s.imports[j]? = some x → x.Valid F s.arena

structure Translation.Extends (F : FEnv) (s₂ s₁ : Caches) : Prop where
  caches : Caches.Extends { s₂ with imports := s₁.imports, replacements := s₁.replacements } s₁
  valid : s₂.ValidTranslations F

variable {s s₁ s₂ s₃ : Caches}

theorem Caches.ValidTranslations.of_replicate {i r : Nat} (F : FEnv)
    (hi : s.imports = Array.replicate i .empty)
    (hr : s.replacements = Array.replicate r .empty) : s.ValidTranslations F := by
  constructor
  · intro j x hx
    rw [hr] at hx
    cases Array.eq_of_mem_replicate (Array.mem_of_getElem? hx)
    exact .empty
  intro j x hx
  rw [hi] at hx
  cases Array.eq_of_mem_replicate (Array.mem_of_getElem? hx)
  exact .empty

theorem Caches.ValidTranslations.empty (F : FEnv) : Caches.empty.ValidTranslations F :=
  .of_replicate F rfl rfl

theorem Caches.ValidTranslations.mono (h : s.ValidTranslations F₁)
    (hs : F₂.source.Extends F₁.source) (hp : ∀ name p, F₁.lookup name = some p →
      F₂.lookup name = some p) : s.ValidTranslations F₂ :=
  ⟨h.replacements, fun j x hx => (h.imports j x hx).mono (.refl _) hs hp⟩

theorem Translation.Extends.refl (h : s.ValidTranslations F) : Translation.Extends F s s :=
  ⟨.refl _, h⟩

theorem Translation.Extends.of_subst (h : Subst.Extends s₂ s₁) (hv : s₁.ValidTranslations F) :
    Translation.Extends F s₂ s₁ := by
  refine ⟨⟨h.caches.arena, rfl, rfl, h.caches.failed, h.caches.memo⟩, h.valid, ?_⟩
  intro j x hx
  rw [show s₂.imports = s₁.imports from h.caches.imports] at hx
  exact (hv.imports j x hx).mono h.caches.arena (.refl _) fun _ _ => id

theorem Translation.Extends.of_caches (h : s₂.Extends s₁) (hv : s₁.ValidTranslations F) :
    Translation.Extends F s₂ s₁ :=
  .of_subst (.of_caches h hv.replacements) hv

theorem Translation.Extends.trans (h₂ : Translation.Extends F s₃ s₂)
    (h₁ : Translation.Extends F s₂ s₁) : Translation.Extends F s₃ s₁ :=
  ⟨⟨h₂.caches.arena.trans h₁.caches.arena, rfl, rfl,
    h₂.caches.failed.trans h₁.caches.failed, fun i m h =>
      (h₂.caches.memo i m h).elim (h₁.caches.memo i m) Or.inr⟩, h₂.valid⟩

@[spec] theorem remember_spec (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (d : Nat) (i : ExprRef) (j : Nat) (r : ExprId) (m : UInt64) (p : Bool)
    (post : {x : Import // x ≠ .empty} → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧ Translation.Valid F s.arena lps ls G d i ⟨r, m, p⟩ ∧
      ∀ x s', Translation.Extends F s' s → Translation.Valid F s'.arena lps ls G d i
        (Import.result x) → post x s' ⦄
    remember lps ls G d i j r m p
    ⦃ post; fun _ _ => True ⦄ := by
  apply CheckM.spec_iff.mpr
  intro s ⟨hv, hd, hp⟩ x s' hr
  unfold EStateM.run remember at hr
  simp only [Id.run] at hr
  split at hr
  · cases hr
    apply hp _ _ _ hd
    refine ⟨.refl _, hv.replacements, ?_⟩
    intro j' y hy
    dsimp only at hy
    rw [Array.getElem?_set] at hy
    split at hy
    · cases hy
      apply Import.Valid.entry lps ls
      dsimp only
      split
      · next hm =>
        exact hd.remap (fun _ => ⟨rfl, rfl⟩) fun _ hj => by
          simp [InMask, eq_of_beq hm] at hj
      exact hd
    exact hv.imports _ _ hy
  cases hr

theorem Import.Valid.inputs {x : ExprRef} {p : Bool}
    (h : Import.Valid F a (.entry x lps₁ ls₁ d₁ G₁ r m p))
    (hl : (x == i && (!p || matchesLevels lps₂ ls₂ lps₁ ls₁)) = true)
    (hm : (m == 0 || (G₁.isEmpty && G₂.isEmpty) ||
      (if d₁ == d₂ then FCtx.matchesMask G₂ G₁ d₂ m
        else FCtx.matchesDepths G₂ G₁ d₂ d₁ m)) = true) :
    Translation.Valid F a lps₂ ls₂ G₂ d₂ i ⟨r, m, p⟩ := by
  have ⟨hx, hp⟩ := Bool.and_eq_true_iff.mp hl
  cases eq_of_beq hx
  cases h with
  | entry lps ls G hv =>
    apply hv.remap
    · intro hp'
      change p = true at hp'
      simpa [matchesLevels, hp', withPtrEq] using hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with (rfl | ⟨h₁, h₂⟩) | h
    · intro _ hj
      simp [InMask] at hj
    · simp [Array.isEmpty_iff.mp h₁, Array.isEmpty_iff.mp h₂, FCtx.resolve, FCtx.bound]
    split at h
    · next he =>
      cases he
      exact FCtx.resolve_of_project h
    exact fun _ => FCtx.resolve_of_matchesDepths h

@[spec] theorem readExpr_spec {α : Type} (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (salt : UInt64) (d : Nat) (i : ExprRef)
    (load : Nat → CheckM {x : Import // x ≠ .empty})
    (k : ExprId → UInt64 → Bool → CheckM α)
    (hload : ∀ j (post : {x : Import // x ≠ .empty} → Caches → Prop),
      ⦃ fun s => s.ValidTranslations F ∧
        ∀ x s', Translation.Extends F s' s → Translation.Valid F s'.arena lps ls G d i
          (Import.result x) → post x s' ⦄
      load j
      ⦃ post; fun _ _ => True ⦄)
    (post : α → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      ∀ r m p s', Translation.Extends F s' s →
        Translation.Valid F s'.arena lps ls G d i ⟨r, m, p⟩ →
        wp (k r m p) post (fun _ _ => True) s' ⦄
    readExpr F lps ls G salt d i load k
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  vcgen (jp := true) [readExpr, hload] until k _ _ _
  case vc1 hn hj _ hx =>
    exact hp _ _ _ _ (.refl hv) (.bound (Export.Source.get?_of_packedBVar? hn) hj hx)
  case vc2 hi h =>
    obtain ⟨rfl, _⟩ := ‹_ = s ∧ _›
    have ⟨hx, hu⟩ := Bool.and_eq_true_iff.mp h
    rw [Import.matchesInputs] at hu
    have ⟨hl, hm⟩ := Bool.and_eq_true_iff.mp hu
    exact hp _ _ _ _ (.refl hv) ((hv.imports _ _ hi).inputs (Bool.and_eq_true_iff.mpr ⟨hx, hl⟩) hm)
  case vc3 => grind only
  case vc4 h => exact hp _ _ _ _ (by grind only) h

theorem translateApp_spec (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (salt : UInt64) (d : Nat) (app : ExprRef) (i : Nat) (xs : Array ExprId)
    (k : Nat) (m : UInt64) (p : Bool) (e : ExprRef) (hk : k = appArity F 0 e)
    (hxs : k < xs.size)
    (h : ∀ f : ExprRef, f.idx ≤ e.idx →
      ∀ j (post : {x : Import // x ≠ .empty} → Caches → Prop),
        ⦃ fun s => s.ValidTranslations F ∧
          ∀ x s', Translation.Extends F s' s →
            Translation.Valid F s'.arena lps ls G d f (Import.result x) → post x s' ⦄
        translateNode F lps ls G salt d f j
        ⦃ post; fun _ _ => True ⦄)
    (post : {x : Import // x ≠ .empty} → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      Translation.Spine F s.arena lps ls G d app e (xs.toList.drop k) m p ∧
      ∀ x s', Translation.Extends F s' s →
        Translation.Valid F s'.arena lps ls G d app (Import.result x) → post x s' ⦄
    translateApp F lps ls G salt d app i xs k m p e hk hxs
    ⦃ post; fun _ _ => True ⦄ := by
  induction e using (measure ExprRef.idx).wf.induction generalizing xs k m p post with
  | h e ih =>
    constructor
    intro s ⟨hv, hs, hp⟩
    rw [translateApp]
    simp -zeta -beta only [rememberNode, internWith_eq]
    vcgen [ih, remember_spec F]
    case vc3 hn _ _ _ _ he hx =>
      have hk' : 0 < k := by rw [hk, appArity_app F hn]; omega
      rw [Array.toList_set, List.drop_set, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
        List.drop_eq_getElem_cons (show k - 1 < xs.toList.length by simp; omega),
        List.set_cons_zero, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      exact (hs.mono he.caches.arena).push (Export.Source.get?_of_packedApp? hn) hx
    case vc5 =>
      exact (Export.Source.below (Export.Source.get?_of_packedApp? (by assumption))).1
    case vc8 | vc11 =>
      have hb := Export.Source.below (Export.Source.get?_of_packedApp?
        (s := F.source) (i := e) (by assumption))
      simp only [Export.ExprNode.Below] at hb
      omega
    case vc14 hn _ _ _ _ _ hf v hv _ s' _ hr =>
      have hk' : k = 0 := by rw [hk, appArity]; split <;> grind
      rw [hk', List.drop_zero] at hs
      arena_mono s' at hs hf hv
      apply hs.apps hf
      have hne : ¬xs.isEmpty := by rw [Array.isEmpty_iff_size_eq_zero]; omega
      rw [ExprId.Apps, ite_eq_right hne]
      exact ⟨v, hv, hr⟩
    case vc18 => exact Nat.le_refl _
    all_goals try assumption
    all_goals grind only [→ Translation.Extends.valid, → Translation.Extends.of_caches,
      → Translation.Extends.trans]

@[spec] theorem translateNode_spec (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (G : FCtx) (salt : UInt64) (d : Nat) (e : ExprRef) (i : Nat)
    (post : {x : Import // x ≠ .empty} → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      ∀ x s', Translation.Extends F s' s →
        Translation.Valid F s'.arena lps ls G d e (Import.result x) → post x s' ⦄
    translateNode F lps ls G salt d e i
    ⦃ post; fun _ _ => True ⦄ := by
  induction e using (measure ExprRef.idx).wf.induction generalizing d i post with
  | h e ih =>
    constructor
    intro s ⟨hv, hp⟩
    rw [translateNode]
    simp -zeta -beta only [rememberNode, internWith_eq]
    vcgen [ih, translateApp_spec, remember_spec F]
    all_goals try
      change ExprRef.idx _ < e.idx
      have hb := Export.Source.below (s := F.source) (i := e) (by assumption)
      simp only [Export.ExprNode.Below] at hb
      omega
    case vc2 hn hj _ hx =>
      exact .bound hn (of_decide_eq_true ((Bool.and_eq_true _ _).mp hj).2) hx
    case vc5 j hn hj _ _ he hr =>
      apply Translation.Valid.bvar hn
      unfold FCtx.resolve
      split
      · exact hr
      next hj' =>
        have hem : G.isEmpty := by simpa [show j ≥ d by omega] using hj
        simpa [FCtx.bound, Array.isEmpty_iff.mp hem] using hr
    case vc8 hn _ _ _ hl _ _ he hr => exact .sort hn (hl.mono he.arena) hr
    case vc11 hn _ hq _ _ _ _ _ _ hl _ hr => exact .const hn hq hl hr
    case vc15 hn _ _ _ _ _ hx => simpa using Translation.Spine.nil.push hn hx
    case vc26 hn _ _ _ _ _ ht _ _ _ _ _ hb _ s' _ hr =>
      arena_mono s' at ht hb
      have h := Translation.Valid.binder ht hb (.inl ⟨hn, hr⟩)
      exact h
    case vc37 hn _ _ _ _ _ ht _ _ _ _ _ hb _ s' _ hr =>
      arena_mono s' at ht hb
      have h := Translation.Valid.binder ht hb (.inr ⟨hn, hr⟩)
      exact h
    case vc49 hn _ _ _ _ _ ht _ _ _ _ _ hx _ _ _ _ _ hb _ s' _ hr =>
      arena_mono s' at ht hx hb
      have h := Translation.Valid.letE hn ht hx hb hr
      exact h
    case vc62 hn _ _ _ _ _ hx _ hq _ _ he hr =>
      have h := Translation.Valid.proj hn hq (hx.arena he.arena) hr
      exact h
    case vc68 hn _ _ _ _ _ hr => exact .natLit hn hr
    case vc71 hn _ _ _ hr => exact .strLit hn hr
    case vc74 hn _ _ _ hr => exact .byteArrayLit hn hr
    case vc78 hn _ _ _ _ _ hx => exact .mdata hn hx
    all_goals try assumption
    all_goals grind only [→ Translation.Extends.valid, → Translation.Extends.of_caches,
      → Translation.Extends.trans]

theorem Translation.Valid.closed {σ : Param lps.length → RawLevel ℓ}
    {e : Expr ζ lps.length n} (h : Translation.Valid F a lps ls G 0 i v) (ha : a.WF)
    (hl : LevelId.Arguments a ls σ) (hg : FCtx.Denotes a D ρ G τ) (he : F.Reads D lps i e) :
    ExprId.Denotes a D ρ 0 v.value (e{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ) :=
  h.denotes (.refl _) ha (.refl _) (fun _ _ => id) (fun _ => ⟨rfl, rfl⟩)
    hl (.of_args ha hg) he

theorem Translation.Valid.parameters {τ : Metalean.Subst ζ lps.length n k}
    {e : Expr ζ lps.length n} (h : Translation.Valid F a lps #[] G 0 i v)
    (ha : a.WF) (hg : FCtx.Denotes a D ρ G τ) (he : F.Reads D lps i e) :
    ExprId.Denotes a D ρ 0 v.value (e.subst τ) := by
  have hr := h.closed ha .nil hg he
  rw [show (fun p => (⟦RawLevel.param p⟧ : Level lps.length)) = Level.param from rfl,
    Expr.instL_param] at hr
  exact hr

theorem Translation.Valid.read {τ : Metalean.Subst ζ lps.length n k} {d : Info}
    (h : Translation.Valid F a lps #[] G 0 i v)
    (ha : a.WF) (hg : FCtx.Denotes a D ρ G τ) (hu : a.info v.value = some d)
    (hc : d.loose = 0) (hl : ExprId.Linked a D v.value) :
    ∃ e, F.Reads D lps i e ∧ ExprId.Denotes a D ρ 0 v.value (e.subst τ) := by
  have ⟨e, he⟩ := h.reads (.refl _) ha (.refl _) (fun _ _ => id) (fun _ => rfl)
    (Translation.Scope.of_size (n := n) (by simp [hg.size])) hl ⟨d, hu, by simp [hc]⟩
  exact ⟨e, he, h.parameters ha hg he⟩

theorem Translation.Valid.of_denotes {τ : Metalean.Subst ζ lps.length n k}
    {e : Expr ζ lps.length k} (h : Translation.Valid F a lps #[] G 0 i v)
    (ha : a.WF) (hg : FCtx.Denotes a D ρ G τ) (he : ExprId.Denotes a D ρ 0 v.value e) :
    ∃ t, F.Reads D lps i t ∧ e = t.subst τ := by
  have ⟨_, hu, hl⟩ := he.scoped ha
  have ⟨t, ht, hd⟩ := h.read ha hg hu (Nat.eq_zero_of_le_zero hl) he.linked
  exact ⟨t, ht, he.unique hd⟩

@[spec] theorem translateClosed_spec (F : FEnv) (lps : List Lean.Name)
    (ls : Array LevelId) (G : FCtx) (i : ExprRef) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidTranslations F ∧
      ∀ r s', Translation.Extends F s' s → ∀ m p, Translation.Valid F s'.arena lps ls G 0 i
        ⟨r, m, p⟩ → ∀ u, s'.arena.info r = some u → u.loose = 0 → post r s' ⦄
    translateClosed F lps ls G i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [translateClosed, translate]
  all_goals try assumption
  case vc2 hp _ _ _ _ he h _ hu hz =>
    exact hp _ _ he _ _ h _ hu (eq_of_beq hz)
  case vc4 hp _ _ he h =>
    exact hp _ _ he h

end Metalean.Checker.Fast
