/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.State

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

def instLevel (ls : Array LevelId) (i : LevelId) : CheckM LevelId := do
  let s ← get
  let ⟨c, _hc⟩ ← (s.arena.level? i).attach
  if !c.hasParam then return i
  match _h : c.node with
  | .zero => return i
  | .param p => ls[p]?
  | .succ j => level (.succ (← instLevel ls j))
  | .max j k => level (.max (← instLevel ls j) (← instLevel ls k))
  | .imax j k => level (.imax (← instLevel ls j) (← instLevel ls k))
termination_by i.idx
decreasing_by
  all_goals
    have hb := s.arenaWF.levelBelow _hc
    rw [_h] at hb
    simp only [LevelNode.Below] at hb
    omega

def LevelId.Inst (a₁ a₂ : LocalArena) (ls : Array LevelId) (i j : LevelId) : Prop :=
  ∀ {ℓ₁ ℓ₂ : Nat} {l : RawLevel ℓ₁} (σ : Param ℓ₁ → RawLevel ℓ₂),
    i.Denotes a₁.level? l →
    (∀ p, ∃ k, ls[p.val]? = some k ∧ LevelId.Denotes a₁.level? k (σ p)) →
    j.Denotes a₂.level? l{σ}

@[spec] theorem instLevel_spec (ls : Array LevelId) (i : LevelId)
    (post : LevelId → Caches → Prop) :
    ⦃ fun s => ∀ j t, Caches.Extends t s →
      (∀ {a : LocalArena}, a.Extends t.arena → a.WF → LevelId.Inst a a ls i j) → post j t ⦄
    instLevel ls i
    ⦃ post; fun _ _ => True ⦄ := by
  induction i using (measure LevelId.idx).wf.induction generalizing post with
  | h i ih =>
    rw [instLevel]
    vcgen [ih]
    case vc1 hp c _ hn =>
      apply hp _ _ (.refl _)
      intro _ he ha _ _ _ σ hl _
      exact hl.instClosed ha (he.levels _ _ c.property) (by simpa using hn) σ
    case vc2 hp c _ _ hn =>
      apply hp _ _ (.refl _)
      intro _ he _ _ _ _ σ hl _
      have hc := he.levels _ _ c.property
      cases hl with
      | zero => exact .zero hc hn
      | _ => grind
    case vc3 hp c _ _ p hn j hj =>
      apply hp _ _ (.refl _)
      intro _ he _ _ _ _ σ hl hs
      have hc := he.levels _ _ c.property
      change ls[p]? = some j at hj
      cases hl with
      | param q =>
        have ⟨k, hk, hu⟩ := hs q
        rw [RawLevel.inst_param]
        rwa [show j = k by grind]
      | _ => grind
    case vc4 hp c _ _ j hn _ _ _ hi _ _ _ _ hd hu =>
      apply hp _ _ (by arena_mono)
      intro a _ ha _ _ _ σ hl hs
      have hc := c.property
      arena_mono a at hc hd
      cases hl with
      | succ h₁ h₂ h₃ =>
        cases Option.some.inj (hc.symm.trans h₁)
        cases h₂.symm.trans hn
        exact .succ hd hu (hi (by arena_mono) ha σ h₃ hs)
      | _ => grind
    case vc6 | vc9 =>
      rename_i hp c _ _ j k hn _ _ _ hi₁ _ _ _ hi₂ _ _ _ _ hd hu
      apply hp _ _ (by arena_mono)
      intro a _ ha _ _ _ σ hl hs
      have hc := c.property
      arena_mono a at hc hd
      cases hl <;> try grind
      rename_i h h₁ h₂ h₀
      cases Option.some.inj (hc.symm.trans h₀)
      cases h.symm.trans hn
      constructor
      · exact hd
      · exact hu
      · exact hi₁ (by arena_mono) ha σ h₁ hs
      exact hi₂ (by arena_mono) ha σ h₂ hs
    case vc5 c _ _ j hn | vc8 c _ _ j _ hn | vc11 c _ _ j _ hn |
        vc7 c _ _ _ j hn _ _ _ _ | vc10 c _ _ _ j hn _ _ _ _ =>
      have hb := s.arenaWF.levelBelow c.property
      rw [hn] at hb
      simp only [LevelNode.Below] at hb
      change j.idx < i.idx
      omega

namespace Subst

@[inline] def skip (e : ExprId) (d : Nat) (a : Info) : Subst → Bool
  | .inst args ls => (args.isEmpty || a.loose ≤ d) && (ls.isEmpty || !a.param)
  | .close _ i => e.idx < i || a.localMask == 0

@[inline] def levels : Subst → Array LevelId
  | .inst _ ls => ls
  | .close .. => #[]

def instLevel (s : Subst) (i : LevelId) : CheckM LevelId := do
  if s.levels.isEmpty then return i
  Fast.instLevel s.levels i

@[inline] def bvar (d j : Nat) : Subst → Nat ⊕ ExprId
  | .close .. => .inl j
  | .inst G _ =>
    if j < d then .inl j else
      match FCtx.bound G (j - d) with
      | some x => .inr x
      | none => .inl (j - G.size)

@[inline] def fvar (d : Nat) (x : ExprId) : Subst → Nat ⊕ ExprId
  | .inst .. => .inr x
  | .close xs _ =>
    match xs.findIdx? (· == x) with
    | some i => .inl (d + xs.size - 1 - i)
    | none => .inr x

@[inline] def internVar : Nat ⊕ ExprId → CheckM ExprId
  | .inl j => intern (.bvar j)
  | .inr x => pure x

@[inline] def transform (s : Subst) (d : Nat) (e : ExprId) (rebuild : CheckM ExprId) :
    CheckM ExprId := do
  let c ← (← get).arena.get? e
  if s.skip e d c.info then return e
  match c.node with
  | .bvar i => internVar (s.bvar d i)
  | .fvar .. => internVar (s.fvar d e)
  | _ => rebuild

@[inline] def matchesInputs (d : Nat) (u : Info) : (s₁ s₂ : @& Subst) → Bool
  | .inst G₁ ls₁, .inst G₂ ls₂ =>
    (!u.param || withPtrEq ls₁ ls₂ (fun _ => ls₁ == ls₂) (fun h => by simp [h])) &&
      (u.loose ≤ d || if d + G₁.size < u.loose then
        withPtrEq G₁ G₂ (fun _ => G₁ == G₂) (fun h => by simp [h])
      else FCtx.matchesMask G₁ G₂ d u.looseMask)
  | .close xs _, .close ys _ => withPtrEq xs ys (fun _ => xs == ys) (fun h => by simp [h])
  | _, _ => false

theorem inputs_inst {d j : Nat} {u : Info} {G₁ G₂ : FCtx} {ls₁ ls₂ : Array LevelId}
    (h : matchesInputs d u (.inst G₁ ls₁) (.inst G₂ ls₂))
    (hl : d + j < u.loose) (hj : InMask (d + j) u.looseMask) :
    G₁.bound j = G₂.bound j ∧ (G₁.bound j = none → G₁.size = G₂.size) := by
  simp only [matchesInputs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hg := h.2.resolve_left (by omega)
  split at hg
  · rw [show G₁ = G₂ from eq_of_beq hg]
    exact ⟨rfl, fun _ => rfl⟩
  refine ⟨FCtx.bound_of_matchesMask hg hj, ?_⟩
  intro hn
  have := FCtx.le_of_bound_eq_none hn
  omega

section

variable {s s₁ s₂ : Subst} {d j : Nat} {u : Info}

theorem bvar_lt (s : Subst) (hj : j < d) : s.bvar d j = .inl j := by
  cases s <;> simp [bvar, hj]

theorem bvar_succ (s : Subst) (d j : Nat) :
    s.bvar (d + 1) (j + 1) = Sum.map Nat.succ id (s.bvar d j) := by
  cases s with
  | close => rfl
  | inst G ls =>
    by_cases hj : j < d
    · simp [bvar, hj]
    simp only [bvar, Nat.succ_lt_succ_iff, ite_eq_right hj, Nat.add_sub_add_right]
    split
    · rfl
    next h =>
      have := FCtx.le_of_bound_eq_none h
      simp [show j + 1 - G.size = j - G.size + 1 by omega]

theorem fvar_succ (s : Subst) (d : Nat) (x : ExprId) :
    s.fvar (d + 1) x = Sum.map Nat.succ id (s.fvar d x) := by
  cases s with
  | inst => rfl
  | close xs m =>
    simp only [fvar]
    split
    · next i h =>
      have ⟨hi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
      simp
      omega
    rfl

theorem bvar_eq_of_inputs (h : matchesInputs d u s₁ s₂)
    (hl : j < u.loose) (hj : InMask j u.looseMask) :
    s₁.bvar d j = s₂.bvar d j := by
  by_cases ht : j < d
  · rw [bvar_lt _ ht, bvar_lt _ ht]
  cases s₁ <;> cases s₂
  case inst.inst G₁ ls₁ G₂ ls₂ =>
    have hd := Nat.add_sub_of_le (Nat.le_of_not_lt ht)
    have ⟨he, hs⟩ := inputs_inst (j := j - d) h (hd.symm ▸ hl) (hd.symm ▸ hj)
    simp only [bvar, ite_eq_right ht, ← he]
    cases hv : FCtx.bound G₁ (j - d) with
    | some => rfl
    | none => rw [hs hv]
  case inst.close | close.inst => cases h
  case close.close => rfl

theorem fvar_eq_of_inputs (h : matchesInputs d u s₁ s₂) (x : ExprId) :
    s₁.fvar d x = s₂.fvar d x := by
  cases s₁ <;> cases s₂
  case inst.inst => rfl
  case inst.close | close.inst => cases h
  case close.close xs _ ys _ =>
    cases show xs = ys from eq_of_beq h
    rfl

theorem levels_eq_of_inputs (h : matchesInputs d u s₁ s₂) (hp : u.param) :
    s₁.levels = s₂.levels := by
  cases s₁ <;> cases s₂ <;> simp_all [matchesInputs, withPtrEq, levels]

end

def remember (s : Subst) (d : Nat) (e : ExprId) (i : Nat) (r : ExprId) :
    CheckM ExprId := fun t =>
  if h : i < t.replacements.size then
    .ok r { t with replacements := t.replacements.set i (.entry e d s r) }
  else .error () .empty

@[inline] def cached (s : @& Subst) (d : Nat) (e : ExprId) (u : Info)
    (rebuild : CheckM ExprId) : CheckM ExprId := do
  let i := e.idx &&& ((← get).replacements.size - 1)
  if let some (.entry x depth key v) := (← get).replacements[i]? then
    if x == e && depth == d && matchesInputs d u key s then return v
  s.remember d e i (← rebuild)

def rebuild (s : @& Subst) (d : Nat) (e : ExprId) : CheckM ExprId := do
  let st ← get
  let ⟨c, _hc⟩ ← (st.arena.get? e).attach
  s.cached d e c.info <| match _h : c.node with
    | .app f xs => do
      let f ← s.transform d f (s.rebuild d f)
      apps f (← xs.attach.mapM fun ⟨x, _⟩ => s.transform d x (s.rebuild d x))
    | .lam t b => do
      let t ← s.transform d t (s.rebuild d t)
      intern (.lam t (← s.transform (d + 1) b (s.rebuild (d + 1) b)))
    | .forallE t b => do
      let t ← s.transform d t (s.rebuild d t)
      intern (.forallE t (← s.transform (d + 1) b (s.rebuild (d + 1) b)))
    | .letE t v b => do
      let t ← s.transform d t (s.rebuild d t)
      let v ← s.transform d v (s.rebuild d v)
      intern (.letE t v (← s.transform (d + 1) b (s.rebuild (d + 1) b)))
    | .proj p i a => do intern (.proj p i (← s.transform d a (s.rebuild d a)))
    | .sort i => do intern (.sort (← s.instLevel i))
    | .const p ls => do intern (.const p (← ls.mapM s.instLevel))
    | _ => failure
termination_by e.idx
decreasing_by
  all_goals
    have hb := st.arenaWF.below _hc
    rw [_h] at hb
    simp only [ExprNode.Below] at hb
    grind

@[inline] def visit (s : Subst) (d : Nat) (e : ExprId) : CheckM ExprId :=
  s.transform d e (s.rebuild d e)

end Subst

@[inline] def instMany (args : Array ExprId) (e : ExprId) (ls : Array LevelId := #[]) :
    CheckM ExprId := do
  if args.isEmpty && ls.isEmpty then return e
  Subst.visit (.inst args ls) 0 e

def closeFVars (vars : Array ExprId) (e : ExprId) : CheckM ExprId := do
  let some x := vars[0]? | return e
  let i ← vars.foldlM (fun i v => do
    let .fvar .. ← node v | failure
    pure (min i v.idx)) x.idx
  Subst.visit (.close vars i) 0 e

end Metalean.Checker.Fast
