/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.State

@[expose] public section

namespace Metalean.Checker.Fast

def link (x p : ExprId) (h : p.idx < x.idx) : CheckM Unit :=
  modifyMemo x () (fun m => { m with repr := .some p }) (by
    intro _ _ q hq
    rw [CachedId.get?_some] at hq
    cases hq
    exact h)

def root (x : ExprId) : CheckM {r : ExprId // r.idx ≤ x.idx} := do
  let s ← get
  let ⟨m, hm⟩ ← s.localMemo[x.idx]?.attach
  match h : m.repr.get? with
  | none => return ⟨x, Nat.le_refl _⟩
  | some p =>
    have hp := s.parents _ m hm p h
    let ⟨r, hr⟩ ← root p
    have h := Nat.lt_of_le_of_lt hr hp
    if p != r then link x r h
    return ⟨r, Nat.le_of_lt h⟩
termination_by x.idx
decreasing_by exact hp

@[inline] def representative (x : ExprId) : CheckM ExprId := do
  let some p := (← memo x).repr.get? | return x
  if (← memo p).repr.get?.isNone then return p
  return (← root p).val

def merge (a b : ExprId) : CheckM Unit := do
  let x ← representative a
  let y ← representative b
  if h : x.idx < y.idx then link y x h
  else if h : y.idx < x.idx then link x y h

open Std.WP

set_option experimental.vcgen true

section

variable {R : ExprId → ExprId → Prop} {s₁ s₂ s₃ : Caches}

def Caches.Related (R : ExprId → ExprId → Prop) (s : Caches) : Prop :=
  ∀ i m, s.localMemo[i]? = some m → ∀ p, m.repr.get? = some p → R ⟨i⟩ p

structure Caches.Relinks (R : ExprId → ExprId → Prop) (s₂ s₁ : Caches) : Prop where
  arena : s₂.arena = s₁.arena
  imports : s₂.imports = s₁.imports
  replacements : s₂.replacements = s₁.replacements
  failed : s₂.failed = s₁.failed
  memo : ∀ (i : Nat) (m : Memo), s₂.localMemo[i]? = some m →
    ∃ m' : Memo, s₁.localMemo[i]? = some m' ∧ m = { m' with repr := m.repr }
  related : s₂.Related R

theorem Caches.Relinks.refl (h : s₁.Related R) : s₁.Relinks R s₁ :=
  ⟨rfl, rfl, rfl, rfl, fun _ m hm => ⟨m, hm, rfl⟩, h⟩

theorem Caches.Relinks.trans (h₂ : s₃.Relinks R s₂) (h₁ : s₂.Relinks R s₁) :
    s₃.Relinks R s₁ := by
  refine ⟨h₂.arena.trans h₁.arena, h₂.imports.trans h₁.imports,
    h₂.replacements.trans h₁.replacements, h₂.failed.trans h₁.failed, ?_, h₂.related⟩
  intro i m hm
  have ⟨m₂, hm₂, he₂⟩ := h₂.memo _ _ hm
  have ⟨m₁, hm₁, he₁⟩ := h₁.memo _ _ hm₂
  refine ⟨m₁, hm₁, he₂.trans ?_⟩
  rw [he₁]

theorem link_spec (x p : ExprId) (h : p.idx < x.idx) (post : Unit → Caches → Prop) :
    ⦃ fun s => s.Related R ∧ R x p ∧ ∀ s', Caches.Relinks R s' s → post () s' ⦄
    link x p h
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [link]
  rename_i hr hx hp m hm s' ha hi hs hf hms
  apply hp
  refine ⟨ha, hi, hs, hf, ?_, ?_⟩
  · intro i m' hm'
    rw [hms] at hm'
    split at hm'
    · subst i
      cases hm'
      exact ⟨m, hm, rfl⟩
    exact ⟨m', hm', rfl⟩
  intro i m' hm' q hq
  rw [hms] at hm'
  split at hm'
  · subst i
    cases hm'
    rw [CachedId.get?_some] at hq
    cases hq
    exact hx
  exact hr _ _ hm' _ hq

variable (he : Equivalence R)
include he

theorem root_spec (x : ExprId) (post : {r : ExprId // r.idx ≤ x.idx} → Caches → Prop) :
    ⦃ fun s => s.Related R ∧ ∀ r s', Caches.Relinks R s' s → R x r.val → post r s' ⦄
    root x
    ⦃ post; fun _ _ => True ⦄ := by
  induction x using (measure ExprId.idx).wf.induction with
  | h x ih =>
    have hstep (y : ExprId) (q : {r : ExprId // r.idx ≤ y.idx} → Caches → Prop) :=
      CheckM.spec_of_imp (y.idx < x.idx) fun hy => ih y hy q
    rw [root]
    vcgen [hstep, link_spec (R := R)]
    case vc1 hv hpost _ _ _ =>
      exact hpost _ _ (.refl hv) (he.refl x)
    case vc2 | vc3 => assumption
    case vc4 h' _ _ =>
      exact h'.related
    case vc5 hv _ m _ _ hm _ _ _ hr _ =>
      exact he.trans (hv _ _ m.property _ hm) hr
    case vc6 hv hpost m _ _ hm _ _ h₁ hr _ _ h₂ =>
      exact hpost _ _ (h₂.trans h₁) (he.trans (hv _ _ m.property _ hm) hr)
    case vc7 hv hpost m _ _ hm _ _ h₁ hr _ =>
      exact hpost _ _ h₁ (he.trans (hv _ _ m.property _ hm) hr)

theorem representative_spec (x : ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.Related R ∧ ∀ r s', Caches.Relinks R s' s → R x r → post r s' ⦄
    representative x
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [representative, root_spec he]
  · rename_i hv hp _ hm _ hr _ _ _
    exact hp _ _ (.refl hv) (hv _ _ hm _ hr)
  · assumption
  · rename_i hv hp _ hm _ hr _ _ _ _ _ h' h
    exact hp _ _ h' (he.trans (hv _ _ hm _ hr) h)
  rename_i hv hp _ _ _ _ _
  exact hp _ _ (.refl hv) (he.refl x)

theorem merge_spec (a b : ExprId) (post : Unit → Caches → Prop) :
    ⦃ fun s => s.Related R ∧ R a b ∧ ∀ s', Caches.Relinks R s' s → post () s' ⦄
    merge a b
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [merge, representative_spec he, link_spec (R := R)]
  · assumption
  · rename_i h _
    exact h.related
  · rename_i h _ _
    exact h.related
  · rename_i hab _ _ _ hx _ _ hy _
    exact he.trans (he.symm hy) (he.trans (he.symm hab) hx)
  · rename_i hp _ h₁ _ _ h₂ _ _ _ h₃
    exact hp _ (h₃.trans h₂ |>.trans h₁)
  · rename_i h _ _ _
    exact h.related
  · rename_i hab _ _ _ hx _ _ hy _ _
    exact he.trans (he.symm hx) (he.trans hab hy)
  · rename_i hp _ h₁ _ _ h₂ _ _ _ _ h₃
    exact hp _ (h₃.trans h₂ |>.trans h₁)
  rename_i hp _ h₁ _ _ h₂ _ _ _
  exact hp _ (h₂.trans h₁)

end

end Metalean.Checker.Fast
