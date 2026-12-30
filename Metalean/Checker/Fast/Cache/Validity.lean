/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Algorithm
public import Metalean.Checker.Fast.Cache.Equivalence
public import Metalean.Checker.Fast.Typing.Open

import Metalean.Injectivity.Inversion
import Metalean.Meta.Judgement
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena}
  {ρ : Nat → Option Nat} {Γ : Ctx ζ ℓ 0 n} {i j r : ExprId}

abbrev Caches.Claim :=
  ∀ {ζ : Sigs} {ℓ n : Nat}, LocalArena → Interpretation ζ → Env ζ → Ctx ζ ℓ 0 n →
    (Nat → Option Nat) → Prop

def Caches.Stable (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (P : Claim) : Prop :=
  ∀ ⦃ζ' : Sigs⦄ ⦃b : LocalArena⦄ ⦃D' : Interpretation ζ'⦄ ⦃E' : Env ζ'⦄ (pre : E.Prefix E'),
    b.Extends a → b.WF → D'.Extends pre.sigs D → E' ⊢ ok →
    ∀ {ℓ n : Nat} {Γ : Ctx ζ' ℓ 0 n} {ρ}, Locals b D' Γ ρ → E'[Γ] ⊢ ok → P b D' E' Γ ρ

namespace Caches.Stable

variable {P : Claim}

theorem mono {b : LocalArena} (h : Stable a D E P) (he : b.Extends a) :
    Stable b D E P :=
  fun {_ _ _ _} pre hb => h pre (hb.trans he)

theorem map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    (h : Stable a D₁ E₁ P) (pre : E₁.Prefix E₂) (he : D₂.Extends pre.sigs D₁) :
    Stable a D₂ E₂ P :=
  fun {_ _ _ _} pre' ha hb hd => h (pre.trans pre') ha hb (hd.trans he)

theorem apply (h : Stable a D E P) (ha : a.WF) (hE : E ⊢ ok)
    (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok) :
    P a D E Γ ρ :=
  h .refl (.refl _) ha (.refl _) hE hρ hΓ

end Caches.Stable

def ExprId.Reduces (i j : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {e t}, Denotes a D ρ 0 i e → E[Γ] ⊢ e : t →
    ∃ v, Denotes a D ρ 0 j v ∧ E[Γ] ⊢ e ≡ v : t

theorem ExprId.Reduces.refl (i : ExprId) : Caches.Stable a D E (Reduces i i) :=
  fun {_ _ _ _} _ _ _ _ _ {_ _ _ _} _ _ {_ _} hi ht => ⟨_, hi, ht⟩

theorem ExprId.Reduces.trans (h₁ : Caches.Stable a D E (Reduces i j))
    (h₂ : Caches.Stable a D E (Reduces j r)) : Caches.Stable a D E (Reduces i r) := by
  intro ζ' b D' E' pre hba hb hd hE ℓ n Γ ρ hρ hΓ e t hi ht
  have ⟨_, hj, he⟩ := h₁ pre hba hb hd hE hρ hΓ hi ht
  have ⟨_, hr, he'⟩ := h₂ pre hba hb hd hE hρ hΓ hj he.right
  exact ⟨_, hr, he.trans he'⟩

theorem ExprId.Reduces.of_equivalent (h : i.Equivalent a D E j)
    (hd : Caches.Stable a D E fun {_ ℓ n} b D' E' Γ ρ =>
      ∀ {e t}, Denotes b D' ρ 0 i e → E'[Γ] ⊢ e : t → ∃ v : Expr _ ℓ n, Denotes b D' ρ 0 j v) :
    Caches.Stable a D E (Reduces i j) := by
  intro ζ' b D' E' pre hba hb he hE ℓ n Γ ρ hρ hΓ e t hi ht
  have ⟨v, hv⟩ := hd pre hba hb he hE hρ hΓ hi ht
  exact ⟨v, hv, ((h.mono hba).map pre he).defeq hρ hi hv hE hΓ ht⟩

def ExprId.Infers (G : FCtx) (i t : ExprId) (check : Bool) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {e}, Opens a D E Γ ρ G i e →
    (check = false → ∃ u, E[Γ] ⊢ e : u) → ∃ u, Denotes a D ρ 0 t u ∧ E[Γ] ⊢ e : u

def ExprId.Checks (G : FCtx) (i t : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {e u}, Opens a D E Γ ρ G i e → Denotes a D ρ 0 t u →
    E[Γ] ⊢ u typ → E[Γ] ⊢ e : u

theorem ExprId.Checks.of_infers {G : FCtx} {t : ExprId}
    (hi : Caches.Stable a D E (i.Infers G r true))
    (heq : r.Equivalent a D E t) : Caches.Stable a D E (i.Checks G t) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e u ho ht _
  have ⟨_, hr, hv⟩ := hi pre he hb hd hE hρ hΓ ho nofun
  have ⟨_, hw⟩ := hv.regular
  exact .defeqDF (((heq.mono he).map pre hd).defeq hρ hr ht hE hΓ hw) hv

theorem ExprId.Checks.of_inputs {G₁ G₂ : FCtx} {t : ExprId} {u : Info}
    (h : Caches.Stable a D E (i.Checks G₁ t)) (hu : a.info i = some u)
    (hg : G₁.Agrees G₂ u) : Caches.Stable a D E (i.Checks G₂ t) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e v ho
  exact h pre he hb hd hE hρ hΓ (ho.of_inputs (he.info hu) hg.symm)

def ExprId.IsProp (i : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {t}, Denotes a D ρ 0 i t → E[Γ] ⊢ t typ → E[Γ] ⊢ t : .prop

def ExprId.IsUnitLike (i : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {t e₁ e₂}, Denotes a D ρ 0 i t → E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₂ : t →
    E[Γ] ⊢ e₁ ≡ e₂ : t

judgement Inferred.Valid (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (i : ExprId) :
    Inferred → Prop where

  ──────────────────── empty
  Inferred.Valid a D E i .empty

  ExprId.Linked a D i
  ExprId.Scoped a G.size i
  Caches.Stable a D E (ExprId.Infers G i t checked)
  ──────────────────── entry {G : FCtx} {t checked}
  Inferred.Valid a D E i (.entry G t checked)

  ExprId.Linked a D i
  ExprId.Scoped a G.size i
  Caches.Stable a D E (ExprId.Checks G i t)
  ──────────────────── against {G : FCtx} {t}
  Inferred.Valid a D E i (.against G t)

namespace Inferred.Valid

variable {x : Inferred} {G G₁ G₂ : FCtx} {u : Info} {t : ExprId}

theorem mono {b : LocalArena} (h : Valid a D E i x) (he : b.Extends a) :
    Valid b D E i x := by
  cases h with
  | empty => exact .empty
  | entry hi hs hd => exact .entry (hi.mono he) (hs.mono he) (hd.mono he)
  | against hi hs hd => exact .against (hi.mono he) (hs.mono he) (hd.mono he)

theorem map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    (h : Valid a D₁ E₁ i x) (pre : E₁.Prefix E₂) (he : D₂.Extends pre.sigs D₁) :
    Valid a D₂ E₂ i x := by
  cases h with
  | empty => exact .empty
  | entry hi hs hd => exact .entry (hi.map he) hs (hd.map pre he)
  | against hi hs hd => exact .against (hi.map he) hs (hd.map pre he)

theorem infers {checked check : Bool} (h : Valid a D E i (.entry G₁ t checked))
    (ha : a.WF) (hu : a.info i = some u) (hg : G₁.Agrees G₂ u) (hc : !check || checked) :
    ExprId.Linked a D i ∧ ExprId.Scoped a G₂.size i ∧
    Caches.Stable a D E (ExprId.Infers G₂ i t check) := by
  cases h with
  | entry hi hs hd =>
    refine ⟨hi, hs.of_inputs ha hi hu hg, ?_⟩
    intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e ho ht
    exact hd pre he hb hD hE hρ hΓ (ho.of_inputs (he.info hu) hg.symm)
      fun h => ht (by simpa [h] using hc)

theorem checks {same : FCtx → Bool} (h : Valid a D E i x) (ha : a.WF)
    (hu : a.info i = some u) (hg : ∀ xs, same xs → xs.Agrees G u)
    (hc : x.checkedAs same t) :
    ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
    Caches.Stable a D E (ExprId.Checks G i t) := by
  suffices ∃ (xs : FCtx) (r : ExprId), (t == r && same xs) ∧ ExprId.Linked a D i ∧
      ExprId.Scoped a xs.size i ∧ Caches.Stable a D E (ExprId.Checks xs i r) by
    have ⟨xs, r, hc, hi, hs, hd⟩ := this
    obtain ⟨rfl, hx⟩ : t = r ∧ same xs := by simpa using hc
    have hg := hg xs hx
    exact ⟨hi, hs.of_inputs ha hi hu hg, .of_inputs hd hu hg⟩
  cases h with
  | empty => cases hc
  | @entry xs r checked hi hs hd =>
    cases checked with
    | false => cases hc
    | true => exact ⟨xs, r, hc, hi, hs, .of_infers hd (.inl rfl)⟩
  | @against xs r hi hs hd => exact ⟨xs, r, hc, hi, hs, hd⟩

end Inferred.Valid

structure Memo.Valid (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (i : ExprId) (m : Memo) :
    Prop where
  type : Inferred.Valid a D E i m.type
  core : ∀ r, m.core.get? = some r → Caches.Stable a D E (i.Reduces r)
  normal : ∀ r, m.normal.get? = some r → Caches.Stable a D E (i.Reduces r)
  delta : ∀ r, m.delta.get? = some r → Caches.Stable a D E (i.Reduces r)
  prop : m.prop = some true → Caches.Stable a D E i.IsProp
  unit : m.unit = some true → Caches.Stable a D E i.IsUnitLike

theorem Memo.Valid.empty : Valid a D E i {} :=
  ⟨.empty, by simp, by simp, by simp, nofun, nofun⟩

theorem Memo.Valid.setCore {m : Memo} (h : Valid a D E i m)
    (hr : Caches.Stable a D E (i.Reduces r)) : Valid a D E i { m with core := .some r } :=
  ⟨h.type, by simpa using hr, h.normal, h.delta, h.prop, h.unit⟩

theorem Memo.Valid.setNormal {m : Memo} (h : Valid a D E i m)
    (hr : Caches.Stable a D E (i.Reduces r)) : Valid a D E i { m with normal := .some r } :=
  ⟨h.type, h.core, by simpa using hr, h.delta, h.prop, h.unit⟩

theorem Memo.Valid.mono {m : Memo} {b : LocalArena} (h : Valid a D E i m) (he : b.Extends a) :
    Valid b D E i m :=
  ⟨h.type.mono he, fun _ hr => (h.core _ hr).mono he, fun _ hr => (h.normal _ hr).mono he,
    fun _ hr => (h.delta _ hr).mono he, fun hp => (h.prop hp).mono he,
    fun hu => (h.unit hu).mono he⟩

theorem Memo.Valid.map {m : Memo} {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    (h : Valid a D₁ E₁ i m) (pre : E₁.Prefix E₂) (he : D₂.Extends pre.sigs D₁) :
    Valid a D₂ E₂ i m :=
  ⟨h.type.map pre he, fun _ hr => (h.core _ hr).map pre he,
    fun _ hr => (h.normal _ hr).map pre he, fun _ hr => (h.delta _ hr).map pre he,
    fun hp => (h.prop hp).map pre he, fun hu => (h.unit hu).map pre he⟩

structure Caches.Valid (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (s : Caches) : Prop where
  translations : s.ValidTranslations F
  memo : ∀ i m, s.localMemo[i]? = some m → Memo.Valid s.arena D E ⟨i⟩ m
  related : s.Related (ExprId.Equivalent s.arena D E)

variable {F : FEnv} {s s₁ s₂ : Caches}

theorem Caches.Valid.empty : Valid F D E .empty :=
  ⟨.empty _, by simp [Caches.empty], by simp [Related, Caches.empty]⟩

private theorem Caches.Valid.of_memo (ht : s.ValidTranslations F)
    (hm : ∀ i m, s.localMemo[i]? = some m → Memo.Valid s.arena D E ⟨i⟩ m ∧
      ∀ p, m.repr.get? = some p → ExprId.Equivalent s.arena D E ⟨i⟩ p) :
    Valid F D E s :=
  ⟨ht, fun i m h => (hm i m h).1, fun i m h => (hm i m h).2⟩

theorem Caches.Valid.extend (h : Valid F D E s₁) (he : Translation.Extends F s₂ s₁) :
    Valid F D E s₂ := by
  apply of_memo he.valid
  intro i m hm
  rcases he.caches.memo i m hm with hm | rfl
  · exact ⟨(h.memo i m hm).mono he.caches.arena,
      fun p hp => (h.related i m hm p hp).mono he.caches.arena⟩
  exact ⟨.empty, fun _ => nofun⟩

theorem Caches.Valid.mono (h : Valid F D E s₁) (he : s₂.Extends s₁) : Valid F D E s₂ :=
  h.extend (.of_caches he h.translations)

theorem Caches.Valid.of_subst (h : Valid F D E s₁) (he : Subst.Extends s₂ s₁) :
    Valid F D E s₂ :=
  h.extend (.of_subst he h.translations)

theorem Caches.Valid.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂} {G : FEnv}
    (h : Valid F D₁ E₁ s) (pre : E₁.Prefix E₂) (he : D₂.Extends pre.sigs D₁)
    (hf : G.Extends F) : Valid G D₂ E₂ s :=
  ⟨h.translations.mono hf.source hf.lookup, fun i m hm => (h.memo i m hm).map pre he,
    fun i m hm p hp => (h.related i m hm p hp).map pre he⟩

private theorem Caches.ValidTranslations.of_eq (h : s₁.ValidTranslations F)
    (ha : s₂.arena = s₁.arena) (hi : s₂.imports = s₁.imports)
    (hs : s₂.replacements = s₁.replacements) : s₂.ValidTranslations F := by
  constructor
  · simpa [ValidReplacements, hs, ha] using h.replacements
  simpa [hi, ha] using h.imports

theorem Caches.Valid.relink (h : Valid F D E s₁)
    (he : s₂.Relinks (ExprId.Equivalent s₁.arena D E) s₁) : Valid F D E s₂ := by
  refine ⟨h.translations.of_eq he.arena he.imports he.replacements, ?_, he.arena ▸ he.related⟩
  intro i m hm
  have ⟨m', hm', heq⟩ := he.memo _ _ hm
  rw [he.arena, heq]
  have hv := h.memo _ _ hm'
  exact ⟨hv.type, hv.core, hv.normal, hv.delta, hv.prop, hv.unit⟩

theorem Caches.Valid.modify {m m' : Memo} (h : Valid F D E s₁)
    (hm : s₁.localMemo[i.idx]? = some m) (hv : Memo.Valid s₁.arena D E i m')
    (hr : m'.repr = m.repr) (ha : s₂.arena = s₁.arena) (hi : s₂.imports = s₁.imports)
    (hs : s₂.replacements = s₁.replacements)
    (hu : ∀ j, s₂.localMemo[j]? = if j = i.idx then some m' else s₁.localMemo[j]?) :
    Valid F D E s₂ := by
  apply of_memo (h.translations.of_eq ha hi hs)
  intro j y hy
  rw [ha]
  rw [hu] at hy
  split at hy
  · subst j
    cases hy
    exact ⟨hv, fun p hp => h.related _ _ hm p (hr ▸ hp)⟩
  exact ⟨h.memo _ _ hy, h.related _ _ hy⟩

theorem Caches.Valid.failed (h : Valid F D E s) (f : Std.HashSet (ExprId × ExprId)) :
    Valid F D E { s with failed := f } :=
  ⟨h.translations.of_eq rfl rfl rfl, h.memo, h.related⟩

open Std.WP

set_option experimental.vcgen true

section

variable (F D E)

theorem Caches.Valid.modifyMemo_spec {α : Type} (i : ExprId) (r : α) (f : Memo → Memo)
    (h : ∀ m, m.Parent i.idx → (f m).Parent i.idx)
    (post : α → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ (∀ m, Memo.Valid s.arena D E i m →
      Memo.Valid s.arena D E i (f m) ∧ (f m).repr = m.repr) ∧
      ∀ s', Valid F D E s' → s'.arena = s.arena → post r s' ⦄
    modifyMemo i r f h
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  rename_i hv hmod hp m hm _ ha hi hs _ hu
  have ⟨hv', hr⟩ := hmod m (hv.memo _ _ hm)
  exact hp _ (hv.modify hm hv' hr ha hi hs hu) ha

variable (hE : E ⊢ ok)
include hE

theorem Caches.Valid.representative_spec (i : ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ ∀ r s', Valid F D E s' → s'.arena = s.arena →
      i.Equivalent s.arena D E r → post r s' ⦄
    representative i
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  exact (Fast.representative_spec (ExprId.Equivalent.equivalence hE) i post).le_wp s
    ⟨hv.related, fun r s' he hr => hp r s' (hv.relink he) he.arena hr⟩

theorem Caches.Valid.merge_spec (i j : ExprId) (post : Unit → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ i.Equivalent s.arena D E j ∧
      ∀ s', Valid F D E s' → s'.arena = s.arena → post () s' ⦄
    merge i j
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hi, hp⟩
  exact (Fast.merge_spec (ExprId.Equivalent.equivalence hE) i j post).le_wp s
    ⟨hv.related, hi, fun s' he => hp s' (hv.relink he) he.arena⟩

end

end Metalean.Checker.Fast
