/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Input
public import Metalean.Checker.Fast.Conversion.Cache
public import Metalean.Checker.Fast.Acceleration.Reduction

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Injectivity.Inversion
import Metalean.Meta.Judgement
import Metalean.Typing.Inversion
import Metalean.Typing.Telescope

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i j r t : ExprId}

variable {x t₁ t₂ b₁ b₂ r₁ r₂ : ExprId} {l : Nat} {mode m : Mode}
  {equal : ExprId → ExprId → Mode → CheckM Bool}

theorem Mode.Typed.lam {u e : Expr ζ ℓ n} {v : Expr ζ ℓ (n + 1)}
    (h : mode.Typed E Γ (.lam u v) e) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) :
    ∃ t, E[Γ] ⊢ u typ ∧ E[Γ.snoc u] ⊢ v : t ∧ E[Γ] ⊢ e : .forallE u t := by
  cases h with
  | types h _ =>
    have ⟨_, ht⟩ := h
    have ⟨_, _, _, hπ⟩ := ht.lam_inv
    exact False.elim (sort_ne_forallE hE hΓ _ _ hπ)
  | majors h _ hp _ =>
    have ⟨_, _, _, hπ⟩ := h.lam_inv
    exact False.elim (hp _ _ hπ)
  | terms h₁ h₂ | arguments h₁ h₂ =>
    have ⟨t, hu, hv, hπ⟩ := h₁.lam_inv
    exact ⟨t, hu, hv, hπ.conv h₂⟩

judgement ExprId.Binders (a : LocalArena) (i j t₁ b₁ t₂ b₂ : ExprId) : Mode → Prop where

  a.node? i = some (.forallE t₁ b₁)
  a.node? j = some (.forallE t₂ b₂)
  ──────────────────── forallE
  ExprId.Binders a i j t₁ b₁ t₂ b₂ .types

  a.node? i = some (.lam t₁ b₁)
  a.node? j = some (.lam t₂ b₂)
  ──────────────────── lam
  ExprId.Binders a i j t₁ b₁ t₂ b₂ .terms

theorem ExprId.Binders.mono (h : Binders a i j t₁ b₁ t₂ b₂ m) (he : b.Extends a) :
    Binders b i j t₁ b₁ t₂ b₂ m := by
  cases h with
  | forallE h₁ h₂ => exact .forallE (he.node h₁) (he.node h₂)
  | lam h₁ h₂ => exact .lam (he.node h₁) (he.node h₂)

theorem ExprId.Binders.domain (hb : Binders a i j t₁ b₁ t₂ b₂ m)
    (h : Caches.Realized a D E (i.Comparable j mode)) :
    Caches.Realized a D E (t₁.Comparable t₂ .types) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  have ⟨_, ht₁⟩ := ht.left
  have ⟨_, ht₂⟩ := ht.symm.left
  cases hb with
  | forallE h₁ h₂ =>
    obtain ⟨_, _, rfl, hd₁, _⟩ := hi.of_forallE h₁
    obtain ⟨_, _, rfl, hd₂, _⟩ := hj.of_forallE h₂
    exact ⟨_, _, _, _, hρ, hΓ, _, _, hd₁, hd₂, .types ht₁.forallE_inv.1 ht₂.forallE_inv.1⟩
  | lam h₁ h₂ =>
    obtain ⟨_, _, rfl, hd₁, _⟩ := hi.of_lam h₁
    obtain ⟨_, _, rfl, hd₂, _⟩ := hj.of_lam h₂
    have ⟨_, hu₁, _, _⟩ := ht₁.lam_inv
    have ⟨_, hu₂, _, _⟩ := ht₂.lam_inv
    exact ⟨_, _, _, _, hρ, hΓ, _, _, hd₁, hd₂, .types hu₁ hu₂⟩

private theorem Subst.Applies.openBinder {v : Expr ζ ℓ (n + 1)}
    (hs : Applies a (.inst #[x] #[]) 0 b₁ r₁) (ha : a.WF)
    (hx : a.node? x = some (.fvar l t₁)) (hf : x.FreshFor a l i)
    (hn : a.node? i = some (.lam t₂ b₁) ∨ a.node? i = some (.forallE t₂ b₁))
    (hv : ExprId.Denotes a D ρ 1 b₁ v) :
    ExprId.Denotes a D (Locals.bind a ρ x l n) 0 r₁ v :=
  hs.bind ha hx Locals.bind_self (hv.enter ha hx (hf.binder ha hn).2 n)

theorem ExprId.Binders.bodies (hb : Binders a i j t₁ b₁ t₂ b₂ m)
    (ha : a.WF) (hE : E ⊢ ok) (h : Caches.Realized a D E (i.Comparable j mode))
    (hd : t₁.Equivalent a D E t₂) (hx : a.node? x = some (.fvar l t₁))
    (hf₁ : x.FreshFor a l i) (hf₂ : x.FreshFor a l j)
    (hs₁ : Subst.Applies a (.inst #[x] #[]) 0 b₁ r₁)
    (hs₂ : Subst.Applies a (.inst #[x] #[]) 0 b₂ r₂) :
    Caches.Realized a D E (r₁.Comparable r₂ m) ∧
    ∀ {b}, b.Extends a → r₁.Equivalent b D E r₂ → i.Equivalent b D E j := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  cases hb with
  | forallE h₁ h₂ =>
    obtain ⟨_, _, rfl, hu₁, hv₁⟩ := hi.of_forallE h₁
    obtain ⟨_, _, rfl, hu₂, hv₂⟩ := hj.of_forallE h₂
    have ⟨_, ht₁⟩ := ht.left
    have ⟨_, ht₂⟩ := ht.symm.left
    have ⟨⟨_, hd₁⟩, ⟨_, hc₁⟩⟩ := ht₁.forallE_inv
    have ⟨_, ⟨_, hc₂⟩⟩ := ht₂.forallE_inv
    have hd := hd.defeq hρ hu₁ hu₂ hE hΓ hd₁
    have hρ' := hρ.enter ha hx hu₁
    have hΓ' := hΓ.snoc ⟨_, hd₁⟩
    have hr₁ := hs₁.openBinder ha hx hf₁ (.inr h₁) hv₁
    have hr₂ := hs₂.openBinder ha hx hf₂ (.inr h₂) hv₂
    refine ⟨⟨_, _, _, _, hρ', hΓ', _, _, hr₁, hr₂,
      .types ⟨_, hc₁⟩ ⟨_, hd.symm.snocConv hc₂⟩⟩, ?_⟩
    intro b _ heq
    arena_mono b at hρ' hr₁ hr₂ hρ hi hj
    have hc := heq.defeq hρ' hr₁ hr₂ hE hΓ' hc₁
    exact .of_defeq hρ hΓ hi hj (.forallEDF hd hc (hd.snocConv hc))
  | lam h₁ h₂ =>
    obtain ⟨_, _, rfl, hu₁, hv₁⟩ := hi.of_lam h₁
    obtain ⟨_, _, rfl, hu₂, hv₂⟩ := hj.of_lam h₂
    have ⟨_, ⟨_, hd₁⟩, hc₁, ht₂⟩ := ht.lam hE hΓ
    have ⟨_, _, hc₂, hπ⟩ := ht₂.lam_inv
    have ⟨_, he, _⟩ := hπ.forallE_inj hE hΓ
    have hd := hd.defeq hρ hu₁ hu₂ hE hΓ hd₁
    have hρ' := hρ.enter ha hx hu₁
    have hΓ' := hΓ.snoc ⟨_, hd₁⟩
    have hr₁ := hs₁.openBinder ha hx hf₁ (.inl h₁) hv₁
    have hr₂ := hs₂.openBinder ha hx hf₂ (.inl h₂) hv₂
    refine ⟨⟨_, _, _, _, hρ', hΓ', _, _, hr₁, hr₂,
      .terms hc₁ (he.symm.conv (hd.symm.snocConv hc₂))⟩, ?_⟩
    intro b _ heq
    arena_mono b at hρ' hr₁ hr₂ hρ hi hj
    have hc := heq.defeq hρ' hr₁ hr₂ hE hΓ' hc₁
    exact .of_defeq hρ hΓ hi hj (TypeEq.lam_congr (.ofDefEq hd) hc)

theorem ExprId.Comparable.eta (ha : a.WF) (hE : E ⊢ ok)
    (h : Caches.Realized a D E (i.Comparable j mode))
    (hn : a.node? i = some (.lam t b₁)) (hx : a.node? x = some (.fvar l t))
    (hf₁ : x.FreshFor a l i) (hf₂ : x.FreshFor a l j)
    (hs : Subst.Applies a (.inst #[x] #[]) 0 b₁ r₁)
    (hr : ∃ u, a.node? j = some u ∧ a.node? r₂ = some (u.apps j #[x])) :
    Caches.Realized a D E (r₁.Comparable r₂ .terms) ∧
    ∀ {b}, b.Extends a → r₁.Equivalent b D E r₂ → i.Equivalent b D E j := by
  have ⟨_, n, Γ, ρ, hρ, hΓ, _, e, hi, hj, ht⟩ := h
  obtain ⟨u, _, rfl, hu, hv⟩ := hi.of_lam hn
  have ⟨_, ⟨_, hd⟩, hc, he⟩ := ht.lam hE hΓ
  have ⟨_, hc'⟩ := hc.regular
  have hη := Defeq.eta hd hc' (hd.wk u) (by simpa [Expr.wk] using he.wk u) he
  have hρ' := hρ.enter ha hx hu
  have hΓ' := hΓ.snoc ⟨_, hd⟩
  have hr₁ := hs.openBinder ha hx hf₁ (.inl hn) hv
  have hr₂ : Denotes a D (Locals.bind a ρ x l n) 0 r₂ (.app e.wk (.var (Fin.last n))) :=
    (ExprId.Denotes.apps_list (xs := #[x]) (es := [.var (Fin.last n)])
      (hj.enter ha hx hf₂ n).wk hr (.cons (.fvar _ hx Locals.bind_self (by simp)) .nil))
  have happ := Ctx.pi_applyBound (Δ := .snoc .nil u) hΓ' he
  refine ⟨⟨_, _, _, _, hρ', hΓ', _, _, hr₁, hr₂, .terms hc happ⟩, ?_⟩
  intro b _ heq
  arena_mono b at hρ' hr₁ hr₂ hρ hi hj
  have hr := heq.defeq hρ' hr₁ hr₂ hE hΓ' hc
  exact .of_defeq hρ hΓ hi hj ((Defeq.lamDF hd hc' hc' hr hr).trans hη)

theorem Caches.Valid.mkFVar_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (t : ExprId) (used : UInt64) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ ∀ x s', s'.Valid F D E → s'.arena.Extends s.arena →
      ∀ l, s'.arena.node? x = some (.fvar l t) →
      (∀ i u, s.arena.info i = some u → (∀ k, u.localMask.toNat.testBit k →
        used.toNat.testBit k) → x.FreshFor s'.arena l i) → post x s' ⦄
    mkFVar t used
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  rename_i hv hp _ _ x _ he _ hx hf
  refine hp _ _ (hv.mono he) he.arena _ hx ?_
  intro i u hu hm
  apply ExprId.FreshFor.mono _ he.arena hu
  intro v h
  cases Option.some.inj (h.symm.trans hu)
  rcases hf with hf | hf
  · exact .inl ((LocalArena.lt_of_info hu).trans_le hf)
  rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_false_iff] at hf
  exact .inr (Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (hf.1.symm.trans (hm _ e)))

theorem Caches.Valid.apps_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (i x : ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ ∀ r s', s'.Valid F D E → s'.arena.Extends s.arena →
      (∃ u, s'.arena.node? i = some u ∧ s'.arena.node? r = some (u.apps i #[x])) → post r s' ⦄
    apps i #[x]
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen
  case vc1 h => contradiction
  case vc2 hv hp _ _ hi _ s' he hr =>
    arena_mono s' at hv hi
    exact hp _ _ hv he.arena ⟨_, hi, hr⟩

private theorem Compares.transfer {comp : CheckM Bool} {s : Caches} {post : Bool → Caches → Prop}
    (hc : Compares F D E r₁ r₂ m comp) (hv : s.Valid F D E) (he : s.arena.Extends a)
    (hp : ∀ v s', s'.Valid F D E → s'.arena.Extends a →
      (v = true → i.Equivalent s'.arena D E j) → post v s')
    (h : Caches.Realized s.arena D E (r₁.Comparable r₂ m) ∧
      ∀ {b}, b.Extends s.arena → r₁.Equivalent b D E r₂ → i.Equivalent b D E j) :
    wp comp post (fun _ _ => True) s := by
  refine (hc post).le_wp s ⟨hv, h.1, ?_⟩
  intro v s' hv he' heq
  exact hp _ _ hv (by arena_mono) fun hb => h.2 he' (heq hb)

variable (hE : E ⊢ ok) (hc : ∀ i j m, Compares F D E i j m (equal i j m))

include hE hc in
theorem isDefEqCore.binders_spec (i j : ExprId) (mode m : Mode) (t₁ b₁ t₂ b₂ : ExprId) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E (i.Comparable j mode) ∧
        ExprId.Binders a i j t₁ b₁ t₂ b₂ m)
      (fun v a => v = true → i.Equivalent a D E j) (do
        unless ← equal t₁ t₂ .types do return false
        let x ← mkFVar t₁ ((← info i).localMask ||| (← info j).localMask)
        return ← equal (← instMany #[x] b₁) (← instMany #[x] b₂) m) := by
  intro post
  constructor
  intro s ⟨hv, ⟨h, hb⟩, hp⟩
  have hd := hc t₁ t₂ .types
  unfold Compares CheckM.Spec at hd
  vcgen -errorOnMissingSpec [hd, Caches.Valid.mkFVar_spec F D E, Caches.Valid.instMany_spec F D E]
  all_goals try assumption
  case vc2 => exact hb.domain h
  case vc6 heq hq _ hu₁ _ hu₂ _ _ _ _ hx hf _ _ _ _ hs₁ _ s₄ hv₄ _ hs₂ =>
    have heq := heq hq
    have hf₁ := hf _ _ hu₁ fun _ h => by simp [h]
    have hf₂ := hf _ _ hu₂ fun _ h => by simp [h]
    arena_mono s₄ at hb h heq hx hf₁ hf₂ hs₁
    apply (hc _ _ m).transfer hv₄ (by arena_mono) hp
    exact hb.bodies s₄.arenaWF hE h heq hx hf₁ hf₂ hs₁ hs₂
  case vc7 hv he _ _ => exact hp false _ hv he nofun

include hE hc in
theorem isDefEqCore.eta_left_spec (i j : ExprId) (mode : Mode) (t v : ExprId) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E (i.Comparable j mode) ∧ a.node? i = some (.lam t v))
      (fun b a => b = true → i.Equivalent a D E j) (do
        let x ← mkFVar t ((← info i).localMask ||| (← info j).localMask)
        return ← equal (← instMany #[x] v) (← apps j #[x]) .terms) := by
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  vcgen -errorOnMissingSpec [Caches.Valid.mkFVar_spec F D E, Caches.Valid.instMany_spec F D E,
    Caches.Valid.apps_spec F D E]
  all_goals try assumption
  case vc4 hu₁ _ hu₂ _ _ _ _ hx hf _ _ _ _ hs _ s₃ hv₃ _ hr =>
    have hf₁ := hf _ _ hu₁ fun _ h => by simp [h]
    have hf₂ := hf _ _ hu₂ fun _ h => by simp [h]
    arena_mono s₃ at h hn hx hf₁ hf₂ hs
    apply (hc _ _ .terms).transfer hv₃ (by arena_mono) hp
    exact ExprId.Comparable.eta s₃.arenaWF hE h hn hx hf₁ hf₂ hs hr

include hE hc in
theorem isDefEqCore.eta_right_spec (i j : ExprId) (mode : Mode) (t v : ExprId) :
    CheckM.Spec F D E
      (fun a => Caches.Realized a D E (i.Comparable j mode) ∧ a.node? j = some (.lam t v))
      (fun b a => b = true → i.Equivalent a D E j) (do
        let x ← mkFVar t ((← info i).localMask ||| (← info j).localMask)
        return ← equal (← apps i #[x]) (← instMany #[x] v) .terms) := by
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  vcgen -errorOnMissingSpec [Caches.Valid.mkFVar_spec F D E, Caches.Valid.instMany_spec F D E,
    Caches.Valid.apps_spec F D E]
  all_goals try assumption
  case vc4 hu₁ _ hu₂ _ _ _ _ hx hf _ _ _ _ hr _ s₃ hv₃ _ hs =>
    have hf₁ := hf _ _ hu₁ fun _ h => by simp [h]
    have hf₂ := hf _ _ hu₂ fun _ h => by simp [h]
    have ⟨_, hu, hn'⟩ := hr
    arena_mono s₃ at h hn hx hf₁ hf₂ hu hn'
    have h' := ExprId.Comparable.eta s₃.arenaWF hE (ExprId.Comparable.symm h)
      hn hx hf₂ hf₁ hs ⟨_, hu, hn'⟩
    exact (hc _ _ .terms).transfer hv₃ (by arena_mono) hp
      ⟨ExprId.Comparable.symm h'.1, fun he heq => (h'.2 he heq.symm).symm⟩

end

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i j r t : ExprId}

variable {x w : ExprId} {l k p nf : Nat} {isProp isUnitLike : ExprId → CheckM Bool}

theorem ExprId.IsUnitLike.of_prop (h : Caches.Stable a D E i.IsProp) :
    Caches.Stable a D E i.IsUnitLike := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ _ _ _ hi h₁ h₂
  exact .proofIrrel (h pre he hb hd hE hρ hΓ hi h₁.regular) h₁ h₂

theorem ExprId.IsType.forallE (ha : a.WF) (h : Caches.Realized a D E i.IsType)
    (hn : a.node? i = some (.forallE t w)) (hx : a.node? x = some (.fvar l t))
    (hf : x.FreshFor a l i) (hs : Subst.Applies a (.inst #[x] #[]) 0 w r) :
    Caches.Realized a D E r.IsType := by
  have ⟨_, _, _, _, hρ, hΓ, _, hi, _, ht⟩ := h
  obtain ⟨_, _, rfl, hu, hv⟩ := hi.of_forallE hn
  have ⟨hd, hc⟩ := ht.forallE_inv
  have hr := hs.openBinder ha hx hf (.inr hn) hv
  exact ⟨_, _, _, _, hρ.enter ha hx hu, hΓ.snoc hd, _, hr, hc⟩

theorem ExprId.IsUnitLike.forallE
    (hn : a.node? i = some (.forallE t w)) (hx : a.node? x = some (.fvar l t))
    (hf : x.FreshFor a l i) (hs : Subst.Applies a (.inst #[x] #[]) 0 w r)
    (h : Caches.Stable a D E r.IsUnitLike) :
    Caches.Stable a D E i.IsUnitLike := by
  have ⟨_, hd⟩ := LocalArena.info_of_node hn
  intro ζ' b D' E' pre he hb hd' hE ℓ n Γ ρ hρ hΓ _ _ _ hi h₁ h₂
  arena_mono b at hn hx hs hf
  obtain ⟨u, _, rfl, hu, hv⟩ := hi.of_forallE hn
  have ⟨_, ht⟩ := h₁.regular
  have ⟨⟨_, hd₁⟩, ⟨_, hc⟩⟩ := ht.forallE_inv
  have hr := hs.openBinder hb hx hf (.inr hn) hv
  have hΓ' := hΓ.snoc ⟨_, hd₁⟩
  have heq := h pre he hb hd' hE (hρ.enter hb hx hu) hΓ' hr
    (Ctx.pi_applyBound (Δ := .snoc .nil u) hΓ' h₁)
    (Ctx.pi_applyBound (Δ := .snoc .nil u) hΓ' h₂)
  have hη₁ := Defeq.eta hd₁ hc (hd₁.wk u) (by simpa [Expr.wk] using h₁.wk u) h₁
  have hη₂ := Defeq.eta hd₁ hc (hd₁.wk u) (by simpa [Expr.wk] using h₂.wk u) h₂
  exact hη₁.symm.trans ((Defeq.lamDF hd₁ hc hc heq heq).trans hη₂)

theorem ExprId.IsType.project (ha : a.WF) (hE : E ⊢ ok)
    (h : Caches.Realized a D E i.IsType) (hx : a.node? x = some (.fvar l i))
    (hf : x.FreshFor a l i) (hp : Caches.Stable a D E (x.Projects k i r)) :
    Caches.Realized a D E r.IsType := by
  have ⟨_, n, _, _, hρ, hΓ, _, hi, _, ht⟩ := h
  have hρ' := hρ.enter ha hx hi
  have hΓ' := hΓ.snoc ⟨_, ht⟩
  have ⟨_, hr, hv⟩ := hp.apply ha hE hρ' hΓ' (.fvar (Fin.last n) hx Locals.bind_self (by simp))
    (hi.enter ha hx hf n).wk ht.varLast
  exact ⟨_, _, _, _, hρ', hΓ', _, hr, hv.regular⟩

def ExprId.UnitField (i : ExprId) (k : Nat) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {u e v z}, Denotes a D ρ 0 i u → E[Γ] ⊢ e : u → E[Γ] ⊢ .proj k e : v →
    E[Γ] ⊢ z : v → E[Γ] ⊢ .proj k e ≡ z : v

theorem ExprId.UnitField.of_project (hx : a.node? x = some (.fvar l i))
    (hf : i.idx < x.idx) (hp : Caches.Stable a D E (x.Projects k i r))
    (h : Caches.Stable a D E r.IsUnitLike) :
    Caches.Stable a D E (i.UnitField k) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ u e v z hu ht hp₁ hp₂
  have ⟨_, hd₁⟩ := ht.regular
  have hx := he.node hx
  have hρ' := hρ.enter hb hx hu
  have hΓ' := hΓ.snoc ⟨_, hd₁⟩
  have ⟨w, hw, hp'⟩ := hp pre he hb hd hE hρ' hΓ' (.fvar (Fin.last n) hx Locals.bind_self (by simp))
    (hu.enter hb hx (fun _ _ => .inl hf) n).wk hd₁.varLast
  have ⟨_, hw'⟩ := hp'.regular
  have hρ'' := hρ'.snoc_of_maps (u := w) hρ'.separated (.wk fun _ _ => id) fun _ _ => .inl
  have heq := h pre he hb hd hE hρ'' (hΓ'.snoc ⟨_, hw'⟩) hw.wk (hp'.wk w) hw'.varLast
  have hσ := SubstEq.extend (t := u) (e₁ := e) (e₂ := e) (by simpa using ht) (SubstWF.id hΓ)
  have hp'' : E'[Γ] ⊢ .proj k e : w.subst (Metalean.Subst.id.extend e) := by
    simpa using hp'.substitution hσ.left
  have hv := Defeq.uniqTy hE hΓ hp₁ hp''
  have hσ' := SubstEq.extend (t := w) (hv.conv hp₂) hσ
  exact hv.symm.conv (by simpa [Expr.wk_subst_extend] using heq.substitution hσ'.left)

theorem Caches.Realized.isType_mono (h : Realized a D E i.IsType) (he : b.Extends a) :
    Realized b D E i.IsType := by
  have ⟨_, _, _, _, hρ, hΓ, ht⟩ := h
  exact ⟨_, _, _, _, hρ.mono he, hΓ, ht.mono he⟩

theorem ExprId.IsUnitLike.structure {f : ExprId} {xs : Array ExprId} {ls : Array LevelId}
    {q r : Nat} {I : FInductive} {c : FConst} (hw : D.WF F E) (hf : F.Fields D)
    (hs : Spine a i f xs) (hn : a.node? f = some (.const p ls)) (hi : F.inductive? p = some I)
    (hη : I.hasEta) (hc : I.ctors[0]? = some q)
    (hd : F.get? q = some c) (he : c.entry = .ctor r nf)
    (ht : Caches.Realized a D E i.IsType)
    (hu : ∀ j < nf, ∃ k, D.field p j = some k ∧ Caches.Stable a D E (i.UnitField k)) :
    Caches.Stable a D E i.IsUnitLike := by
  have h := hs.struct_ext hw hf hn hi hη hc hd he ht
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ _ _ _ hi h₁ h₂
  refine h pre he hb hd hE hρ hΓ hi h₁ h₂ ?_
  intro j hj _ hk _ hp₁ hp₂
  have ⟨_, hk', h⟩ := hu j hj
  cases Option.some.inj ((hd.field _ _ _ hk').symm.trans hk)
  exact h pre he hb hd hE hρ hΓ hi h₁ hp₁ hp₂

variable (hw : D.WF F E) (hf : F.Fields D)
  (hp : Detects F D E ExprId.IsProp isProp) (hu : Detects F D E ExprId.IsUnitLike isUnitLike)

include hw hf hu in
theorem unitLikeCore.fields_spec (p nf : Nat) (w : ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E w.IsType)
      (fun b a => b = true → ∀ i < nf, ∃ k, D.field p i = some k ∧
        Caches.Stable a D E (w.UnitField k)) (do
        let x ← fresh w
        for i in [:nf] do
          unless ← isUnitLike (← projType F p i x w) do return false
        return true) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have hproj := projType_spec hw hf
  unfold CheckM.Spec at hproj
  unfold Detects CheckM.Spec at hu
  vcgen [hu, hproj] invariants
  | inv1 => by
    rename_i b _ _ _
    exact fun pref _ _ s' => s'.Valid F D E ∧ s'.arena.Extends b.arena ∧
      ∀ i ∈ pref, ∃ k, D.field p i = some k ∧ Caches.Stable s'.arena D E (w.UnitField k)
  all_goals try assumption
  case vc1 he _ _ => exact hv.mono he
  case vc2 => exact .refl _
  case vc3 h => cases h
  case vc5 => exact h.isType_mono (by arena_mono)
  case vc7 b _ hx _ _ _ _ _ _ _ _ _ ih _ s₃ _ _ hp =>
    have ⟨_, _, hp⟩ := hp
    have hlt := b.arenaWF.nodeBelow hx
    arena_mono s₃ at h hx
    exact ExprId.IsType.project s₃.arenaWF hw.env h hx (fun _ _ => .inl hlt) hp
  case vc9 => arena_mono
  case vc10 b _ hx _ _ _ _ _ _ _ _ _ ih _ _ _ _ hp _ s₄ _ _ hu hz _ hj =>
    rcases List.mem_append.mp hj with hj | hj
    · have ⟨_, hj, hs⟩ := ih _ hj
      exact ⟨_, hj, hs.mono (by arena_mono)⟩
    cases List.mem_singleton.mp hj
    have ⟨_, hk, hp⟩ := hp
    have hlt := b.arenaWF.nodeBelow hx
    arena_mono s₄ at hx hp
    exact ⟨_, hk, ExprId.UnitField.of_project hx hlt hp (hu hz)⟩
  case vc11 hv _ _ _ => exact hq _ _ hv (by arena_mono) nofun
  case vc12 hv _ ih =>
    exact hq true _ hv (by arena_mono) fun _ i hi => ih i (by simpa using hi)

include hw hf hp hu in
theorem unitLikeCore_spec :
    Detects F D E ExprId.IsUnitLike (unitLikeCore F isProp isUnitLike) := by
  intro w post
  constructor
  intro s ⟨hv, h, hq⟩
  unfold unitLikeCore
  unfold Detects CheckM.Spec at hp hu
  vcgen -errorOnMissingSpec [hp, hu, Caches.Valid.mkFVar_spec F D E,
    Caches.Valid.instMany_spec F D E, -fresh_spec]
  all_goals try assumption
  case vc3 hv he hp h => exact hq _ _ hv he fun _ => ExprId.IsUnitLike.of_prop (hp h)
  case vc7 hn _ _ he _ hi _ _ _ _ _ hx hfr _ s₃ _ _ hs =>
    have hfr := hfr _ _ hi fun _ => id
    arena_mono s₃ at h hn hx hfr
    exact ExprId.IsType.forallE s₃.arenaWF h (he ▸ hn) hx hfr hs
  case vc8 hn _ _ he _ hi _ _ _ _ _ hx hfr _ _ _ _ hs _ s₄ hv _ hu =>
    have hfr := hfr _ _ hi fun _ => id
    arena_mono s₄ at hn hx hfr hs
    exact hq _ _ hv (by arena_mono) fun h => ExprId.IsUnitLike.forallE (he ▸ hn) hx hfr hs (hu h)
  case vc9 | vc11 | vc12 => exact hq false _ (by assumption) (by assumption) nofun
  case vc10 s₁ hv he₁ _ _ _ _ _ _ _ _ _ hs p _ hn _ hi hη _ hc hd _ n he =>
    have hs' := (unitLikeCore.fields_spec hw hf hu p n w post).le_wp s₁
    rw [MonadicWP.wp_bind_eq] at hs'
    refine hs' ⟨hv, h.isType_mono he₁, ?_⟩
    intro _ s₂ hv _ hu
    arena_mono s₂ at hs hn h
    exact hq _ _ hv (by arena_mono) fun h' =>
      ExprId.IsUnitLike.structure hw hf hs hn hi hη hc hd he h (hu h')

end

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i j r t : ExprId}

variable {mode : Mode} {x y t₁ t₂ : ExprId}

theorem Mode.Typed.reduced {e₁ e₂ e₁' e₂' t₁ t₂ : Expr ζ ℓ n}
    (h : mode.Typed E Γ e₁ e₂) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h₁ : E[Γ] ⊢ e₁ ≡ e₁' : t₁) (h₂ : E[Γ] ⊢ e₂ ≡ e₂' : t₂) :
    mode.Typed E Γ e₁' e₂' := by
  have f₁ {t} (ht : E[Γ] ⊢ e₁ : t) := (Defeq.retype hE hΓ h₁ ht).right
  have f₂ {t} (ht : E[Γ] ⊢ e₂ : t) := (Defeq.retype hE hΓ h₂ ht).right
  cases h with
  | types h₁ h₂ =>
    have ⟨_, h₁⟩ := h₁
    have ⟨_, h₂⟩ := h₂
    exact .types ⟨_, f₁ h₁⟩ ⟨_, f₂ h₂⟩
  | terms h₁ h₂ => exact .terms (f₁ h₁) (f₂ h₂)
  | arguments h₁ h₂ => exact .arguments (f₁ h₁) (f₂ h₂)
  | majors h₁ h₂ n₁ n₂ => exact .majors (f₁ h₁) (f₂ h₂) n₁ n₂

theorem ExprId.Comparable.reduced (h : Caches.Realized a D E (i.Comparable j mode))
    (ha : a.WF) (hE : E ⊢ ok)
    (h₁ : Caches.Stable a D E (i.Reduces x)) (h₂ : Caches.Stable a D E (j.Reduces y)) :
    Caches.Realized a D E (x.Comparable y mode) ∧
    ∀ {b}, b.Extends a → x.Equivalent b D E y → i.Equivalent b D E j := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  have ⟨_, ht₁⟩ := ht.left
  have ⟨_, ht₂⟩ := ht.symm.left
  have ⟨_, hx, h₁⟩ := h₁.apply ha hE hρ hΓ hi ht₁
  have ⟨_, hy, h₂⟩ := h₂.apply ha hE hρ hΓ hj ht₂
  refine ⟨⟨_, _, _, _, hρ, hΓ, _, _, hx, hy, ht.reduced hE hΓ h₁ h₂⟩, ?_⟩
  intro b he heq
  have hi := ExprId.Equivalent.of_defeq hρ hΓ hi hx h₁
  have hj := ExprId.Equivalent.of_defeq hρ hΓ hy hj h₂.symm
  arena_mono b at hi hj
  exact hi.trans hE heq |>.trans hE hj

def ExprId.SameType (i j t : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∃ e₁ e₂ u, Denotes a D ρ 0 i e₁ ∧ Denotes a D ρ 0 j e₂ ∧
    Denotes a D ρ 0 t u ∧ E[Γ] ⊢ e₁ : u ∧ E[Γ] ⊢ e₂ : u

theorem ExprId.SameType.mono (h : Caches.Realized a D E (i.SameType j t))
    (he : b.Extends a) : Caches.Realized b D E (i.SameType j t) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, hi, hj, ht, h₁, h₂⟩ := h
  exact ⟨_, _, _, _, hρ.mono he, hΓ, _, _, _, hi.mono he, hj.mono he, ht.mono he, h₁, h₂⟩

theorem ExprId.SameType.symm (h : Caches.Realized a D E (i.SameType j t)) :
    Caches.Realized a D E (j.SameType i t) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, hi, hj, ht, h₁, h₂⟩ := h
  exact ⟨_, _, _, _, hρ, hΓ, _, _, _, hj, hi, ht, h₂, h₁⟩

theorem ExprId.SameType.isType (h : Caches.Realized a D E (i.SameType j t)) :
    Caches.Realized a D E t.IsType := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, _, _, ht, h₁, _⟩ := h
  exact ⟨_, _, _, _, hρ, hΓ, _, ht, h₁.regular⟩

theorem ExprId.SameType.unitLike (h : Caches.Realized a D E (i.SameType j t))
    (ha : a.WF) (hE : E ⊢ ok) (hu : Caches.Stable a D E t.IsUnitLike) :
    i.Equivalent a D E j := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, hi, hj, ht, h₁, h₂⟩ := h
  exact .of_defeq hρ hΓ hi hj (hu.apply ha hE hρ hΓ ht h₁ h₂)

theorem ExprId.SameType.reduced (h : Caches.Realized a D E (i.SameType j t))
    (ha : a.WF) (hE : E ⊢ ok) (hr : Caches.Stable a D E (t.Reduces r)) :
    Caches.Realized a D E (i.SameType j r) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, hi, hj, ht, h₁, h₂⟩ := h
  have ⟨_, hty⟩ := h₁.regular
  have ⟨_, hr, heq⟩ := hr.apply ha hE hρ hΓ ht hty
  exact ⟨_, _, _, _, hρ, hΓ, _, _, _, hi, hj, hr, .defeqDF heq h₁, .defeqDF heq h₂⟩

theorem ExprId.SameType.eta (h : Caches.Realized a D E (i.SameType j t))
    (ha : a.WF) (hE : E ⊢ ok) (hr : Caches.Stable a D E (j.Eta t r)) :
    Caches.Realized a D E (i.Comparable r .terms) ∧
    ∀ {b}, b.Extends a → i.Equivalent b D E r → i.Equivalent b D E j := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, hi, hj, ht, h₁, h₂⟩ := h
  have ⟨_, hr, he⟩ := hr.apply ha hE hρ hΓ hj ht h₂
  refine ⟨⟨_, _, _, _, hρ, hΓ, _, _, hi, hr, .terms h₁ he.right⟩, ?_⟩
  intro b hb heq
  exact heq.trans hE ((ExprId.Equivalent.of_defeq hρ hΓ hr hj he.symm).mono hb)

theorem ExprId.SameType.applyBound {l : Nat} {r₁ r₂ : ExprId}
    (h : Caches.Realized a D E (i.SameType j t)) (ha : a.WF) (hE : E ⊢ ok)
    (hn : a.node? t = some (.forallE t₁ t₂)) (hx : a.node? x = some (.fvar l t₁))
    (hf₁ : x.FreshFor a l i) (hf₂ : x.FreshFor a l j)
    (hr₁ : Apps a i #[x] r₁) (hr₂ : Apps a j #[x] r₂) :
    Caches.Realized a D E (r₁.Comparable r₂ .terms) ∧
    ∀ {b}, b.Extends a → r₁.Equivalent b D E r₂ → i.Equivalent b D E j := by
  have ⟨ℓ, n, Γ, ρ, hρ, hΓ, e₁, e₂, _, hi, hj, ht, h₁, h₂⟩ := h
  obtain ⟨u, _, rfl, hu, _⟩ := ht.of_forallE hn
  have ⟨_, ht⟩ := h₁.regular
  have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := ht.forallE_inv
  have hΓ' := hΓ.snoc ⟨_, hd⟩
  have hρ' := hρ.enter ha hx hu
  have app {i r : ExprId} {e : Expr ζ ℓ n} (hi : Denotes a D ρ 0 i e)
      (hf : x.FreshFor a l i) (hr : Apps a i #[x] r) :
      Denotes a D (Locals.bind a ρ x l n) 0 r (.app e.wk (.var (Fin.last n))) :=
    Denotes.apps_list (xs := #[x]) (es := [.var (Fin.last n)])
      (hi.enter ha hx hf n).wk hr (.cons (.fvar _ hx Locals.bind_self (by simp)) .nil)
  have hr₁ := app hi hf₁ hr₁
  have hr₂ := app hj hf₂ hr₂
  have happ₁ := Ctx.pi_applyBound (Δ := .snoc .nil u) hΓ' h₁
  have happ₂ := Ctx.pi_applyBound (Δ := .snoc .nil u) hΓ' h₂
  refine ⟨⟨_, _, _, _, hρ', hΓ', _, _, hr₁, hr₂, .terms happ₁ happ₂⟩, ?_⟩
  intro b _ heq
  arena_mono b at hρ' hr₁ hr₂ hρ hi hj
  have heq := heq.defeq hρ' hr₁ hr₂ hE hΓ' happ₁
  have hη₁ := Defeq.eta hd hc (hd.wk u) (by simpa [Expr.wk] using h₁.wk u) h₁
  have hη₂ := Defeq.eta hd hc (hd.wk u) (by simpa [Expr.wk] using h₂.wk u) h₂
  exact .of_defeq hρ hΓ hi hj (hη₁.symm.trans ((Defeq.lamDF hd hc hc heq heq).trans hη₂))

theorem InferSpec.only {f : ExprId → CheckM ExprId} (hE : E ⊢ ok)
    (hi : ∀ i, InferSpec F D E #[] i false (f i)) (i : ExprId) (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ Caches.Realized s.arena D E i.Typable ∧
      ∀ t s', s'.Valid F D E → s'.arena.Extends s.arena →
        Caches.Stable s'.arena D E (i.Infers #[] t false) → Caches.Realized s'.arena D E t.IsType →
        post t s' ⦄
    f i
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, h, hp⟩
  have h := h.inferInput s.arenaWF false
  refine (hi i post).le_wp s ⟨hv, h, ?_⟩
  intro t s' hv he ⟨hl, hs, ht⟩
  exact hp _ _ hv he ht (h.inferred he s'.arenaWF hE hl hs ht)

theorem ExprId.Comparable.arguments (h : Caches.Realized a D E (i.Comparable j .arguments))
    (ha : a.WF) (hE : E ⊢ ok) (hi : Caches.Stable a D E (i.Infers #[] t false)) :
    Caches.Realized a D E (i.SameType j t) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd₁, hd₂, ht⟩ := h
  have .arguments h₁ h₂ := ht
  have ⟨_, hdt, ht⟩ := hi.apply ha hE hρ hΓ (hd₁.opens ha #[]) fun _ => ⟨_, h₁⟩
  exact ⟨_, _, _, _, hρ, hΓ, _, _, _, hd₁, hd₂, hdt, ht, (Defeq.uniqTy hE hΓ h₁ ht).conv h₂⟩

theorem ExprId.Comparable.inferred (h : Caches.Realized a D E (i.Comparable j mode))
    (ha : a.WF) (hE : E ⊢ ok) (hi : Caches.Stable a D E (i.Infers #[] t₁ false))
    (hj : Caches.Stable a D E (j.Infers #[] t₂ false)) :
    Caches.Realized a D E (t₁.Comparable t₂ .types) ∧
    ∀ {b}, b.Extends a → t₁.Equivalent b D E t₂ → Caches.Realized b D E (i.SameType j t₁) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd₁, hd₂, ht⟩ := h
  have ⟨_, hu₁, h₁⟩ := hi.apply ha hE hρ hΓ (hd₁.opens ha #[]) fun _ => ht.left
  have ⟨_, hu₂, h₂⟩ := hj.apply ha hE hρ hΓ (hd₂.opens ha #[]) fun _ => ht.symm.left
  refine ⟨⟨_, _, _, _, hρ, hΓ, _, _, hu₁, hu₂, .types h₁.regular h₂.regular⟩, ?_⟩
  intro b _ heq
  have ⟨_, ht⟩ := h₁.regular
  arena_mono b at hρ hu₁ hu₂ hd₁ hd₂
  have hty := heq.defeq hρ hu₁ hu₂ hE hΓ ht
  exact ⟨_, _, _, _, hρ, hΓ, _, _, _, hd₁, hd₂, hu₁, h₁, .defeqDF hty.symm h₂⟩

theorem Compares.reduced {comp : CheckM Bool} (hc : Compares F D E x y mode comp)
    (hE : E ⊢ ok) {s : Caches} (hv : s.Valid F D E) (he : s.arena.Extends a)
    (h : Caches.Realized a D E (i.Comparable j mode))
    (hr₁ : Caches.Stable s.arena D E (i.Reduces x))
    (hr₂ : Caches.Stable s.arena D E (j.Reduces y)) {post : Bool → Caches → Prop}
    (hp : ∀ v s', s'.Valid F D E → s'.arena.Extends a →
      (v = true → i.Equivalent s'.arena D E j) → post v s') :
    wp comp post (fun _ _ => True) s :=
  hc.transfer hv he hp (ExprId.Comparable.reduced (ExprId.Comparable.mono h he)
    s.arenaWF hE hr₁ hr₂)

theorem Compares.symm {comp : CheckM Bool} (hc : Compares F D E i j mode comp) :
    Compares F D E j i mode comp := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  exact hc.transfer hv (.refl _) hp ⟨ExprId.Comparable.symm h, fun _ heq => heq.symm⟩

variable {inferOnly whnf : ExprId → CheckM ExprId}
  {isProp isUnitLike : ExprId → CheckM Bool} {equal : ExprId → ExprId → Mode → CheckM Bool}
  (hw : D.WF F E) (hf : F.Fields D) (hr : F.Recursors D E)
  (hn : Normalizes F D E whnf)
  (hi : ∀ i, InferSpec F D E #[] i false (inferOnly i))
  (hc : ∀ i j mode, Compares F D E i j mode (equal i j mode))
  (hp : Detects F D E ExprId.IsProp isProp) (hu : Detects F D E ExprId.IsUnitLike isUnitLike)

include hw hf hn in
theorem isDefEqCore.expand_spec (i j t : ExprId) (cmp : ExprId → CheckM Bool)
    (hcmp : ∀ r, Compares F D E i r .terms (cmp r)) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E (i.SameType j t))
      (fun v a => v = true → i.Equivalent a D E j) (do
        let some j' ← etaStruct F (← whnf t) j | return false
        return ← cmp j') := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have ht := ExprId.SameType.isType h
  have hη := etaStruct_spec hw hf
  unfold CheckM.Spec at hη
  unfold Normalizes CheckM.Spec at hn
  vcgen -errorOnMissingSpec [hn, hη]
  all_goals try assumption
  case vc2 => exact ht.typable
  case vc4 s' _ he hr => exact ht.reduced_type he s'.arenaWF hw.env hr
  case vc5 hr s₂ hv _ hη j' hj =>
    arena_mono s₂ at h hr
    have ht := ExprId.SameType.reduced h s₂.arenaWF hw.env hr
    exact (hcmp _).transfer hv (by arena_mono) hq
      (ExprId.SameType.eta ht s₂.arenaWF hw.env (hη j' hj))
  case vc6 hv _ _ _ _ _ => exact hq _ _ hv (by arena_mono) nofun

include hn in
theorem isDefEqCore.structure_spec (i j t : ExprId) (right left : CheckM Bool)
    (hr : CheckM.Spec F D E (fun a => Caches.Realized a D E (i.SameType j t))
      (fun v a => v = true → i.Equivalent a D E j) right)
    (hl : CheckM.Spec F D E (fun a => Caches.Realized a D E (j.SameType i t))
      (fun v a => v = true → j.Equivalent a D E i) left) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E (i.SameType j t))
      (fun v a => v = true → i.Equivalent a D E j) (do
        let some (p, _, _) ← constApp (← whnf t) | return false
        let some I := F.inductive? p | return false
        unless I.hasEta do return false
        let c ← I.ctors[0]?
        if let some (q, _, _) ← constApp i then
          if q == c then return ← right
        if let some (q, _, _) ← constApp j then
          if q == c then return ← left
        return false) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have hr' (s' : Caches) (hv : s'.Valid F D E) (he : s'.arena.Extends s.arena) :
      wp right post (fun _ _ => True) s' := by
    refine (hr post).le_wp s' ⟨hv, ExprId.SameType.mono h he, ?_⟩
    exact fun b _ hv _ => hq b _ hv (by arena_mono)
  have hl' (s' : Caches) (hv : s'.Valid F D E) (he : s'.arena.Extends s.arena) :
      wp left post (fun _ _ => True) s' := by
    refine (hl post).le_wp s' ⟨hv, ExprId.SameType.symm (ExprId.SameType.mono h he), ?_⟩
    exact fun b _ hv _ heq => hq b _ hv (by arena_mono) fun h => (heq h).symm
  unfold Normalizes CheckM.Spec at hn
  vcgen -errorOnMissingSpec [hn]
  case vc1 => exact hv
  case vc2 => exact (ExprId.SameType.isType h).typable
  all_goals try exact hq false _ (by assumption) (by assumption) nofun
  all_goals solve_by_elim [hl', hr']

include hw hn hc in
theorem isDefEqCore.function_spec (i j t : ExprId) (k : CheckM Bool)
    (hk : CheckM.Spec F D E (fun a => Caches.Realized a D E (i.SameType j t))
      (fun v a => v = true → i.Equivalent a D E j) k) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E (i.SameType j t))
      (fun v a => v = true → i.Equivalent a D E j) (do
        if (← canEta F i) || (← canEta F j) then
          let .forallE u _ ← node (← whnf t) | return false
          let x ← mkFVar u ((← info i).localMask ||| (← info j).localMask)
          return ← equal (← apps i #[x]) (← apps j #[x]) .terms
        k) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  unfold Normalizes CheckM.Spec at hn
  vcgen -errorOnMissingSpec [canEta_spec, hn, Caches.Valid.mkFVar_spec F D E, apps_result_spec]
  all_goals try assumption
  all_goals try exact (hk post).le_wp s ⟨hv, h, hq⟩
  all_goals try exact (ExprId.SameType.isType h).typable
  all_goals try exact hq false _ (by assumption) (by assumption) nofun
  rename_i hr _ hn _ _ he _ hu₁ _ hu₂ _ hv _ _ hx hf _ _ _ hr₁ _ s₄ _ hr₂
  rw [he] at hn
  have hf₁ := hf _ _ hu₁ fun _ h => by simp [h]
  have hf₂ := hf _ _ hu₂ fun _ h => by simp [h]
  arena_mono s₄ at hv h hr hn hx hf₁ hf₂ hr₁
  have ht := ExprId.SameType.reduced h s₄.arenaWF hw.env hr
  apply (hc _ _ .terms).transfer hv (by arena_mono) hq
  exact ExprId.SameType.applyBound ht s₄.arenaWF hw.env hn hx hf₁ hf₂ hr₁ hr₂

include hw hi hc hp in
theorem isDefEqCore.proof_spec (i j : ExprId) (mode : Mode) (initial : Bool)
    (k : CheckM Bool) (hk : Compares F D E i j mode k) :
    Compares F D E i j mode (do
      if initial && mode != .types then
        let t ← inferOnly i
        if ← isProp t then
          if mode == .arguments then return true
          return ← equal t (← inferOnly j) .types
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have hi := InferSpec.only hw.env hi
  unfold Detects CheckM.Spec at hp
  vcgen -errorOnMissingSpec [hi, hp]
  all_goals try assumption
  case vc2 => exact ExprId.Comparable.left h
  case vc5 hi _ _ s₂ hv _ hp hb hm =>
    cases eq_of_beq hm
    arena_mono s₂ at h hi
    have ht := ExprId.Comparable.arguments h s₂.arenaWF hw.env hi
    exact hq _ _ hv (by arena_mono) fun _ => ExprId.SameType.unitLike ht s₂.arenaWF hw.env
      (ExprId.IsUnitLike.of_prop (hp hb))
  case vc7 =>
    exact ExprId.Comparable.left (ExprId.Comparable.symm (ExprId.Comparable.mono h (by arena_mono)))
  case vc8 hi _ _ _ _ _ hp hb _ _ s₃ hv _ hj _ =>
    arena_mono s₃ at h hi
    have ⟨ht, h⟩ := ExprId.Comparable.inferred h s₃.arenaWF hw.env hi hj
    refine (hc _ _ .types post).le_wp s₃ ⟨hv, ht, ?_⟩
    intro _ s₄ hv he₄ heq
    have hp := hp hb
    arena_mono s₄ at hp
    have hu := ExprId.IsUnitLike.of_prop hp
    exact hq _ _ hv (by arena_mono) fun hb =>
      ExprId.SameType.unitLike (h he₄ (heq hb)) s₄.arenaWF hw.env hu
  case vc9 s₂ hv _ _ _ =>
    arena_mono s₂ at h
    exact hk.transfer hv (by arena_mono) hq ⟨h, fun _ => id⟩
  case vc10 => exact (hk post).le_wp s ⟨hv, h, hq⟩

include hw hi hc hu in
theorem isDefEqCore.term_spec (i j : ExprId) (mode : Mode) (eta : ExprId → CheckM Bool)
    (het : ∀ t, CheckM.Spec F D E (fun a => Caches.Realized a D E (i.SameType j t))
      (fun v a => v = true → i.Equivalent a D E j) (eta t)) :
    Compares F D E i j mode (do
      if mode == .types then return false
      let t ← inferOnly i
      unless ← equal t (← inferOnly j) .types do return false
      if ← isUnitLike t then return true
      eta t) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have hi := InferSpec.only hw.env hi
  vcgen -errorOnMissingSpec [hi]
  all_goals try assumption
  case vc1 => exact hq false _ hv (.refl _) nofun
  case vc3 => exact ExprId.Comparable.left h
  case vc5 he _ _ =>
    exact ExprId.Comparable.left (ExprId.Comparable.symm (ExprId.Comparable.mono h he))
  rename_i ht _ u s₂ hv _ hu' _
  arena_mono s₂ at h ht
  have ⟨htu, hs⟩ := ExprId.Comparable.inferred h s₂.arenaWF hw.env ht hu'
  apply (hc t u .types _).le_wp s₂
  refine ⟨hv, htu, ?_⟩
  intro bit s₃ hv he₃ hb
  split
  next hbit =>
    have ht := hs he₃ (hb hbit)
    rw [MonadicWP.wp_bind_eq]
    apply (hu t _).le_wp s₃
    refine ⟨hv, ExprId.SameType.isType ht, ?_⟩
    intro unit s₄ hv _ hu
    arena_mono s₄ at ht
    split
    next hunit =>
      vcgen
      exact hq _ _ hv (by arena_mono) fun _ =>
        ExprId.SameType.unitLike ht s₄.arenaWF hw.env (hu hunit)
    refine (het t post).le_wp s₄ ⟨hv, ht, ?_⟩
    exact fun _ _ hv _ => hq _ _ hv (by arena_mono)
  · simp only [binderNameHint, MonadicWP.wp_pure_eq]
    exact hq false _ hv (by arena_mono) nofun

end

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i j r t : ExprId}

variable {read : Number} {whnf whnfCore inferOnly : ExprId → CheckM ExprId}
  {equal : ExprId → ExprId → Mode → CheckM Bool}
  {core : ExprId → ExprId → Mode → Bool → CheckM Bool}
  {isProp isUnitLike : ExprId → CheckM Bool}
  (hw : D.WF F E) (hi : F.Inductives D) (hn : F.Naturals) (ho : F.Offsets D E)
  (hr : F.Recursors D E) (hf : F.Fields D)
  (hnum : ReadsNumber F D E read)
  (hwhnf : Normalizes F D E whnf) (hcore : Normalizes F D E whnfCore)
  (hinfer : ∀ i, InferSpec F D E #[] i false (inferOnly i))
  (heq : ∀ i j mode, Compares F D E i j mode (equal i j mode))
  (hc : ∀ i j mode initial, Compares F D E i j mode (core i j mode initial))
  (hp : Detects F D E ExprId.IsProp isProp) (hu : Detects F D E ExprId.IsUnitLike isUnitLike)
  (hδ : Normalizes F D E (unfoldDefinition F whnf read))

include hw hc hδ in
theorem isDefEqCore.delta_spec (i j : ExprId) (mode : Mode) (k : CheckM Bool)
    (hk : Compares F D E i j mode k) :
    Compares F D E i j mode (do
      match ← isDelta F i, ← isDelta F j with
      | some h₁, some h₂ =>
        match h₁.compare h₂ with
        | .lt => return ← core (← unfoldDefinition F whnf read i) j mode false
        | .gt => return ← core i (← unfoldDefinition F whnf read j) mode false
        | .eq =>
          return ← core (← unfoldDefinition F whnf read i) (← unfoldDefinition F whnf read j)
            mode false
      | some _, none => return ← core (← unfoldDefinition F whnf read i) j mode false
      | none, some _ => return ← core i (← unfoldDefinition F whnf read j) mode false
      | none, none => pure ()
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  unfold Normalizes CheckM.Spec at hδ
  vcgen -errorOnMissingSpec [hδ]
  all_goals try assumption
  case vc2 | vc8 | vc13 => exact ExprId.Comparable.left h
  case vc5 | vc16 => exact ExprId.Comparable.left (ExprId.Comparable.symm h)
  case vc10 he _ => exact ExprId.Comparable.left (ExprId.Comparable.symm
    (ExprId.Comparable.mono h he))
  case vc3 hv he hr | vc14 hv he hr =>
    exact (hc _ j mode false).reduced hw.env hv he h hr (.refl _) hq
  case vc6 hv he hr | vc17 hv he hr =>
    exact (hc i _ mode false).reduced hw.env hv he h (.refl _) hr hq
  case vc11 hr₁ _ _ hv he₂ hr₂ =>
    exact (hc _ _ mode false).reduced hw.env hv (by arena_mono) h (hr₁.mono he₂) hr₂ hq
  case vc18 => exact (hk post).le_wp s ⟨hv, h, hq⟩

include hw hcore hc in
theorem isDefEqCore.whnf_spec (i j : ExprId) (mode : Mode) (k : CheckM Bool)
    (hk : Compares F D E i j mode k) :
    Compares F D E i j mode (do
      let x ← whnfCore i
      let y ← whnfCore j
      if x != i || y != j then return ← core x y mode false
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  unfold Normalizes CheckM.Spec at hcore
  vcgen -errorOnMissingSpec [hcore]
  all_goals try assumption
  case vc2 => exact ExprId.Comparable.left h
  case vc4 he _ => exact ExprId.Comparable.left (ExprId.Comparable.symm
    (ExprId.Comparable.mono h he))
  case vc5 hr₁ _ hv he₂ hr₂ _ =>
    exact (hc _ _ mode false).reduced hw.env hv (by arena_mono) h (hr₁.mono he₂) hr₂ hq
  case vc6 s₂ hv _ _ _ =>
    arena_mono s₂ at h
    exact hk.transfer hv (by arena_mono) hq ⟨h, fun _ => id⟩

include hw hi hn ho hnum heq in
theorem isDefEqCore.cancel_spec (i j : ExprId) (mode : Mode) (k : CheckM Bool)
    (hk : Compares F D E i j mode k) :
    Compares F D E i j mode (do
      if let .app f xs ← node i then
        if let .app g ys ← node j then
          if let some (x, y) ← cancel F read f xs g ys then return ← equal x y .terms
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have hcancel := Fast.cancel_spec hw hi hn ho hnum i j mode
  unfold CheckM.Spec at hcancel
  vcgen -errorOnMissingSpec [hcancel]
  all_goals try assumption
  case vc3 hn _ _ he _ _ _ _ _ => exact he ▸ hn
  case vc4 hn _ _ he => exact he ▸ hn
  case vc5 s₁ hv _ hc x y hs =>
    have ⟨hxy, hk⟩ := hc x y hs
    refine (heq x y .terms post).le_wp s₁ ⟨hv, hxy, ?_⟩
    intro _ s₂ hv he' heq
    exact hq _ _ hv (by arena_mono) fun h => hk he' s₂.arenaWF (heq h)
  case vc6 _ hv he _ _ _ _ =>
    exact hk.transfer hv he hq ⟨ExprId.Comparable.mono h he, fun _ => id⟩
  case vc7 | vc8 => exact (hk post).le_wp s ⟨hv, h, hq⟩

theorem Compares.orElse {x y : CheckM Bool} {mode : Mode}
    (hx : Compares F D E i j mode x) (hy : Compares F D E i j mode y) :
    Compares F D E i j mode (do
      if ← x then return true
      y) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  unfold Compares CheckM.Spec at hx
  vcgen -errorOnMissingSpec [hx]
  all_goals try assumption
  case vc3 hv he hx hb => exact hp _ _ hv he fun _ => hx hb
  case vc4 _ hv he _ _ =>
    exact hy.transfer hv he hp ⟨ExprId.Comparable.mono h he, fun _ => id⟩

include hw hi hn hr heq hc in
theorem isDefEqCore.literal_spec (ℓ : Nat) (i j : ExprId) (mode : Mode)
    (left right : ExprId → ExprId → CheckM Bool)
    (hl : ∀ t v, CheckM.Spec F D E
      (fun a => Caches.Realized a D E (i.Comparable j mode) ∧ a.node? i = some (.lam t v))
      (fun b a => b = true → i.Equivalent a D E j) (left t v))
    (hr' : ∀ t v, CheckM.Spec F D E
      (fun a => Caches.Realized a D E (i.Comparable j mode) ∧ a.node? j = some (.lam t v))
      (fun b a => b = true → i.Equivalent a D E j) (right t v))
    (k : CheckM Bool) (hk : Compares F D E i j mode k) :
    Compares F D E i j mode (do
      match ← node i, ← node j with
      | .natLit n, _ => return ← equalArgs F ℓ equal (← natCtor F n) j
      | _, .natLit n => return ← equalArgs F ℓ equal i (← natCtor F n)
      | .strLit str, _ => return ← core (← strLitExpand F str) j mode false
      | _, .strLit str => return ← core i (← strLitExpand F str) mode false
      | .byteArrayLit bs, _ => return ← core (← byteArrayLitExpand F bs) j mode false
      | _, .byteArrayLit bs => return ← core i (← byteArrayLitExpand F bs) mode false
      | .lam t v, _ => return ← left t v
      | _, .lam t v => return ← right t v
      | _, _ => pure ()
      k) := by
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have expand {x y : ExprId} (hxy : Caches.Realized s.arena D E (x.Comparable y mode))
      (hd : ∀ {a}, x.Equivalent a D E y → i.Equivalent a D E j)
      ⦃u : ExprNode⦄ ⦃op : CheckM ExprId⦄
      (ho : CheckM.Spec F D E (fun a => Caches.Realized a D E x.Typable ∧ a.node? x = some u)
        (fun r a => Caches.Stable a D E (x.Reduces r)) op)
      (hx : s.arena.node? x = some u) {cmp : ExprId → CheckM Bool}
      (hs : ∀ r, Compares F D E r y mode (cmp r)) :
      wp op (fun r => wp (cmp r) post (fun _ _ => True)) (fun _ _ => True) s := by
    refine (ho _).le_wp s ⟨hv, ⟨ExprId.Comparable.left hxy, hx⟩, ?_⟩
    intro r _ hv he hr
    exact (hs r).reduced hw.env hv he hxy hr (.refl _) fun _ _ hv he hb =>
      hq _ _ hv he fun h => hd (hb h)
  have lhs := expand h fun h => h
  have rhs := expand (ExprId.Comparable.symm h) fun h => h.symm
  vcgen -errorOnMissingSpec
  case vc1 hn₁ _ _ n _ _ he =>
    exact lhs (natCtor_spec hw hi hn i n) (he ▸ hn₁) fun r => equalArgs_spec hw hr heq ℓ r j mode
  case vc2 hn₂ _ n _ he _ =>
    exact rhs (natCtor_spec hw hi hn j n) (he ▸ hn₂) fun r =>
      (equalArgs_spec hw hr heq ℓ i r mode).symm
  case vc3 hn₁ _ _ str _ _ _ he =>
    exact lhs (strLitExpand_spec hw hi i str) (he ▸ hn₁) fun r => hc r j mode false
  case vc4 hn₂ _ str _ _ he _ =>
    exact rhs (strLitExpand_spec hw hi j str) (he ▸ hn₂) fun r => (hc i r mode false).symm
  case vc5 hn₁ _ _ bs _ _ _ _ he =>
    exact lhs (byteArrayLitExpand_spec hw hi i bs) (he ▸ hn₁) fun r => hc r j mode false
  case vc6 hn₂ _ bs _ _ _ he _ =>
    exact rhs (byteArrayLitExpand_spec hw hi j bs) (he ▸ hn₂) fun r => (hc i r mode false).symm
  case vc7 hn₁ _ _ t v _ _ _ _ _ he =>
    exact (hl t v post).le_wp s ⟨hv, ⟨h, he ▸ hn₁⟩, hq⟩
  case vc8 hn₂ _ t v _ _ _ _ he _ =>
    exact (hr' t v post).le_wp s ⟨hv, ⟨h, he ▸ hn₂⟩, hq⟩
  case vc9 => exact (hk post).le_wp s ⟨hv, h, hq⟩

include hw hi hn ho hr hf hnum hwhnf hcore hinfer heq hc hp hu hδ in
theorem isDefEqCore_spec (ℓ : Nat) (i j : ExprId) (mode : Mode) (initial : Bool) :
    Compares F D E i j mode
      (isDefEqCore.step F ℓ read whnf whnfCore inferOnly equal core isProp isUnitLike
        i j mode initial) := by
  unfold isDefEqCore.step
  apply Compares.cached hw.env initial
  intro post
  constructor
  intro s ⟨hv, h, hq⟩
  have hb := isDefEqCore.binders_spec hw.env heq i j mode
  vcgen -errorOnMissingSpec [isDefEqLevel_sound]
  all_goals try exact hq false _ hv (.refl _) nofun
  case vc1 hi _ hj _ _ h₂ h₁ _ hl =>
    exact hq _ _ hv (.refl _) fun he => ExprId.Comparable.sort h (h₁ ▸ hi) (h₂ ▸ hj) (hl he)
  case vc5 hi _ hj t₁ b₁ t₂ b₂ h₂ h₁ =>
    have h := (hb .types t₁ b₁ t₂ b₂ post).le_wp s
      ⟨hv, ⟨h, .forallE (h₁ ▸ hi) (h₂ ▸ hj)⟩, hq⟩
    rwa [MonadicWP.wp_bind_eq] at h
  case vc6 hi _ hj t₁ b₁ t₂ b₂ h₂ h₁ =>
    have h := (hb .terms t₁ b₁ t₂ b₂ post).le_wp s
      ⟨hv, ⟨h, .lam (h₁ ▸ hi) (h₂ ▸ hj)⟩, hq⟩
    rwa [MonadicWP.wp_bind_eq] at h
  apply (alignment_spec F i j _).le_wp s
  have hs t := isDefEqCore.structure_spec hwhnf i j t _ _
    (isDefEqCore.expand_spec hw hf hwhnf i j t _
      (fun r => equalArgs_spec hw hr heq ℓ i r .terms))
    (isDefEqCore.expand_spec hw hf hwhnf j i t _
      (fun r => (equalArgs_spec hw hr heq ℓ r j .terms).symm))
  have ht := isDefEqCore.term_spec hw hinfer heq hu i j mode _ fun t =>
    isDefEqCore.function_spec hw hwhnf heq i j t _ (hs t)
  have hl := isDefEqCore.literal_spec hw hi hn hr heq hc ℓ i j mode _ _
    (isDefEqCore.eta_left_spec hw.env heq i j mode)
    (isDefEqCore.eta_right_spec hw.env heq i j mode) _ ht
  have hd := isDefEqCore.delta_spec hw hc hδ i j mode _ hl
  have ha := equalArgs_spec hw hr heq ℓ i j mode
  have rest {k : CheckM Bool} (hk : Compares F D E i j mode k) :=
    isDefEqCore.proof_spec hw hinfer heq hp i j mode initial _
      (isDefEqCore.whnf_spec hw hcore hc i j mode _
        (isDefEqCore.cancel_spec hw hi hn ho hnum heq i j mode _ hk))
  intro order
  cases order with
  | early => exact (ha.orElse (rest hd) post).le_wp s ⟨hv, h, hq⟩
  | late => exact (rest (ha.orElse hd) post).le_wp s ⟨hv, h, hq⟩
  | different => exact (rest hd post).le_wp s ⟨hv, h, hq⟩

end Metalean.Checker.Fast
