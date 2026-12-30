/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Template
public import Metalean.Checker.Fast.Algorithm

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a : LocalArena} {ρ : Nat → Option Nat} {G : FCtx} {ls : Array LevelId} {ℓ ℓ₁ n m : Nat}
  {σ : Metalean.Subst ζ ℓ m n} {u : Param ℓ₁ → RawLevel ℓ}
  {lps : List Lean.Name} {e : EExpr} {t : Expr ζ lps.length m}

theorem Subst.Applies.template {i r : ExprId} {v : Expr ζ ℓ₁ m}
    (h : Subst.Applies a (.inst G ls) 0 i r) (ha : a.WF) (hg : FCtx.Denotes a D ρ G σ)
    (hu : LevelId.Arguments a ls u) (hd : ExprId.Denotes a D (fun _ => none) m i v) :
    ExprId.Denotes a D ρ 0 r (v{fun p => (⟦u p⟧ : Level ℓ)}.subst σ) := by
  have ⟨_, hi⟩ := hd.info
  apply h.denotes (.refl _) ha hi _ hd
  refine ⟨fun _ => hu, ?_, ?_⟩
  · intro j _ _ _ x hx
    have ⟨y, hy, hd⟩ := hg.bound x hx
    rw [Subst.bvar, ite_eq_right (by omega), Nat.sub_zero, hy]
    exact Image.closed hd ha
  intro _ _ _ _ _ _ _ hx
  cases hx

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a b : LocalArena} {lps : List Lean.Name} {ℓ n m k : Nat}
  {G H : FCtx} {ρ : Nat → Option Nat} {used : UInt64}
  {Γ : Ctx ζ ℓ 0 n} {σ : Metalean.Subst ζ ℓ m n}

theorem FCtx.Denotes.fresh {x t : ExprId} {j : Nat} (h : FCtx.Denotes a D ρ G σ)
    (he : b.Extends a) (hw : b.WF) (hx : b.node? x = some (.fvar j t))
    (hf : a.nodes.size ≤ x.idx) :
    FCtx.Denotes b D (Function.update ρ x.idx (some n)) (G.push x) σ.lift := by
  apply (h.mono he).bind hw hx
  intro y hy d _
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hy
  have ⟨_, hu⟩ := (h.getElem ⟨i, hi.trans_eq h.size⟩).info
  exact .inl ((LocalArena.lt_of_info hu).trans_le hf)

theorem FCtx.Binders.fresh {x i : ExprId} {t : Expr ζ ℓ n} {j : Nat}
    (h : FCtx.Binders a D Γ ρ G used) (he : b.Extends a) (hw : b.WF)
    (hd : ExprId.Denotes a D ρ 0 i t) (hx : b.node? x = some (.fvar j i))
    (hf : a.nodes.size ≤ x.idx) :
    ∃ used', FCtx.Binders b D (Γ.snoc t) (Function.update ρ x.idx (some n)) (G.push x) used' := by
  have ⟨d, hu⟩ := LocalArena.info_of_node hx
  exact ⟨_, h.push (w := d) he hw hd hx (.inl hf) hu⟩

end

namespace Template

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a : LocalArena} {ρ : Nat → Option Nat} {G : FCtx} {ls : Array LevelId} {ℓ ℓ₁ n m : Nat}
  {σ : Metalean.Subst ζ ℓ m n} {u : Param ℓ₁ → RawLevel ℓ}
  {lps : List Lean.Name} {e : EExpr} {t : Expr ζ lps.length m}

def instantiate (F : FEnv) (lps : List Lean.Name) (G : FCtx) (ls : Array LevelId) (e : EExpr) :
    CheckM ExprId := do
  instMany G (← translateGenerated F lps e) ls

theorem instantiate_spec (h : Inference F D E P) (hg : F.Generates D lps e t)
    (G : FCtx) (ls : Array LevelId) (σ : Metalean.Subst ζ ℓ m n)
    (u : Param lps.length → RawLevel ℓ) (ρ : Nat → Option Nat) (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ FCtx.Denotes s.arena D ρ G σ ∧ LevelId.Arguments s.arena ls u ∧
      ∀ i s', P s' → s'.arena.Extends s.arena →
        ExprId.Denotes s'.arena D ρ 0 i (t{fun p => (⟦u p⟧ : Level ℓ)}.subst σ) →
        post i s' ⦄
    instantiate F lps G ls e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [instantiate]
  case vc1 hs _ _ _ _ _ he _ =>
    exact (h.valid hs).replacements.mono he
  case vc2 hs hσ hu hp _ _ he₁ ht _ s₂ he₂ hr =>
    have hv := h.mono hs he₁
    arena_mono s₂ at hσ hu ht
    refine hp _ _ (h.extend hv (.of_subst he₂ (h.valid hv))) (by arena_mono) ?_
    exact hr.template s₂.arenaWF hσ hu (ht hg)

def read (F : FEnv) (lps : List Lean.Name) (G : FCtx) (e : EExpr) : CheckM ExprId := do
  let i ← translateGenerated F lps e
  guard ((← info i).loose ≤ G.size)
  instMany G i

theorem read_spec (h : Inference F D E P)
    (Γ : Ctx ζ lps.length 0 n) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    (e : EExpr) (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ i s', P s' → s'.arena.Extends s.arena →
        ExprId.AllFVars s'.arena (fun x => (ρ x.idx).isSome) i →
        (∀ {b : LocalArena}, b.Extends s'.arena → b.WF → ExprId.Linked b D i →
          ∃ t : Expr ζ lps.length n, F.Generates D lps e t ∧ ExprId.Denotes b D ρ 0 i t) →
        post i s' ⦄
    read F lps G e
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [read, translateGenerated.valid D]
  case vc1 hs _ _ _ he _ _ _ _ _ =>
    exact (h.valid hs).replacements.mono he
  case vc2 hs hg hp _ he₁ hv hd u hi hl _ s₂ he₂ hr =>
    have hs₁ := h.mono hs he₁
    arena_mono s₂ at hg hi hv
    refine hp _ _ (h.extend hs₁ (.of_subst he₂ (h.valid hs₁))) (by arena_mono) ?_ ?_
    · apply hr.allFVars (.refl _) s₂.arenaWF hi hv.empty
      intro j _ hj x hx
      apply Translation.AllFVars.of_args hg.denotes j hj x
      cases h : FCtx.bound G j with
      | none => simp [Subst.bvar, h] at hx
      | some y => simpa [FCtx.resolve, Subst.bvar, h] using hx
    intro b hb hw hlink
    have ⟨t, ht⟩ := (hv.generates hb hw (hr.linked hb hlink)
      ⟨_, hb.info hi, hl.trans_eq hg.denotes.size⟩).1
    refine ⟨t, ht, ?_⟩
    arena_mono b at hr hg hd
    have h := hr.template hw hg.denotes .nil (hd ht)
    rw [show (fun p => (⟦RawLevel.param p⟧ : Level lps.length)) = Level.param from rfl,
      Expr.instL_param, Expr.subst_id] at h
    exact h

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n k : Nat} {Γ : Ctx ζ lps.length 0 n}
  {G : FCtx} {ρ : Nat → Option Nat} {used : UInt64}

def sorted (F : FEnv) (lps : List Lean.Name) (G : FCtx) (e : EExpr) :
    CheckM (ExprId × RawLevel lps.length) := do
  let i ← read F lps G e
  let l ← inferSortedLevel F lps.length i
  let s ← get
  let u ← checkLevel s.arena s.arenaWF lps.length l
  return (i, u.val)

theorem sorted_spec (h : Inference F D E P) (lps : List Lean.Name)
    (G : FCtx) (e : EExpr) (post : ExprId × RawLevel lps.length → Caches → Prop) :
    ⦃ fun s => P s ∧ ∃ (n : Nat) (Γ : Ctx ζ lps.length 0 n), ∃ ρ used,
      E[Γ] ⊢ ok ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ i u s', P s' → s'.arena.Extends s.arena →
        ∀ t : Expr ζ lps.length n, F.Generates D lps e t →
          ExprId.Denotes s'.arena D ρ 0 i t → E[Γ] ⊢ t : .sort ⟦u⟧ → post (i, u) s' ⦄
    sorted F lps G e
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, n, Γ, ρ, used, hΓ, hg, hp⟩
  have hi := h.sorted (ρ := ρ) hΓ
  vcgen [sorted, read_spec h Γ ρ G used, hi]
  all_goals try assumption
  case vc4 ha _ _ => exact hg.locals.mono ha
  case vc6 hd hv hb hl ht _ =>
    have ⟨t, hgen, ht'⟩ := hd hb s.arenaWF hl
    have ⟨_, hu, he⟩ := ht ht'
    cases hu.unique u.property
    exact hp _ _ _ hv (by arena_mono) t hgen ht' he

def telescope (F : FEnv) (lps : List Lean.Name) (G : FCtx) (f : Fin k → Option EExpr)
    (check : RawLevel lps.length → Bool) : CheckM FCtx :=
  go k le_rfl
where
  go : (j : Nat) → j ≤ k → CheckM FCtx
    | 0 => fun _ => pure G
    | j + 1 => fun hj => do
      let xs ← go j (Nat.le_of_lt hj)
      let (i, u) ← sorted F lps xs (← f ⟨j, hj⟩)
      guard (check u)
      return xs.push (← fresh i)

theorem telescope.go_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat)
    (G : FCtx) (used : UInt64) (f : Fin k → Option EExpr)
    (check : RawLevel lps.length → Bool) (Q : Level lps.length → Prop)
    (hq : ∀ u, check u → Q ⟦u⟧) (j : Nat) (hj : j ≤ k) (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ xs s', P s' → s'.arena.Extends s.arena →
        ∀ Δ : Ctx ζ lps.length n (n + j), E[Γ] ⊢ Δ ctx[Q] →
          (∀ i : Fin j, ∃ e, f (i.castLE hj) = some e ∧ F.Generates D lps e (Δ.proj i)) →
          ∀ ρ' used', FCtx.Binders s'.arena D (Γ ++ Δ) ρ' xs used' → post xs s' ⦄
    go F lps G f check j hj
    ⦃ post; fun _ _ => True ⦄ := by
  induction j generalizing post with
  | zero =>
    vcgen [go]
    next hs hg hp => exact hp _ _ hs (.refl _) .nil .nil nofun ρ used hg
  | succ j ih =>
    constructor
    intro s ⟨hs, hg, hp⟩
    rw [go]
    vcgen [ih, sorted_spec h]
    all_goals try assumption
    case vc4 Δ hw hs ρ₁ used₁ hx e he =>
      refine ⟨_, Γ ++ Δ, ρ₁, used₁, hw.appendCtxWF hΓ, hx, ?_⟩
      intro i u s₂ hv hb t ht hd hty
      simp only [binderNameHint]
      vcgen
      next hc x s₃ hg hn hf =>
        have ⟨_, h'⟩ := (hx.mono hb).fresh hg.arena s₃.arenaWF hd hn hf
        refine hp _ _ (h.mono hv hg) (by arena_mono) (Δ.snoc t)
          (.snoc hw ⟨_, hq u hc, hty⟩) ?_ _ _ h'
        intro f
        cases f using Fin.lastCases with
        | last => exact ⟨e, he, by simpa using ht⟩
        | cast i =>
          have ⟨e, he, ht⟩ := hs i
          exact ⟨e, he, by simpa using ht⟩

theorem telescope_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat)
    (G : FCtx) (used : UInt64) (f : Fin k → Option EExpr)
    (check : RawLevel lps.length → Bool) (Q : Level lps.length → Prop)
    (hq : ∀ u, check u → Q ⟦u⟧) (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ xs s', P s' → s'.arena.Extends s.arena →
        ∀ Δ : Ctx ζ lps.length n (n + k), E[Γ] ⊢ Δ ctx[Q] →
          (∀ i, ∃ e, f i = some e ∧ F.Generates D lps e (Δ.proj i)) →
          ∀ ρ' used', FCtx.Binders s'.arena D (Γ ++ Δ) ρ' xs used' → post xs s' ⦄
    telescope F lps G f check
    ⦃ post; fun _ _ => True ⦄ :=
  telescope.go_spec h hΓ ρ G used f check Q hq k le_rfl post

def against (F : FEnv) (lps : List Lean.Name) (G : FCtx) (e : EExpr) (t : ExprId) :
    CheckM ExprId := do
  let i ← read F lps G e
  discard (inferSortedLevel F lps.length t)
  checkAgainst F lps.length #[] i t
  return i

theorem against_linked_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat)
    (G : FCtx) (used : UInt64) (e : EExpr) (t : ExprId) (Q : Expr ζ lps.length n → Prop)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ExprId.AllFVars s.arena (fun x => (ρ x.idx).isSome) t ∧
      (∀ {b : LocalArena}, b.Extends s.arena → b.WF → ExprId.Linked b D t →
        ∃ u, Q u ∧ ExprId.Denotes b D ρ 0 t u) ∧
      ∀ i s', P s' → s'.arena.Extends s.arena →
        ∀ u, Q u → E[Γ] ⊢ u typ →
        ∀ x, F.Generates D lps e x → ExprId.Denotes s'.arena D ρ 0 i x →
          E[Γ] ⊢ x : u → post i s' ⦄
    against F lps G e t
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, hf, ht, hp⟩
  have hi := h.sorted (ρ := ρ) hΓ
  vcgen [against, read_spec h Γ ρ G used, hi] until checkAgainst _ _ _ _ _
  all_goals try assumption
  case vc4 he _ _ => exact hg.locals.mono he
  case vc5 he _ _ => exact hf.mono he
  case vc6 hi hd _ s₂ hv _ hl hu =>
    have ⟨u, hq, ht⟩ := ht (by arena_mono) s₂.arenaWF hl
    have ⟨_, _, hy⟩ := hu ht
    arena_mono s₂ at hg hi
    refine (h.against (ρ := ρ) hΓ _ _ _).le_wp s₂
      ⟨hv, hg.locals, hi, ⟨u, ht, _, hy⟩, ?_⟩
    intro s₃ hp₃ hc hl' hty
    have ⟨x, hx, hd⟩ := hd (by arena_mono) s₃.arenaWF hl'
    simp only [binderNameHint, MonadicWP.wp_pure_eq]
    exact hp _ _ hp₃ (by arena_mono) u hq ⟨_, hy⟩ x hx hd (hty (ht.mono hc) hd)

theorem against_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat)
    (G : FCtx) (used : UInt64) (e : EExpr) (t : ExprId) (u : Expr ζ lps.length n)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧ ExprId.Denotes s.arena D ρ 0 t u ∧
      ∀ i s', P s' → s'.arena.Extends s.arena →
        ∀ x, F.Generates D lps e x → ExprId.Denotes s'.arena D ρ 0 i x →
          E[Γ] ⊢ x : u → post i s' ⦄
    against F lps G e t
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, ht, hp⟩
  refine (against_linked_spec h hΓ ρ G used e t (· = u) post).le_wp s
    ⟨hs, hg, ht.allFVars, fun he _ _ => ⟨u, rfl, ht.mono he⟩, ?_⟩
  rintro i s' hs' he _ rfl _
  exact hp i s' hs' he

def checkAll (f : Fin k → CheckM Unit) : CheckM Unit := do
  for i in List.finRange k do
    f i

theorem checkAll_spec (f : Fin k → CheckM Unit) (P : Caches → Prop) (Q : Fin k → Prop)
    (hf : ∀ i post, ⦃ fun s => P s ∧
      ∀ s', P s' → s'.arena.Extends s.arena → Q i → post () s' ⦄
      f i ⦃ post; fun _ _ => True ⦄) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ s', P s' → s'.arena.Extends s.arena → (∀ i, Q i) → post () s' ⦄
    checkAll f
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hp⟩
  vcgen [checkAll, hf] invariants
  | inv1 => fun pref _ _ t => P t ∧ t.arena.Extends s.arena ∧ ∀ i ∈ pref, Q i
  all_goals try assumption
  case vc2 => exact .refl _
  case vc3 h => cases h
  case vc4 ht he hq => exact hp _ ht he fun i => hq i (by simp)
  case vc7 => arena_mono
  case vc8 hq _ _ _ h i hi =>
    exact List.forall_mem_append.mpr ⟨hq, by simpa using h⟩ i hi

end

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a : LocalArena} {lps : List Lean.Name} {ℓ n m k : Nat}
  {G H : FCtx} {ρ : Nat → Option Nat} {used : UInt64}

variable {Γ : Ctx ζ lps.length 0 n}

def arguments (F : FEnv) (lps : List Lean.Name) (G : FCtx) (xs : List EExpr)
    (f : Fin k → FCtx → CheckM ExprId) : CheckM FCtx := do
  guard (xs.length == k)
  go k le_rfl
where
  go : (j : Nat) → j ≤ k → CheckM FCtx
    | 0 => fun _ => pure #[]
    | j + 1 => fun hj => do
      let ys ← go j (Nat.le_of_lt hj)
      let u ← f ⟨j, hj⟩ ys
      let x ← xs[j]?
      return ys.push (← against F lps G x u)

def Domains (D : Interpretation ζ) (P : Caches → Prop) (a : LocalArena) (ρ : Nat → Option Nat)
    (f : Fin k → FCtx → CheckM ExprId)
    (T : (i : Fin k) → Metalean.Subst ζ ℓ i.val n → Expr ζ ℓ n) : Prop :=
  ∀ i ys es post,
    ⦃ fun s => P s ∧ s.arena.Extends a ∧ FCtx.Denotes s.arena D ρ ys es ∧
      ∀ t s', P s' → s'.arena.Extends s.arena →
        ExprId.Denotes s'.arena D ρ 0 t (T i es) → post t s' ⦄
    f i ys
    ⦃ post; fun _ _ => True ⦄

variable {f : Fin k → FCtx → CheckM ExprId}
  {T : (i : Fin k) → Metalean.Subst ζ lps.length i.val n → Expr ζ lps.length n}

theorem arguments.go_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (hf : Domains D P a ρ f T) (G : FCtx) (used : UInt64) (xs : List EExpr)
    (j : Nat) (hj : j ≤ k) (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ s.arena.Extends a ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ ys s', P s' → s'.arena.Extends s.arena →
        ∀ es : Metalean.Subst ζ lps.length j n, FCtx.Denotes s'.arena D ρ ys es →
          (∀ i : Fin j, ∃ x, xs[i.val]? = some x ∧ F.Generates D lps x (es i) ∧
            E[Γ] ⊢ es i : T (i.castLE hj) (fun z => es (z.castLE i.isLt.le))) →
          post ys s' ⦄
    go F lps G xs f j hj
    ⦃ post; fun _ _ => True ⦄ := by
  induction j generalizing post with
  | zero =>
    vcgen [go]
    next hs _ _ hp => exact hp _ _ hs (.refl _) _ .nil nofun
  | succ j ih =>
    constructor
    intro s ⟨hs, ha, hg, hp⟩
    rw [go, MonadicWP.wp_bind_eq]
    refine (ih (Nat.le_of_lt hj) _).le_wp s ⟨hs, ha, hg, ?_⟩
    intro ys s₁ hv₁ _ es hd hs
    rw [MonadicWP.wp_bind_eq]
    refine (hf ⟨j, hj⟩ ys es _).le_wp s₁ ⟨hv₁, by arena_mono, hd, ?_⟩
    intro t s₂ hv₂ _ ht
    have hcheck := fun x => against_spec h hΓ ρ G used x t (T ⟨j, hj⟩ es)
    vcgen [hcheck]
    all_goals try assumption
    case vc2 => exact hg.mono (by arena_mono)
    case vc4 hx _ s₃ hv₃ _ v hv hdx hty =>
      arena_mono s₃ at hd
      refine hp _ _ hv₃ (by arena_mono) _ (.push hd hdx) ?_
      intro i
      have hle : i.val ≤ j := Nat.le_of_lt_succ i.isLt
      rw [show T (i.castLE hj) (fun z =>
          Fin.snoc (α := fun _ => Expr ζ lps.length n) es v (z.castLE i.isLt.le)) =
          T (i.castLE hj) (fun z => es (z.castLE hle)) from
        congrArg _ (funext fun z =>
          Fin.snoc_castSucc (α := fun _ => Expr ζ lps.length n) v es (z.castLE hle))]
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact ⟨x, hx, hv, hty⟩
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact hs i

theorem arguments_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (hf : Domains D P a ρ f T) (G : FCtx) (used : UInt64) (xs : List EExpr)
    (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ s.arena.Extends a ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ ys s', P s' → s'.arena.Extends s.arena →
        ∀ es : Metalean.Subst ζ lps.length k n, FCtx.Denotes s'.arena D ρ ys es →
          F.GeneratesArgs D lps xs es →
          (∀ i, E[Γ] ⊢ es i : T i (fun z => es (z.castLE i.isLt.le))) → post ys s' ⦄
    arguments F lps G xs f
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, ha, hg, hp⟩
  vcgen [arguments, arguments.go_spec h hΓ hf G used xs]
  all_goals try assumption
  next hlen ys t ht he es hd h =>
    choose e hi hgen hty using h
    exact hp _ t ht he es hd ⟨eq_of_beq hlen, fun i => ⟨e i, hi i, hgen i⟩⟩ hty

variable {levels : List Lean.Name} {ls : Array LevelId}
  {u : Param levels.length → RawLevel ℓ} {σ : Metalean.Subst ζ ℓ m n}

theorem Domains.telescope (h : Inference F D E P) (hu : LevelId.Arguments a ls u)
    (hσ : FCtx.Denotes a D ρ H σ) {raw : Fin k → EExpr}
    {ts : (i : Fin k) → Expr ζ levels.length (m + i.val)}
    (ht : ∀ i, F.Generates D levels (raw i) (ts i)) :
    Domains D P a ρ (fun i xs => instantiate F levels (H ++ xs) ls (raw i))
      (fun i es => (ts i){fun p => (⟦u p⟧ : Level ℓ)}.subst (Fin.append σ es)) := by
  intro i ys es post
  constructor
  intro s ⟨hs, _, hd, hp⟩
  arena_mono s at hσ hu
  exact (instantiate_spec h (ht i) _ ls (Fin.append σ es) u ρ post).le_wp s
    ⟨hs, hσ.append hd, hu, hp⟩

theorem Domains.localTelescope {σ : Metalean.Subst ζ levels.length m n} (h : Inference F D E P)
    (hσ : FCtx.Denotes a D ρ H σ) {raw : Fin k → EExpr}
    {ts : (i : Fin k) → Expr ζ levels.length (m + i.val)}
    (ht : ∀ i, F.Generates D levels (raw i) (ts i)) :
    Domains D P a ρ (fun i xs => instantiate F levels (H ++ xs) #[] (raw i))
      (fun i es => (ts i).subst (Fin.append σ es)) := by
  have h := Domains.telescope h .nil hσ ht
  rw [show (fun p => (⟦RawLevel.param p⟧ : Level levels.length)) = Level.param from rfl] at h
  simpa using h

def paramType (F : FEnv) (S : Frontend.Declaration m) (ls : Array LevelId)
    (i : Fin S.sig.nparams) (xs : FCtx) : CheckM ExprId := do
  instantiate F S.levelParams xs ls (← parameter S i)

theorem Domains.params {S : Frontend.Declaration m} {I : Inductive ζ S.sig}
    {u : Param S.sig.nlevels → RawLevel ℓ} (h : Inference F D E P)
    (hu : LevelId.Arguments a ls u) (hg : F.GeneratesHeader D S I) :
    Domains D P a ρ (paramType F S ls) (n := n)
      (fun i es =>
        (I.params.entry (Nat.zero_le i.val) i.isLt){fun p => (⟦u p⟧ : Level ℓ)}.subst es) := by
  intro i ys es post
  constructor
  intro s ⟨hs, he, hd, hp⟩
  have ⟨e, he', ht⟩ := hg.params i
  rw [paramType, he']
  exact (instantiate_spec h ht ys ls es u ρ post).le_wp s ⟨hs, hd, hu.mono he, hp⟩

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a b : LocalArena} {lps : List Lean.Name} {ℓ n m k : Nat}
  {G H : FCtx} {ρ : Nat → Option Nat} {used : UInt64}
  {Γ : Ctx ζ ℓ 0 n} {σ : Metalean.Subst ζ ℓ m n}

def Params (σ : Metalean.Subst ζ ℓ m n) : Prop :=
  ∀ i, ∃ j : Fin n, j.val = i.val ∧ σ i = .var j

theorem Params.wkN (k : Nat) :
    Params (Metalean.Subst.wkN k : Metalean.Subst ζ ℓ m (m + k)) :=
  fun i => ⟨i.castAdd k, rfl, rfl⟩

theorem Params.comp (h : Params σ) (k : Nat) : Params (σ.comp (Metalean.Subst.wkN k)) := by
  intro i
  have ⟨j, hj, he⟩ := h i
  refine ⟨j.castAdd k, hj, ?_⟩
  change (σ i).subst (Metalean.Subst.wkN k) = _
  rw [he]
  rfl

theorem Params.denotes (h : Params σ) (hg : FCtx.Binders a D Γ ρ G used) :
    FCtx.Denotes a D ρ (G.extract 0 m) σ := by
  choose j hj hσ using h
  have hm : m ≤ n := by
    by_contra! hlt
    exact (j ⟨n, hlt⟩).isLt.ne (hj _)
  have he : G.extract 0 m = Array.ofFn fun i =>
      G[(j i).val]'((j i).isLt.trans_eq hg.denotes.size.symm) := by
    apply Array.ext (by simp [hg.denotes.size, hm])
    intro i _ _
    simp [hj]
  rw [he]
  exact .ofFn fun i => (hσ i).symm ▸ hg.denotes.getElem (j i)

def bindTele (F : FEnv) (lps : List Lean.Name) (G H : FCtx) (ls : Array LevelId) :
    {k : Nat} → (Fin k → EExpr) → CheckM (FCtx × FCtx)
  | 0 => fun _ => pure (G, H)
  | k + 1 => fun f => do
    let (xs, ys) ← bindTele F lps G H ls (fun i : Fin k => f i.castSucc)
    let t ← instantiate F lps ys ls (f (Fin.last k))
    let x ← fresh t
    return (xs.push x, ys.push x)

theorem bindTele_spec {ls : Array LevelId} (u : Param lps.length → RawLevel ℓ)
    (h : Inference F D E P) (Γ : Ctx ζ ℓ 0 n) (ρ : Nat → Option Nat) (G H : FCtx)
    (used : UInt64) (σ : Metalean.Subst ζ ℓ m n) (Δ : Ctx ζ lps.length m (m + k))
    (f : Fin k → EExpr) (ht : ∀ i, F.Generates D lps (f i) (Δ.proj i))
    (post : FCtx × FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ FCtx.Binders s.arena D Γ ρ G used ∧ FCtx.Denotes s.arena D ρ H σ ∧
      LevelId.Arguments s.arena ls u ∧
      ∀ xs ys s', P s' → s'.arena.Extends s.arena →
        ∀ ρ' used', FCtx.Binders s'.arena D
          (Γ ++ Δ{fun p => (⟦u p⟧ : Level ℓ)}.substN σ k) ρ' xs used' →
          FCtx.Denotes s'.arena D ρ' ys (σ.liftN k) → post (xs, ys) s' ⦄
    bindTele F lps G H ls f
    ⦃ post; fun _ _ => True ⦄ := by
  induction Δ using Tele.addInduction generalizing post with
  | nil =>
    vcgen [bindTele]
    next hs hg hh _ hp => exact hp _ _ _ hs (.refl _) ρ used hg hh
  | snoc k Δ t ih =>
    constructor
    intro s ⟨hs, hg, hh, hu, hp⟩
    rw [bindTele, MonadicWP.wp_bind_eq]
    have hi := ih (fun i => f i.castSucc) fun i => by simpa using ht i.castSucc
    refine (hi _).le_wp s ⟨hs, hg, hh, hu, ?_⟩
    intro xs ys s₁ hv₁ he₁ ρ₁ used₁ hx hy
    have ht' : F.Generates D lps (f (Fin.last k)) t := by simpa using ht (Fin.last k)
    vcgen [instantiate_spec h ht' ys ls (Metalean.Subst.liftN σ k) u ρ₁]
    all_goals try assumption
    case vc3 => exact hu.mono he₁
    case vc4 s₂ hv₂ _ hd s₃ he₃ hn hf =>
      arena_mono s₂ at hx hy
      have ⟨_, hx'⟩ := hx.fresh he₃.arena s₃.arenaWF hd hn hf
      have hy' := hy.fresh he₃.arena s₃.arenaWF hn hf
      exact hp _ _ _ (h.mono hv₂ he₃) (by arena_mono) _ _ hx' hy'

end Template

end Metalean.Checker.Fast
