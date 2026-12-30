/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Context
public import Metalean.Normalisation.Read

@[expose] public section

namespace Metalean.Checker.Fast

section

open Normalisation

variable {ζ : Sigs} {ℓ ℓ₁ ℓ₂ n m k : Nat} {E : Env ζ} {D : Interpretation ζ}
  {a : LocalArena} {ρ ρ₁ ρ₂ : Nat → Option Nat} {i : ExprId}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {σ : Metalean.Subst ζ ℓ n m}

theorem Locals.castLE {Γ : Ctx ζ ℓ₁ 0 n} (h : Locals a D Γ ρ) (hl : ℓ₁ ≤ ℓ₂) :
    Locals a D Γ{Level.param ∘ Fin.castLE hl} ρ := by
  refine ⟨?_, h.separated⟩
  intro i v hi
  have ⟨x, j, t, hx, hn, hd⟩ := h.lookup _ _ hi
  exact ⟨x, j, t, hx, hn, (Ctx.get_instL _ Γ x) ▸ hd.castLE hl⟩

theorem Locals.map {ζ₁ ζ₂ : Sigs} {D₁ : Interpretation ζ₁} {D₂ : Interpretation ζ₂}
    {Γ : Ctx ζ₁ ℓ 0 n} {pre : ζ₁ ≤ ζ₂} (h : Locals a D₁ Γ ρ) (hd : D₂.Extends pre D₁) :
    Locals a D₂ (Γ.map pre) ρ := by
  refine ⟨?_, h.separated⟩
  intro i v hi
  have ⟨x, j, t, hx, hn, hu⟩ := h.lookup _ _ hi
  exact ⟨x, j, t, hx, hn, by simpa using hu.map hd⟩

def Locals.Maps (ρ₁ ρ₂ : Nat → Option Nat) (σ : Metalean.Subst ζ ℓ n m) : Prop :=
  ∀ (i : Nat) (x : Fin n), ρ₁ i = some x.val → ∃ y, σ x = .var y ∧ ρ₂ i = some y.val

theorem ExprId.Denotes.subst {e : Expr ζ ℓ n} (h : Denotes a D ρ₁ 0 i e)
    (hσ : Locals.Maps ρ₁ ρ₂ σ) : Denotes a D ρ₂ 0 i (e.subst σ) := by
  refine h.reindex (d := 0) (σ₂ := σ) ⟨fun x hx => by omega, ?_⟩ rfl
  intro j x hj _ _
  have ⟨y, he, hy⟩ := hσ j x hj
  exact ⟨y, he, hy, y.isLt⟩

theorem ExprId.Denotes.of_wk {e : Expr ζ ℓ n} (h : Denotes a D ρ₁ 0 i e.wk)
    (hr : ∀ i v, ρ₁ i = some v → v < n → ρ₂ i = some v) : Denotes a D ρ₂ 0 i e := by
  let σ₁ : Metalean.Subst ζ ℓ (n + 1) n := .extend .id .prop
  let σ₂ : Metalean.Subst ζ ℓ (n + 1) n := .extend .id (.forallE .prop .prop)
  have hx : Locals.Reindex ρ₁ ρ₂ 0 σ₁ σ₂ := by
    refine ⟨fun x hx => by omega, ?_⟩
    intro i x hi _ he
    cases x using Fin.lastCases with
    | last => simp [σ₁, σ₂, Expr.prop] at he
    | cast x => exact ⟨x, by simp [σ₁, Metalean.Subst.id], hr i x hi x.isLt, x.isLt⟩
  simpa [σ₁, Expr.wk_subst_extend] using h.reindex hx (by simp [σ₁, σ₂, Expr.wk_subst_extend])

theorem Locals.Separated.init (h : Separated ρ) (n : Nat) :
    Separated (fun i => (ρ i).filter (· < n)) :=
  fun _ _ _ hi hj => h (Option.filter_eq_some_iff.mp hi).1 (Option.filter_eq_some_iff.mp hj).1

theorem Locals.init {t : Expr ζ ℓ n} (h : Locals a D (Γ.snoc t) ρ) :
    Locals a D Γ (fun i => (ρ i).filter (· < n)) := by
  refine ⟨?_, h.separated.init n⟩
  intro i v hv
  have ⟨hi, hv⟩ := Option.filter_eq_some_iff.mp hv
  have ⟨x, j, r, hx, hn, hd⟩ := h.lookup _ _ hi
  let y : Fin n := ⟨v, of_decide_eq_true hv⟩
  have he : x = y.castSucc := Fin.ext hx
  rw [he, Ctx.get_castSucc] at hd
  refine ⟨y, j, r, rfl, hn, hd.of_wk ?_⟩
  intro i v hi hv
  simp [hi, hv]

theorem Locals.Maps.comp {ρ₃ : Nat → Option Nat} {τ : Metalean.Subst ζ ℓ m k}
    (hσ : Maps ρ₁ ρ₂ σ) (hτ : Maps ρ₂ ρ₃ τ) : Maps ρ₁ ρ₃ (σ.comp τ) := by
  intro i x hi
  have ⟨y, hy, hx⟩ := hσ _ x hi
  have ⟨z, hz, he⟩ := hτ _ y hx
  exact ⟨z, by simp [Metalean.Subst.comp, hy, hz], he⟩

theorem Locals.Maps.wk
    (hr : ∀ i v, ρ₁ i = some v → ρ₂ i = some v) :
    Maps ρ₁ ρ₂ (Metalean.Subst.wk : Metalean.Subst ζ ℓ n (n + 1)) :=
  fun i x hi => ⟨x.castSucc, rfl, hr i x hi⟩

theorem Locals.snoc_of_maps {u : Expr ζ ℓ n} (h : Locals a D Γ ρ₁)
    (hs : Separated ρ₂)
    (hr : Maps ρ₁ ρ₂ (Metalean.Subst.wk : Metalean.Subst ζ ℓ n (n + 1)))
    (hv : ∀ i v, ρ₂ i = some v → ρ₁ i = some v ∨
      v = n ∧ ∃ j t, a.node? ⟨i⟩ = some (.fvar j t) ∧ ExprId.Denotes a D ρ₁ 0 t u) :
    Locals a D (Γ.snoc u) ρ₂ := by
  refine ⟨?_, hs⟩
  intro i v hi
  rcases hv _ _ hi with h₁ | ⟨rfl, j, t, hn, ht⟩
  · have ⟨x, j, t, hx, hn, ht⟩ := h.lookup _ _ h₁
    refine ⟨x.castSucc, j, t, hx, hn, ?_⟩
    rw [Ctx.get_castSucc, ← Expr.subst_wk]
    exact ht.subst hr
  refine ⟨Fin.last _, j, t, rfl, hn, ?_⟩
  rw [Ctx.get_last, ← Expr.subst_wk]
  exact ht.subst hr

private theorem Locals.Maps.extend
    (h : Maps (fun i => (ρ₁ i).filter (· < n)) ρ₂ σ) (y : Fin m)
    (hi : ∀ i, ρ₁ i = some n → ρ₂ i = some y.val) : Maps ρ₁ ρ₂ (σ.extend (.var y)) := by
  intro i x hx
  cases x using Fin.lastCases with
  | last => exact ⟨y, by simp, hi i hx⟩
  | cast x =>
    have ⟨z, he, hz⟩ := h i x (by simp [hx])
    exact ⟨z, by simp [he], hz⟩

theorem Locals.Maps.lift {ρ₃ : Nat → Option Nat}
    (h : Maps (fun i => (ρ₁ i).filter (· < n)) ρ₂ σ)
    (hw : Maps ρ₂ ρ₃ (Metalean.Subst.wk : Metalean.Subst ζ ℓ m (m + 1)))
    (hi : ∀ i, ρ₁ i = some n → ρ₃ i = some m) : Maps ρ₁ ρ₃ σ.lift := by
  rw [← Metalean.Subst.extend_comp_wk]
  exact (h.comp hw).extend (Fin.last m) hi

theorem Locals.amalgamate (h₁ : Locals a D Γ ρ₁) (h₂ : Locals a D Δ ρ₂)
    (hΓ : E[Γ] ⊢ ok) (hΔ : E[Δ] ⊢ ok) :
    ∃ k, ∃ Ξ : Ctx ζ ℓ 0 k, ∃ ρ, ∃ (σ : Metalean.Subst ζ ℓ n k) (τ : Metalean.Subst ζ ℓ m k),
      Locals a D Ξ ρ ∧ Maps ρ₁ ρ σ ∧ Maps ρ₂ ρ τ ∧ E[Ξ] ⊢ σ ⊣ Γ ∧
      Nonempty (Embedding E Δ Ξ τ) := by
  induction hΓ generalizing ρ₁ with
  | nil =>
    exact ⟨_, Δ, ρ₂, Fin.elim0, .id, h₂, fun _ x => x.elim0,
      fun _ x hx => ⟨x, rfl, hx⟩, nofun, ⟨.id hΔ⟩⟩
  | @snoc n Γ t _ ht ih =>
    have ⟨k, Ξ, ρ, σ, τ, hρ, hm, hm', hσ, ⟨w⟩⟩ := ih h₁.init
    have hx := ht.substitution hσ
    by_cases hi : ∃ i, ρ₁ i = some n
    · have ⟨i, hi⟩ := hi
      have ⟨x, j, r, he, hn, hd⟩ := h₁.lookup _ _ hi
      rw [show x = Fin.last n from Fin.ext he, Ctx.get_last] at hd
      have hr : ExprId.Denotes a D ρ 0 r (t.subst σ) :=
        (hd.of_wk (ρ₂ := fun i => (ρ₁ i).filter (· < n)) (by
          intro i v hi hv
          simp [hi, hv])).subst hm
      cases hl : ρ i with
      | some v =>
        have ⟨y, l, z, hy, hz, hd'⟩ := hρ.lookup _ _ hl
        cases Option.some.inj (hn.symm.trans hz)
        have hv : E[Ξ] ⊢ .var y : t.subst σ := by
          rw [hr.unique hd']
          exact w.target.var y
        refine ⟨_, Ξ, ρ, _, τ, hρ, hm.extend y ?_, hm', SubstEq.extend hv hσ, ⟨w⟩⟩
        intro i' hi'
        cases h₁.separated hi hi'
        exact hy.symm ▸ hl
      | none =>
        let ρ' := Function.update ρ i (some k)
        have hw : Maps ρ ρ' (Metalean.Subst.wk : Metalean.Subst ζ ℓ k (k + 1)) := by
          apply Maps.wk
          intro j v hj
          have hne : j ≠ i := by rintro rfl; simp [hl] at hj
          rwa [show ρ' j = ρ j from Function.update_of_ne hne _ _]
        refine ⟨_, Ξ.snoc (t.subst σ), ρ', σ.lift, τ.comp .wk,
          hρ.snoc_of_maps (hρ.separated_snoc i) hw ?_, hm.lift hw ?_,
          hm'.comp hw, SubstEq.lift ht hσ, ⟨w.comp (.wk w.target hx)⟩⟩
        · intro l v hv
          by_cases hli : l = i
          · subst l
            exact .inr ⟨by simpa [ρ'] using hv.symm, j, r, hn, hr⟩
          left
          simpa [ρ', hli] using hv
        intro l hl
        cases h₁.separated hi hl
        simp [ρ']
    have hw : Maps ρ ρ (Metalean.Subst.wk : Metalean.Subst ζ ℓ k (k + 1)) :=
      .wk fun _ _ => id
    exact ⟨_, Ξ.snoc (t.subst σ), ρ, σ.lift, τ.comp .wk,
      hρ.snoc_of_maps hρ.separated hw (fun _ _ => Or.inl),
      hm.lift hw (fun i h => (hi ⟨i, h⟩).elim), hm'.comp hw,
      SubstEq.lift ht hσ, ⟨w.comp (.wk w.target hx)⟩⟩

variable {x y t : ExprId} {l : Nat} {b : LocalArena}

theorem ExprId.FreshFor.mono {u : Info} (h : x.FreshFor a l i) (he : b.Extends a)
    (hu : a.info i = some u) : x.FreshFor b l i := by
  intro v hv
  cases Option.some.inj ((he.info hu).symm.trans hv)
  exact h _ hu

theorem ExprId.FreshFor.binder {t v : ExprId} (h : x.FreshFor a l i)
    (ha : a.WF) (hn : a.node? i = some (.lam t v) ∨ a.node? i = some (.forallE t v)) :
    x.FreshFor a l t ∧ x.FreshFor a l v := by
  have ⟨_, hu⟩ : ∃ u, a.info i = some u := by
    rcases hn with hn | hn <;> exact LocalArena.info_of_node hn
  obtain ⟨_, _, ht, hv, rfl⟩ := ha.binderInfo hn hu
  have ⟨ht', hv'⟩ : t.idx < i.idx ∧ v.idx < i.idx := by
    rcases hn with hn | hn <;> exact ha.nodeBelow hn
  exact ⟨h.of_mask hu ht ht' (Info.Subset.left _ _).localMask,
    h.of_mask hu hv hv' (Info.Subset.right _ _).localMask⟩

theorem ExprId.AllFVars.of_fresh {P Q : ExprId → Prop} (h : AllFVars a P i)
    (ha : a.WF) (hf : x.FreshFor a l i)
    (hp : ∀ y, P y → x.FreshFor a l y → Q y) : AllFVars a Q i := by
  induction h with
  | bvar hn => exact .bvar hn
  | fvar hn hy => exact .fvar hn (hp _ hy hf)
  | sort hn => exact .sort hn
  | const hn => exact .const hn
  | app hn _ _ ih ihs =>
    have ⟨_, hu⟩ := LocalArena.info_of_node hn
    have ⟨⟨_, hv, hs⟩, hx⟩ := ha.appInfo hn hu
    have ⟨hlt, hl⟩ := ha.nodeBelow hn
    refine .app hn (ih (hf.of_mask hu hv hlt hs.localMask)) ?_
    intro y hy
    have ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp hy
    subst y
    have ⟨_, hv, hs⟩ := hx ⟨j, hj⟩
    exact ihs _ hy (hf.of_mask hu hv (hl _ hy) hs.localMask)
  | lam hn _ _ iht ihv =>
    have ⟨ht, hv⟩ := hf.binder ha (.inl hn)
    exact .lam hn (iht ht) (ihv hv)
  | forallE hn _ _ iht ihv =>
    have ⟨ht, hv⟩ := hf.binder ha (.inr hn)
    exact .forallE hn (iht ht) (ihv hv)
  | letE hn _ _ _ iht ihv ihb =>
    have ⟨_, hu⟩ := LocalArena.info_of_node hn
    obtain ⟨_, _, _, ht, hv, hb, rfl⟩ := ha.letInfo hn hu
    have ⟨hlt, hlv, hlb⟩ := ha.nodeBelow hn
    exact .letE hn
      (iht (hf.of_mask hu ht hlt ((Info.Subset.left _ _).trans (.left _ _)).localMask))
      (ihv (hf.of_mask hu hv hlv ((Info.Subset.right _ _).trans (.left _ _)).localMask))
      (ihb (hf.of_mask hu hb hlb (Info.Subset.right _ _).localMask))
  | proj hn _ ih =>
    have ⟨_, hu⟩ := LocalArena.info_of_node hn
    exact .proj hn (ih (hf.of_mask hu (ha.projInfo hn hu) (ha.nodeBelow hn) (fun _ => id)))
  | natLit hn => exact .natLit hn
  | strLit hn => exact .strLit hn
  | byteArrayLit hn => exact .byteArrayLit hn

def Locals.restrict (a : LocalArena) (ρ : Nat → Option Nat) (x : ExprId) (l i : Nat) :
    Option Nat :=
  if i < x.idx ∨ (a.info ⟨i⟩).all (fun u => !u.localMask.toNat.testBit (min l 63)) then ρ i
  else none

theorem Locals.restrict_eq {m v : Nat} :
    restrict a ρ x l m = some v ↔ ρ m = some v ∧ x.FreshFor a l ⟨m⟩ := by
  unfold restrict ExprId.FreshFor
  cases a.info ⟨m⟩ <;> simp
  grind

theorem ExprId.Denotes.restrict {e : Expr ζ ℓ n} (h : Denotes a D ρ k i e)
    (ha : a.WF) (hf : x.FreshFor a l i) : Denotes a D (Locals.restrict a ρ x l) k i e := by
  apply h.congr
  apply h.allFVars.of_fresh ha hf
  intro y hy hm
  have ⟨v, hv⟩ := Option.isSome_iff_exists.mp hy
  exact hv.trans (Locals.restrict_eq.mpr ⟨hv, hm⟩).symm

theorem Locals.of_restrict (h : Locals a D Γ ρ) (ha : a.WF) (x : ExprId) (l : Nat) :
    Locals a D Γ (restrict a ρ x l) := by
  refine ⟨?_, fun _ _ _ hi hj => h.separated (restrict_eq.mp hi).1 (restrict_eq.mp hj).1⟩
  intro m v hv
  have ⟨hm, hf⟩ := restrict_eq.mp hv
  have ⟨z, k, t, hz, hn, ht⟩ := h.lookup m v hm
  exact ⟨z, k, t, hz, hn, ht.restrict ha (hf.fvar ha hn)⟩

def Locals.bind (a : LocalArena) (ρ : Nat → Option Nat) (x : ExprId) (l n : Nat) :
    Nat → Option Nat :=
  Function.update (restrict a ρ x l) x.idx (some n)

@[simp] theorem Locals.bind_self : bind a ρ x l n x.idx = some n := by
  simp [bind]

theorem Locals.enter {u : Expr ζ ℓ n} (h : Locals a D Γ ρ) (ha : a.WF)
    (hx : a.node? x = some (.fvar l t)) (ht : ExprId.Denotes a D ρ 0 t u) :
    Locals a D (Γ.snoc u) (bind a ρ x l n) :=
  (h.of_restrict ha x l).snoc ha hx (ht.restrict ha fun _ _ => .inl (ha.nodeBelow hx))
    fun _ _ h => (restrict_eq.mp h).2

theorem Locals.closes (h : Locals a D Γ ρ) (x : ExprId) (l : Nat) :
    FCtx.Closes #[x] (bind a ρ x l n) ρ n := by
  have hc := FCtx.Closes.singleton (n := n) (ρ := restrict a ρ x l) x fun _ _ hj => by
    have ⟨z, _, _, hz, _⟩ := h.lookup _ _ (restrict_eq.mp hj).1
    exact hz ▸ z.isLt
  refine ⟨hc.bound, ?_⟩
  intro y z hy hz
  have ⟨hr, hl⟩ := hc.free y z hy hz
  exact ⟨(restrict_eq.mp hr).1, hl⟩

theorem ExprId.Denotes.enter {e : Expr ζ ℓ n} (h : Denotes a D ρ k i e) (ha : a.WF)
    (hx : a.node? x = some (.fvar l t)) (hf : x.FreshFor a l i) (m : Nat) :
    Denotes a D (Locals.bind a ρ x l m) k i e :=
  (h.restrict ha hf).update ha hx hf m

theorem ExprId.AllFVars.enter (h : AllFVars a (fun y => (ρ y.idx).isSome) i)
    (ha : a.WF) (hf : x.FreshFor a l i) (m : Nat) :
    AllFVars a (fun y => (Locals.bind a ρ x l m y.idx).isSome) i := by
  apply h.of_fresh ha hf
  intro y hy hm
  have ⟨v, hv⟩ := Option.isSome_iff_exists.mp hy
  unfold Locals.bind
  by_cases he : y.idx = x.idx
  · simp [he]
  rw [Function.update_of_ne he, Locals.restrict_eq.mpr ⟨hv, hm⟩]
  rfl

theorem Locals.restrict_self (ha : a.WF) (hx : a.node? x = some (.fvar l t)) :
    restrict a ρ x l x.idx = none := by
  have ⟨u, hu⟩ := LocalArena.info_of_node hx
  have hm := (ha.fvarInfo hx hu).2
  simp [restrict, hu, hm]

theorem ExprId.Denotes.bind {k : Nat} {e : Expr ζ ℓ n}
    (h : Denotes a D (Locals.restrict a ρ x l) k i e) (ha : a.WF)
    (hx : a.node? x = some (.fvar l t)) (m : Nat) :
    Denotes a D (Locals.bind a ρ x l m) k i e := by
  apply h.agree
  intro j v hj
  have hne : j ≠ x.idx := by
    intro he
    subst j
    rw [Locals.restrict_self ha hx] at hj
    cases hj
  rwa [Locals.bind, Function.update_of_ne hne]

end

end Metalean.Checker.Fast
