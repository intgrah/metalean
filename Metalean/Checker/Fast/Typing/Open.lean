/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Locals

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n m k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {a b : LocalArena} {ρ : Nat → Option Nat}
  {G G₁ G₂ : FCtx} {u v : Info} {i r : ExprId} {τ : Metalean.Subst ζ ℓ m n}

def FCtx.Supplies (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (ρ : Nat → Option Nat) (G : FCtx) (u : Info) : Prop :=
  ∀ j, j < u.loose → InMask j u.looseMask → ∀ i, G.bound j = some i →
    ∃ e t, ExprId.Denotes a D ρ 0 i e ∧ E[Γ] ⊢ e : t

def FCtx.Assigns (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (ρ : Nat → Option Nat) (G : FCtx) (u : Info) (τ : Metalean.Subst ζ ℓ m n) : Prop :=
  ∀ j, j < u.loose → InMask j u.looseMask → ∀ x : Fin m, x.val + j + 1 = m →
    ∃ i t, G.bound j = some i ∧ ExprId.Denotes a D ρ 0 i (τ x) ∧ E[Γ] ⊢ τ x : t

theorem FCtx.Supplies.nil : Supplies a D E Γ ρ #[] u :=
  fun _ _ _ _ h => (Nat.not_lt_zero _ (lt_of_bound h)).elim

theorem FCtx.Supplies.mono (h : Supplies a D E Γ ρ G u) (he : b.Extends a) :
    Supplies b D E Γ ρ G u := by
  intro j hl hj i hi
  have ⟨_, _, hd, ht⟩ := h j hl hj i hi
  exact ⟨_, _, hd.mono he, ht⟩

theorem FCtx.Supplies.subset (h : Supplies a D E Γ ρ G u) (hs : v.Subset u) :
    Supplies a D E Γ ρ G v :=
  fun j hl hj => h j (hl.trans_le hs.loose) (hs.looseMask j hj)

theorem FCtx.Supplies.at_info (h : Supplies a D E Γ ρ G u) (hu : a.info i = some u) :
    ∀ v, a.info i = some v → Supplies a D E Γ ρ G v := by
  intro v hv
  cases Option.some.inj (hu.symm.trans hv)
  exact h

theorem FCtx.Supplies.assigns (h : Supplies a D E Γ ρ G u) :
    ∃ τ : Metalean.Subst ζ ℓ G.size n, Assigns a D E Γ ρ G u τ := by
  have hb (j : Fin G.size) : G.bound j.val = some G[j.rev] := by
    simp [bound, Nat.sub_sub, Nat.add_comm]
  choose! τ hτ using fun (j : Fin G.size) hl hm => h j.val hl hm _ (hb j)
  refine ⟨fun x => τ x.rev, ?_⟩
  intro j hl hm x hx
  cases show j = x.rev.val by simp; omega
  have ⟨_, hd, ht⟩ := hτ x.rev hl hm
  exact ⟨_, _, hb x.rev, hd, ht⟩

private theorem FCtx.Assigns.supplies (h : Assigns a D E Γ ρ G u τ)
    (hs : min u.loose G.size ≤ m) : Supplies a D E Γ ρ G u := by
  intro j hl hm i hi
  have hj := (lt_min hl (lt_of_bound hi)).trans_le hs
  have ⟨_, _, hi', hd, ht⟩ := h j hl hm ⟨m - (j + 1), by omega⟩ (by simp; omega)
  cases Option.some.inj (hi'.symm.trans hi)
  exact ⟨_, _, hd, ht⟩

theorem FCtx.Assigns.mono (h : Assigns a D E Γ ρ G u τ) (he : b.Extends a) :
    Assigns b D E Γ ρ G u τ := by
  intro j hl hj x hx
  have ⟨_, _, hi, hd, ht⟩ := h j hl hj x hx
  exact ⟨_, _, hi, hd.mono he, ht⟩

theorem FCtx.Assigns.subset (h : Assigns a D E Γ ρ G u τ) (hs : v.Subset u) :
    Assigns a D E Γ ρ G v τ :=
  fun j hl hj => h j (hl.trans_le hs.loose) (hs.looseMask j hj)

variable {x t : ExprId} {l : Nat}

def FCtx.FreshFor (a : LocalArena) (x : ExprId) (l : Nat) (G : FCtx) (u : Info) : Prop :=
  ∀ j, j < u.loose → InMask j u.looseMask → ∀ y, G.bound j = some y →
    (∃ v, a.info y = some v) ∧ x.FreshFor a l y

theorem FCtx.Supplies.fresh (h : Supplies a D E Γ ρ G u)
    (hf : ∀ j y, InMask j u.looseMask → G.bound j = some y → x.FreshFor a l y) :
    FreshFor a x l G u := by
  intro j hj hm y hy
  have ⟨_, _, hd, _⟩ := h j hj hm y hy
  exact ⟨hd.info, hf _ _ hm hy⟩

theorem FCtx.FreshFor.mono (h : FreshFor a x l G u) (he : b.Extends a) :
    FreshFor b x l G u := by
  intro j hj hm y hy
  have ⟨⟨_, hv⟩, hf⟩ := h j hj hm y hy
  exact ⟨⟨_, he.info hv⟩, hf.mono he hv⟩

theorem FCtx.FreshFor.subset (h : FreshFor a x l G u) (hs : v.Subset u) :
    FreshFor a x l G v :=
  fun j hl hj => h j (hl.trans_le hs.loose) (hs.looseMask j hj)

theorem FCtx.Assigns.push {e w : Expr ζ ℓ n} (h : Assigns a D E Γ ρ G u.under τ)
    (hd : InMask 0 u.looseMask → ExprId.Denotes a D ρ 0 x e) (ht : E[Γ] ⊢ e : w) :
    Assigns a D E Γ ρ (G.push x) u (τ.extend e) := by
  intro j hj hm z hz
  cases z using Fin.lastCases with
  | last =>
    cases show j = 0 by simp at hz; omega
    rw [Metalean.Subst.extend_last]
    exact ⟨_, _, bound_push_zero _ _, hd hm, ht⟩
  | cast z =>
    cases j with
    | zero => simp at hz; omega
    | succ j =>
      have ⟨_, _, hy, hd, ht⟩ := h j (by simp [Info.under]; omega) hm.under z (by simp at hz; omega)
      rw [Metalean.Subst.extend_castSucc]
      exact ⟨_, _, (bound_push_succ _ _ _).trans hy, hd, ht⟩

theorem FCtx.Supplies.push {e w : Expr ζ ℓ n} (h : Supplies a D E Γ ρ G u.under)
    (hd : ExprId.Denotes a D ρ 0 x e) (ht : E[Γ] ⊢ e : w) :
    Supplies a D E Γ ρ (G.push x) u := by
  have ⟨_, hg⟩ := h.assigns
  exact (hg.push (fun _ => hd) ht).supplies (by simp)

theorem FCtx.Assigns.enter {w : Expr ζ ℓ n} (h : Assigns a D E Γ ρ G u.under τ)
    (ha : a.WF) (hx : a.node? x = some (.fvar l t)) (ht : E[Γ] ⊢ w typ)
    (hf : FreshFor a x l G u.under) :
    Assigns a D E (Γ.snoc w) (Locals.bind a ρ x l n) (G.push x) u τ.lift := by
  have ⟨_, hw⟩ := ht
  rw [← Metalean.Subst.extend_comp_wk]
  apply Assigns.push _ (fun _ => .fvar (Fin.last n) hx (by simp) (by simp)) (.varLast hw)
  intro j hj hm z hz
  have ⟨_, _, hy, hd, ht⟩ := h j hj hm z hz
  rw [Metalean.Subst.comp, Expr.subst_wk]
  exact ⟨_, _, hy, (hd.enter ha hx (hf j hj hm _ hy).2 n).wk, ht.wk w⟩

theorem FCtx.Supplies.enter {w : Expr ζ ℓ n} (h : Supplies a D E Γ ρ G u.under)
    (ha : a.WF) (hx : a.node? x = some (.fvar l t)) (ht : E[Γ] ⊢ w typ)
    (hf : FreshFor a x l G u.under) :
    Supplies a D E (Γ.snoc w) (Locals.bind a ρ x l n) (G.push x) u := by
  have ⟨_, hg⟩ := h.assigns
  exact (hg.enter ha hx ht hf).supplies (by simp)

theorem FCtx.Assigns.of_inputs (h : Assigns a D E Γ ρ G₁ u τ) (hg : G₁.Agrees G₂ u) :
    Assigns a D E Γ ρ G₂ u τ := by
  intro j hl hj x hx
  have ⟨i, t, hi, hd, ht⟩ := h j hl hj x hx
  exact ⟨i, t, (hg j hl hj).symm.trans hi, hd, ht⟩

theorem FCtx.Supplies.of_inputs (h : Supplies a D E Γ ρ G₁ u) (hg : G₁.Agrees G₂ u) :
    Supplies a D E Γ ρ G₂ u :=
  fun j hl hj i hi => h j hl hj i ((hg j hl hj).trans hi)

theorem ExprId.Scoped.of_inputs (h : Scoped a G₁.size i)
    (ha : a.WF) (hi : Linked a D i) (hu : a.info i = some u) (hg : G₁.Agrees G₂ u) :
    Scoped a G₂.size i := by
  refine ⟨_, hu, hi.bound ha hu ?_⟩
  intro j hj hl
  have hlt := hl.trans_le (h.loose hu)
  have h : G₁.bound j = some G₁[G₁.size - 1 - j] := by simp [FCtx.bound, hlt]
  exact FCtx.lt_of_bound ((hg j hl hj).symm.trans h)

theorem ExprId.Scoped.mono (h : Scoped a k i) (he : b.Extends a) : Scoped b k i := by
  have ⟨_, hu, hl⟩ := h
  exact ⟨_, he.info hu, hl⟩

def ExprId.Opens (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (ρ : Nat → Option Nat) (G : FCtx) (i : ExprId) (e : Expr ζ ℓ n) : Prop :=
  ∃ (u : Info) (m : Nat) (τ : Metalean.Subst ζ ℓ m n) (v : Expr ζ ℓ (n + m)),
    a.info i = some u ∧ FCtx.Assigns a D E Γ ρ G u τ ∧ Denotes a D ρ m i v ∧
    v.subst (Fin.append Metalean.Subst.id τ) = e

variable {e : Expr ζ ℓ n}

theorem ExprId.Denotes.opens (h : Denotes a D ρ 0 i e) (ha : a.WF) (G : FCtx) :
    Opens a D E Γ ρ G i e := by
  have ⟨u, hu⟩ := h.info
  have hl := h.loose ha hu
  refine ⟨u, 0, Fin.elim0, e, hu, fun j hj => by omega, h, ?_⟩
  simp

theorem ExprId.Linked.opens (h : Linked a D i) (ha : a.WF) (hl : a.DenotesLevels ℓ)
    (hρ : Locals a D Γ ρ) (hf : AllFVars a (fun x => (ρ x.idx).isSome) i)
    (hs : Scoped a G.size i) (hg : ∀ u, a.info i = some u → FCtx.Supplies a D E Γ ρ G u) :
    ∃ e, Opens a D E Γ ρ G i e := by
  have ⟨_, hu, hk⟩ := hs
  have ⟨_, ht⟩ := (hg _ hu).assigns
  have ⟨_, hd⟩ := h.denotes (n := n) ha hl hu hk (by
    intro j v hv
    have ⟨x, _, _, hx, _⟩ := hρ.lookup _ _ hv
    omega) hf
  exact ⟨_, _, _, _, _, hu, ht, hd, rfl⟩

namespace ExprId.Opens

theorem mono (h : Opens a D E Γ ρ G i e) (he : b.Extends a) : Opens b D E Γ ρ G i e := by
  have ⟨_, _, _, _, hu, hg, hd, heq⟩ := h
  exact ⟨_, _, _, _, he.info hu, hg.mono he, hd.mono he, heq⟩

theorem linked (h : Opens a D E Γ ρ G i e) : Linked a D i := by
  have ⟨_, _, _, _, _, _, hd, _⟩ := h
  exact hd.linked

theorem «scoped» (h : Opens a D E Γ ρ G i e) (ha : a.WF) : Scoped a G.size i := by
  have ⟨u, m, _, _, hu, hg, hd, _⟩ := h
  refine ⟨_, hu, hd.linked.bound ha hu ?_⟩
  intro j hj hl
  have := hd.loose ha hu
  have ⟨_, _, hi, _⟩ := hg j hl hj ⟨m - (j + 1), by omega⟩ (by simp; omega)
  exact FCtx.lt_of_bound hi

theorem of_inputs (h : Opens a D E Γ ρ G₁ i e) (hu : a.info i = some u)
    (hs : G₁.Agrees G₂ u) : Opens a D E Γ ρ G₂ i e := by
  have ⟨_, _, _, _, hv, hg, hd, he⟩ := h
  cases Option.some.inj (hv.symm.trans hu)
  exact ⟨_, _, _, _, hv, hg.of_inputs hs, hd, he⟩

theorem inst (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hi : Subst.Applies a (.inst G #[]) 0 i r) :
    Denotes a D ρ 0 r e := by
  obtain ⟨u, m, τ, v, hu, hg, hd, rfl⟩ := h
  have hm : Subst.Maps a D ρ ρ (RawLevel.param : Param ℓ → _)
      (Fin.append (Metalean.Subst.id : Metalean.Subst ζ ℓ n n) τ) m 0 0 (.inst G #[]) i u := by
    apply Subst.Maps.inst_of_bound ha .nil
    intro j hj hm x hx
    have ⟨_, _, hy, hd, _⟩ := hg j hj hm x hx
    exact ⟨_, hy, hd⟩
  have hr := hi.denotes (.refl _) ha hu hm hd
  rw [show (fun p => (⟦RawLevel.param p⟧ : Level ℓ)) = Level.param from rfl] at hr
  simpa using hr

theorem nil (h : Opens a D E Γ ρ #[] i e) (ha : a.WF) : Denotes a D ρ 0 i e :=
  h.inst ha .empty

theorem allFVars (h : Opens a D E Γ ρ G i e) :
    AllFVars a (fun x => (ρ x.idx).isSome) i := by
  have ⟨_, _, _, _, _, _, hd, _⟩ := h
  exact hd.allFVars

theorem supplies (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hu : a.info i = some u) :
    FCtx.Supplies a D E Γ ρ G u := by
  have ⟨_, _, _, _, hv, hg, hd, _⟩ := h
  exact (hg.supplies ((min_le_left _ _).trans (hd.loose ha hv))).at_info hv _ hu

theorem enter {z : Expr ζ ℓ (n + (m + 1))} {w : Expr ζ ℓ n}
    (ha : a.WF) (hu : a.info i = some u)
    (hg : FCtx.Assigns a D E Γ ρ G u.under τ) (hd : Denotes a D ρ (m + 1) i z)
    (hx : a.node? x = some (.fvar l t)) (ht : E[Γ] ⊢ w typ) (hf : x.FreshFor a l i)
    (hs : FCtx.FreshFor a x l G u.under) :
    Opens a D E (Γ.snoc w) (Locals.bind a ρ x l n) (G.push x) i
      (z.subst (Metalean.Subst.lift (Fin.append Metalean.Subst.id τ))) := by
  refine ⟨_, _, _, _, hu, hg.enter ha hx ht hs,
    (hd.enter ha hx hf n).reindex (.wk _ (m + 1)) rfl, ?_⟩
  simp [Metalean.Subst.lift_append]

theorem of_lam {b : ExprId}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.lam t b))
    (hu : a.info i = some u) :
    ∃ w z, e = .lam w z ∧ Opens a D E Γ ρ G t w ∧
      ∀ {x r l}, a.node? x = some (.fvar l r) → E[Γ] ⊢ w typ → x.FreshFor a l i →
        FCtx.FreshFor a x l G u →
        Opens a D E (Γ.snoc w) (Locals.bind a ρ x l n) (G.push x) b z := by
  obtain ⟨_, _, _, _, hu', hg, hd, rfl⟩ := h
  cases Option.some.inj (hu'.symm.trans hu)
  obtain ⟨_, _, ht, hb, rfl⟩ := ha.binderInfo (.inl hn) hu'
  obtain ⟨_, _, rfl, hw, hz⟩ := hd.of_lam hn
  rw [Expr.subst]
  refine ⟨_, _, rfl, ⟨_, _, _, _, ht, hg.subset (.left _ _), hw, rfl⟩, ?_⟩
  intro x r l hx hv hf hs
  exact .enter ha hb (hg.subset (.right _ _)) hz hx hv (hf.binder ha (.inl hn)).2
    (hs.subset (.right _ _))

theorem of_forallE {b : ExprId}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.forallE t b))
    (hu : a.info i = some u) :
    ∃ w z, e = .forallE w z ∧ Opens a D E Γ ρ G t w ∧
      ∀ {x r l}, a.node? x = some (.fvar l r) → E[Γ] ⊢ w typ → x.FreshFor a l i →
        FCtx.FreshFor a x l G u →
        Opens a D E (Γ.snoc w) (Locals.bind a ρ x l n) (G.push x) b z := by
  obtain ⟨_, _, _, _, hu', hg, hd, rfl⟩ := h
  cases Option.some.inj (hu'.symm.trans hu)
  obtain ⟨_, _, ht, hb, rfl⟩ := ha.binderInfo (.inr hn) hu'
  obtain ⟨_, _, rfl, hw, hz⟩ := hd.of_forallE hn
  rw [Expr.subst]
  refine ⟨_, _, rfl, ⟨_, _, _, _, ht, hg.subset (.left _ _), hw, rfl⟩, ?_⟩
  intro x r l hx hv hf hs
  exact .enter ha hb (hg.subset (.right _ _)) hz hx hv (hf.binder ha (.inr hn)).2
    (hs.subset (.right _ _))

theorem apply_forallE {b : ExprId}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.forallE t b))
    (hu : a.info b = some u) :
    ∃ w z, e = .forallE w z ∧ Opens a D E Γ ρ G t w ∧
      ∀ {x y}, (InMask 0 u.looseMask → Denotes a D ρ 0 x y) → E[Γ] ⊢ y : w →
        Opens a D E Γ ρ (G.push x) b (z.inst y) := by
  obtain ⟨_, _, _, _, hv, hg, hd, rfl⟩ := h
  obtain ⟨_, _, ht, hb, rfl⟩ := ha.binderInfo (.inr hn) hv
  cases Option.some.inj (hb.symm.trans hu)
  obtain ⟨_, _, rfl, hw, hz⟩ := hd.of_forallE hn
  rw [Expr.subst]
  refine ⟨_, _, rfl, ⟨_, _, _, _, ht, hg.subset (.left _ _), hw, rfl⟩, ?_⟩
  intro x y hx hy
  refine ⟨_, _, _, _, hb, (hg.subset (.right _ _)).push hx hy, hz, ?_⟩
  rw [Expr.inst_subst_lift, Metalean.Subst.extend, Metalean.Subst.extend, Fin.append_snoc]

theorem of_app {f : ExprId} {xs : Array ExprId}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.app f xs)) :
    ∃ (g : Expr ζ ℓ n) (args : Fin xs.size → Expr ζ ℓ n), e = g.apps args ∧
      Opens a D E Γ ρ G f g ∧ ∀ j, Opens a D E Γ ρ G xs[j] (args j) := by
  obtain ⟨_, _, _, _, hu, hg, hd, rfl⟩ := h
  have ⟨⟨_, hf, hs⟩, hx⟩ := ha.appInfo hn hu
  obtain ⟨_, _, rfl, hw, hz⟩ := hd.of_app_fin hn
  rw [Expr.subst_apps]
  refine ⟨_, _, rfl, ⟨_, _, _, _, hf, hg.subset hs, hw, rfl⟩, ?_⟩
  intro j
  have ⟨_, hi, hs⟩ := hx j
  exact ⟨_, _, _, _, hi, hg.subset hs, hz j, rfl⟩

theorem of_letE {y b : ExprId}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.letE t y b)) :
    ∃ w d z, e = .letE w d z ∧ Opens a D E Γ ρ G t w ∧ Opens a D E Γ ρ G y d ∧
      ∀ {x}, Denotes a D ρ 0 x d → E[Γ] ⊢ d : w → Opens a D E Γ ρ (G.push x) b (z.inst d) := by
  obtain ⟨_, _, _, _, hu, hg, hd, rfl⟩ := h
  obtain ⟨_, _, _, ht, hy, hb, rfl⟩ := ha.letInfo hn hu
  obtain ⟨_, _, _, rfl, hw, hv, hz⟩ := hd.of_letE hn
  rw [Expr.subst]
  have hg' := hg.subset (.left _ _)
  refine ⟨_, _, _, rfl, ⟨_, _, _, _, ht, hg'.subset (.left _ _), hw, rfl⟩,
    ⟨_, _, _, _, hy, hg'.subset (.right _ _), hv, rfl⟩, ?_⟩
  intro x hx hd
  refine ⟨_, _, _, _, hb, (hg.subset (.right _ _)).push (fun _ => hx) hd, hz, ?_⟩
  rw [Expr.inst_subst_lift, Metalean.Subst.extend, Metalean.Subst.extend, Fin.append_snoc]

theorem of_proj {p j : Nat}
    (h : Opens a D E Γ ρ G i e) (ha : a.WF) (hn : a.node? i = some (.proj p j x)) :
    ∃ k w, e = .proj k w ∧ D.field p j = some k ∧ Opens a D E Γ ρ G x w := by
  obtain ⟨_, _, _, _, hu, hg, hd, rfl⟩ := h
  obtain ⟨_, _, hk, hw, rfl⟩ := hd.of_proj hn
  exact ⟨_, _, rfl, hk, _, _, _, _, ha.projInfo hn hu, hg, hw, rfl⟩

end ExprId.Opens

theorem ExprId.Opens.closed (ho : Opens a D E Γ ρ G i e) (ha : a.WF) (hs : Scoped a 0 i) :
    Denotes a D ρ 0 i e := by
  have ⟨_, hu, hl⟩ := hs
  exact (ho.of_inputs (G₂ := #[]) hu (.closed (Nat.eq_zero_of_le_zero hl))).nil ha

end Metalean.Checker.Fast
