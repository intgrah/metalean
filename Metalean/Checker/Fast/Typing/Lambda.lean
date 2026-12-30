/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Conversion.Spec
public import Metalean.Checker.Fast.Typing.Binder

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Injectivity.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {G : FCtx}
  {i j r t x y w : ExprId} {l : Nat} {u : Info}

theorem ExprId.Checks.lam {v z z' : ExprId} {d : Info}
    (hn : a.node? i = some (.lam y v)) (hu : a.info i = some u)
    (hd : a.info t = some d) (hw : Caches.Stable a D E (t.Reduces w))
    (hπ : a.node? w = some (.forallE j z))
    (hr : Subst.Applies a (.inst G #[]) 0 y r) (heq : r.Equivalent a D E j)
    (hx : a.node? x = some (.fvar l r))
    (hf : x.FreshFor a l i) (ht : x.FreshFor a l t) (hg : FCtx.FreshFor a x l G u)
    (hz : Subst.Applies a (.inst #[x] #[]) 0 z z')
    (hc : Caches.Stable a D E (v.Checks (G.push x) z')) :
    Caches.Stable a D E (i.Checks G t) := by
  intro ζ' b D' E' pre he hb hD hE ℓ n Γ ρ hρ hΓ e T ho hT hty
  arena_mono b at hn hu hr ht hπ heq hx hf hg hz
  obtain ⟨A, B, rfl, hA, hB⟩ := ho.of_lam hb hn hu
  have hA := hA.inst hb hr
  have ⟨_, hty⟩ := hty
  have hρ' := hρ.of_restrict hb x l
  have hT' := hT.restrict hb ht
  have ⟨_, hw, hew⟩ := hw pre he hb hD hE hρ' hΓ hT' hty
  obtain ⟨A', T', rfl, hA', hT'⟩ := hw.of_forallE hπ
  have ⟨_, _, hv, hz', _⟩ := hew.right.forallE_ty_inv
  have hA' := hA'.agree (ρ' := ρ) fun _ _ h => (Locals.restrict_eq.mp h).1
  have heq := (heq.symm.map pre hD).defeq hρ hA' hA hE hΓ hv
  have hw := Defeq.snocConv heq hz'
  have hρ' := hρ.enter hb hx hA
  have hB := hB hx ⟨_, heq.right⟩ hf hg
  have ht' := hz.bind hb hx (Locals.bind_self) (hT'.bind hb hx n)
  have hv := hc pre he hb hD hE hρ' (hΓ.snoc ⟨_, heq.right⟩) hB ht' ⟨_, hw⟩
  exact .defeqDF hew.symm (.defeqDF (.forallEDF heq.symm hw hz')
    (.lamDF heq.right hw hw hv hv))

theorem ExprId.Reduces.forallE {z : ExprId} (hw : Caches.Stable a D E (t.Reduces w))
    (ha : a.WF) (hE : E ⊢ ok) (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (ht : t.IsType a D E Γ ρ) (hπ : a.node? w = some (.forallE j z)) :
    ∃ u v, Denotes a D ρ 0 j u ∧ Denotes a D ρ 1 z v ∧
      E[Γ] ⊢ u typ ∧ E[Γ.snoc u] ⊢ v typ := by
  have ⟨_, hd, _, ht⟩ := ht
  have ⟨_, hw, heq⟩ := hw.apply ha hE hρ hΓ hd ht
  obtain ⟨_, _, rfl, hj, hz⟩ := hw.of_forallE hπ
  exact ⟨_, _, hj, hz, heq.right.forallE_inv⟩

theorem ExprId.CheckInput.lam {v z z' : ExprId} (h : CheckInput G i t a D E Γ ρ)
    (ha : a.WF) (hE : E ⊢ ok) (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (hn : a.node? i = some (.lam y v)) (hu : a.info i = some u)
    (hw : Caches.Stable a D E (t.Reduces w)) (hπ : a.node? w = some (.forallE j z))
    (hr : Subst.Applies a (.inst G #[]) 0 y r)
    (hi : Linked a D r) (hs : Scoped a 0 r) (heq : r.Equivalent a D E j)
    (hx : a.node? x = some (.fvar l r))
    (hf : x.FreshFor a l i) (ht : x.FreshFor a l t) (hg : FCtx.FreshFor a x l G u)
    (hz : Subst.Applies a (.inst #[x] #[]) 0 z z') :
    Caches.Realized a D E (v.CheckInput (G.push x) z') := by
  have ⟨he, ht'⟩ := h
  have ⟨_, hl, hd, hρ, hΓ, he⟩ := he.levels ha hρ hΓ
  have ⟨_, hT, hty⟩ := ht'.castLE hl
  have ⟨hu', hb⟩ := he.of_binder ha (.inl hn)
  have ⟨_, hv⟩ := hi.closed ha hd hρ (hu'.inst ha hr).1 hs
  have ⟨_, _, hj, hw, ⟨_, hA⟩, _, hB⟩ := ExprId.Reduces.forallE hw ha hE
    (hρ.of_restrict ha x l) hΓ ⟨_, hT.restrict ha ht, hty⟩ hπ
  have hj := hj.agree (ρ' := ρ) fun _ _ h => (Locals.restrict_eq.mp h).1
  have he := heq.symm.defeq hρ hj hv hE hΓ hA
  have hd := hz.bind ha hx Locals.bind_self (hw.bind ha hx n)
  exact ⟨_, _, _, _, hρ.enter ha hx hv, hΓ.snoc ⟨_, he.right⟩,
    hb _ hu x l r hx hf hg _ ⟨_, he.right⟩, _, hd, _, he.snocConv hB⟩

variable {whnf : ExprId → CheckM ExprId}
  {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {inferOpen : FCtx → ExprId → Bool → CheckM ExprId}
  {inferSortedLevel : ExprId → Bool → CheckM LevelId}
  {isDefEq : ExprId → ExprId → Mode → CheckM Bool}
  (hE : E ⊢ ok) (hw : Normalizes F D E whnf) (hc : CheckSpec F D E checkAgainst)
  (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c))
  (hs : SortSpec F D E inferSortedLevel)
  (heq : ∀ i j m, Compares F D E i j m (isDefEq i j m))

include hE hw hs heq in
theorem checkAgainst.domain_spec (G : FCtx) (i t y v : ExprId)
    (k : ExprId → ExprId → CheckM Unit) (post : Unit → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ Caches.Realized s.arena D E (i.CheckInput G t) ∧
      s.arena.node? i = some (.lam y v) ∧
      ∀ r j z w s', s'.Valid F D E → s'.arena.Extends s.arena →
        Caches.Stable s'.arena D E (t.Reduces w) → s'.arena.node? w = some (.forallE j z) →
        Subst.Applies s'.arena (.inst G #[]) 0 y r → ExprId.Linked s'.arena D r →
        ExprId.Scoped s'.arena 0 r → ExprId.Equivalent s'.arena D E r j →
        wp (k r z) post (fun _ _ => True) s' ⦄
    (show CheckM Unit from do
      let .forallE j z ← node (← whnf t) | failure
      let r ← instMany G y
      if r != j then
        discard (inferSortedLevel r true)
        guard (← isDefEq r j .types)
      k r z)
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, ⟨ℓ, n, Γ, ρ, hρ, hΓ, he, ht⟩, hn, hp⟩
  have hy := (he.of_binder s.arenaWF (.inl hn)).1
  unfold Normalizes CheckM.Spec at hw
  unfold SortSpec CheckM.Spec at hs
  unfold Compares CheckM.Spec at heq
  vcgen -errorOnMissingSpec [hw, hs, heq, Caches.Valid.instMany_spec F D E]
  all_goals try assumption
  case vc2 => exact (show Caches.Realized _ D E t.IsType from ⟨_, _, _, _, hρ, hΓ, ht⟩).typable
  case vc5 s₂ _ _ hr _ =>
    arena_mono s₂ at hρ hy
    exact ⟨_, _, _, _, hρ, hΓ, hy.inst s₂.arenaWF hr⟩
  case vc7 s₁ _ _ hw _ hπ j z he _ _ _ hr _ _ s₃ _ _ hi hs ht' =>
    cases he
    arena_mono s₁ at hρ ht
    have ⟨_, _, hj, _, hu, _⟩ := ExprId.Reduces.forallE hw s₁.arenaWF hE hρ hΓ ht hπ
    arena_mono s₃ at hy hr hρ hj
    have hr := hy.inst s₃.arenaWF hr
    have ⟨_, hl, hd, hρ, hΓ, hr⟩ := hr.levels s₃.arenaWF hρ hΓ
    have ⟨_, hv, ht⟩ := ExprId.Sorted.isType ht' s₃.arenaWF hE hρ hΓ hd hi hs hr.1
    have ⟨_, hu⟩ := hu
    exact ⟨_, _, _, _, hρ, hΓ, _, _, hv, hj.castLE hl, .types ht ⟨_, hu.instLevel _⟩⟩
  case vc8 hw _ hπ j z he _ _ _ hr _ _ _ _ _ hi hs _ _ s₄ hv _ heq hb =>
    cases he
    arena_mono s₄ at hw hπ hr hi hs
    exact hp _ _ _ _ _ hv (by arena_mono) hw hπ hr hi hs (heq hb)
  case vc9 hw _ hπ j z he s₂ hv _ hr hb =>
    cases he
    arena_mono s₂ at hw hπ hρ ht
    have ⟨_, _, hj, _⟩ := ExprId.Reduces.forallE hw s₂.arenaWF hE hρ hΓ ht hπ
    have heq : r = j := by simpa using hb
    subst j
    exact hp _ _ _ _ _ hv (by arena_mono) hw hπ hr hj.linked (hj.scoped s₂.arenaWF) (.inl rfl)

include hE hw hc hs heq in
theorem checkAgainst.lam_spec (G : FCtx) (e t y v : ExprId) :
    Branch F D E G e t (.lam y v)
      (Fast.checkAgainst.lam whnf inferSortedLevel checkAgainst isDefEq G e t y v) := by
  unfold Fast.checkAgainst.lam
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  refine (domain_spec hE hw hs heq G e t y v (fun r z => do
    let x ← enter G e r (some t)
    checkAgainst (G.push x) v (← instMany #[x] z)) post).le_wp s ⟨hv, h, hn, ?_⟩
  intro r j z w s' hv _ hw hπ hr hi hs heq
  have ⟨_, _, Γ, ρ, hρ, hΓ, h⟩ := h
  arena_mono s' at h hn hρ
  have ⟨hi', _, ht, _⟩ := h
  have ⟨_, hd⟩ := ht.info
  unfold CheckSpec CheckM.Spec at hc
  vcgen [hc, Caches.Valid.enter_spec F D E Γ ρ, Caches.Valid.instMany_spec F D E]
  all_goals try assumption
  case vc2 hu =>
    have ⟨_, hg, _⟩ := hi'
    exact hg _ hu
  case vc3 he =>
    cases he
    exact ⟨_, hd⟩
  case vc6 hu _ _ _ _ hx hf ht hg _ s₂ _ _ hz =>
    have ht := ht _ rfl
    arena_mono s₂ at h hρ hn hu hw hπ hr hi hs heq hx hf ht hg
    exact h.lam s₂.arenaWF hE hρ hΓ hn hu hw hπ hr hi hs heq hx hf ht hg hz
  case vc7 hu _ _ _ _ hx hf ht hg _ _ _ _ hz _ s₃ hv _ hv₁ hv₂ hc =>
    have ht := ht _ rfl
    arena_mono s₃ at hn hu hd hw hπ hr hi hs heq hx hf ht hg hz
    have ⟨hi, hs⟩ := hr.linked_scoped s₃.arenaWF hi hs
    exact hp _ _ hv (by arena_mono) ⟨.lam hn hi hv₁, .binder s₃.arenaWF (.inl hn) hs hv₂,
      .lam hn hu hd hw hπ hr heq hx hf ht hg hz hc⟩

variable {check : Bool} {v z : ExprId}

theorem ExprId.Infers.lam {m : Nat}
    (hn : a.node? i = some (.lam t y)) (hr : Subst.Applies a (.inst G #[]) 0 t r)
    (hc : CheckedDomain a D E r check) (he : Entered a G i x r)
    (hi : Caches.Stable a D E (y.Infers (G.push x) v check))
    (hz : Subst.Applies a (.close #[x] m) 0 v z) (hw : a.node? w = some (.forallE r z)) :
    Caches.Stable a D E (i.Infers G w check) := by
  intro ζ' b D' E' pre ha hb hd hE ℓ n Γ ρ hρ hΓ e ho hp
  arena_mono b at he hn hr hw hz
  have ⟨l, _, hx, hu, hf, hg⟩ := he
  obtain ⟨u, d, rfl, ht, hy⟩ := ho.of_lam hb hn hu
  have hv := ht.inst hb hr
  have ⟨hs, hp⟩ : E'[Γ] ⊢ u typ ∧ (check = false → ∃ t, E'[Γ.snoc u] ⊢ d : t) := by
    cases check with
    | true =>
      have ⟨_, _, _, hs⟩ := hc rfl
      have ⟨_, _, hs⟩ := hs pre ha hb hd hE hρ hΓ hv nofun
      exact ⟨⟨_, hs⟩, nofun⟩
    | false =>
      have ⟨_, h⟩ := hp rfl
      have ⟨_, hs, ht, _⟩ := h.lam_inv
      exact ⟨hs, fun _ => ⟨_, ht⟩⟩
  have ⟨_, hd', ht⟩ := hi pre ha hb hd hE (hρ.enter hb hx hv) (hΓ.snoc hs) (hy hx hs hf hg) hp
  have ⟨_, hs⟩ := hs
  have ⟨_, hu⟩ := ht.regular
  exact ⟨_, .forallE hw hv (hz.close hb (hρ.closes x l) hd'),
    .lamDF hs hu hu ht ht⟩

include hE hi hs in
theorem visit.lam_spec (G : FCtx) (i : ExprId) (check : Bool) (t y : ExprId) :
    Branch F D E G i check (.lam t y) (visit.lam inferOpen inferSortedLevel G i t y check) := by
  unfold visit.lam
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  have ⟨_, _, _, _, hρ, hΓ, h⟩ := h
  rw [MonadicWP.wp_bind_eq]
  apply (Caches.Valid.instMany_spec F D E G t #[] _).le_wp s
  refine ⟨hv, ?_⟩
  intro r s₀ hv _ hr
  have bind (s₁ : Caches) (hv : s₁.Valid F D E) (he : s₁.arena.Extends s₀.arena)
      (hc : ExprId.CheckedDomain s₁.arena D E r check) :
      wp (do
        let x ← enter G i r
        let v ← inferOpen (G.push x) y check
        intern (.forallE r (← closeFVars #[x] v))) post (fun _ _ => True) s₁ := by
    arena_mono s₁ at hr hρ h hn
    apply (binder_spec hE hi G i t r y check _ post).le_wp s₁
    refine ⟨hv, ⟨_, _, _, _, hρ, hΓ, h⟩, .inl hn, hr, hc, ?_⟩
    intro x v s₂ hv _ hl hs hx _ hi
    vcgen
    case vc1 => exact hv.translations.replacements
    case vc2 he₃ _ hz _ s₄ he₄ hw =>
      have hv := hv.of_subst he₃
      arena_mono s₄ at hl hs hn hr hc hx hi hz
      exact hp _ _ (hv.mono he₄) (by arena_mono) ⟨hl, hs, ExprId.Infers.lam hn hr hc hx hi hz hw⟩
  split
  · next hc =>
    cases hc
    have ht := h.domain s.arenaWF (.inl hn)
    rw [discard, LawfulFunctor.map_const, Function.comp_apply, bind_map_left, MonadicWP.wp_bind_eq]
    apply (hs r true _).le_wp s₀
    arena_mono s₀ at hρ ht
    exact ⟨hv, ⟨_, _, _, _, hρ, hΓ, ht.inst s₀.arenaWF hr⟩,
      fun _ _ hv he ⟨hl, hs, hj⟩ => bind _ hv he fun _ => ⟨hl, hs, _, hj⟩⟩
  next hc => exact bind s₀ hv (.refl _) fun h => (hc h).elim

end Metalean.Checker.Fast
