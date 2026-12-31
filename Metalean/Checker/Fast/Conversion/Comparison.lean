/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Conversion.Spec
public import Metalean.Checker.Fast.Declaration.Recursor.Saturation

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Typing.Inversion
import Metalean.Injectivity.Inversion
import Metalean.Typing.Structure
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP Acceleration

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i j r t : ExprId}

variable {x y : ExprId} {mode : Mode} {e₁ e₂ : Expr ζ ℓ n} {f g : ExprId}
  {xs ys : Array ExprId}

theorem Mode.Typed.left (h : mode.Typed E Γ e₁ e₂) : ∃ t, E[Γ] ⊢ e₁ : t := by
  cases h with
  | types ht _ =>
    have ⟨_, h⟩ := ht
    exact ⟨_, h⟩
  | terms h _ | majors h _ _ _ | arguments h _ => exact ⟨_, h⟩

theorem Mode.Typed.symm (h : mode.Typed E Γ e₁ e₂) : mode.Typed E Γ e₂ e₁ := by
  cases h with
  | types h₁ h₂ => exact .types h₂ h₁
  | terms h₁ h₂ => exact .terms h₂ h₁
  | majors h₁ h₂ h₃ h₄ => exact .majors h₂ h₁ h₄ h₃
  | arguments h₁ h₂ => exact .arguments h₂ h₁

theorem ExprId.Comparable.mono (h : Caches.Realized a D E (i.Comparable j mode))
    (he : b.Extends a) : Caches.Realized b D E (i.Comparable j mode) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, h₁, h₂, ht⟩ := h
  exact ⟨_, _, _, _, hρ.mono he, hΓ, _, _, h₁.mono he, h₂.mono he, ht⟩

theorem ExprId.Comparable.symm (h : Caches.Realized a D E (i.Comparable j mode)) :
    Caches.Realized a D E (j.Comparable i mode) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, h₁, h₂, ht⟩ := h
  exact ⟨_, _, _, _, hρ, hΓ, _, _, h₂, h₁, ht.symm⟩

theorem ExprId.Comparable.left (h : Caches.Realized a D E (i.Comparable j mode)) :
    Caches.Realized a D E i.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, h₁, _, ht⟩ := h
  have ⟨_, hv⟩ := ht.left
  exact ⟨_, _, _, _, hρ, hΓ, _, _, h₁, hv⟩

open scoped Domain in
theorem Mode.Typed.ind_ne_forallE {ι : IndSig} {s : Fin ι.nsorts}
    {v : IndArgs ζ ℓ n ι} {is : Metalean.Subst ζ ℓ (ι.nindices s) n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (u : Expr ζ ℓ n) (w : Expr ζ ℓ (n + 1)) :
    ¬ E[Γ] ⊢ v.ind s is ≡ .forallE u w typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, IndArgs.ind, eval_eq E Γ (.ind ..), evaluate, inductiveCode, eval_pi, pi] at e

open scoped Domain in
theorem Mode.Typed.sort_ne_forallE {l : Level ℓ}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (u : Expr ζ ℓ n) (w : Expr ζ ℓ (n + 1)) :
    ¬ E[Γ] ⊢ .sort l ≡ .forallE u w typ := by
  intro h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_eq E Γ (.sort _), evaluate, eval_pi, pi] at e

theorem ExprId.Comparable.recr {p q : Nat} {c : FConst} {r : FRecursor}
    {ls₁ ls₂ : Array LevelId}
    (h : Caches.Realized a D E (i.Comparable j mode)) (hw : D.WF F E) (hr : F.Recursors D E)
    (hs₁ : Spine a i f xs) (hs₂ : Spine a j g ys)
    (hf : a.node? f = some (.const p ls₁)) (hg : a.node? g = some (.const p ls₂))
    (hc : F.get? p = some c) (hq : c.entry = .recr q) (hd : F.recursors[q]? = some r)
    (hx : xs[r.common + r.numIndices]? = some x) (hy : ys[r.common + r.numIndices]? = some y) :
    Caches.Realized a D E (x.Comparable y .terms) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  have ⟨_, ht₁⟩ := ht.left
  have ⟨_, ht₂⟩ := ht.symm.left
  have ⟨_, _, _, _, _, _, hx, hv₁⟩ := hs₁.recr_major hw hr hf hc hq hd hx hi hΓ ht₁
  have ⟨_, _, _, _, _, _, hy, hv₂⟩ := hs₂.recr_major hw hr hg hc hq hd hy hj hΓ ht₂
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hx, hy, .majors hv₁ hv₂
    (Mode.Typed.ind_ne_forallE hw.env hΓ) (Mode.Typed.ind_ne_forallE hw.env hΓ)⟩

theorem ExprId.Comparable.proj {p q k l : Nat}
    (h : Caches.Realized a D E (i.Comparable j mode)) (hE : E ⊢ ok)
    (hs₁ : Spine a i f xs) (hs₂ : Spine a j g ys)
    (hf : a.node? f = some (.proj p k x)) (hg : a.node? g = some (.proj q l y)) :
    Caches.Realized a D E (x.Comparable y .terms) ∧
    ∀ {b}, b.Extends a → p = q → k = l → x.Equivalent b D E y → f.Equivalent b D E g := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  have ⟨_, _, hf', ht₁, _⟩ := hs₁.typed hi ht.left
  have ⟨_, _, hg', ht₂, _⟩ := hs₂.typed hj ht.symm.left
  obtain ⟨_, _, hm₁, hx, rfl⟩ := hf'.of_proj hf
  obtain ⟨_, _, hm₂, hy, rfl⟩ := hg'.of_proj hg
  obtain ⟨_, v, _, _, pr, j, rfl, hp, hv, h₁, _⟩ := Defeq.proj_typed hE hΓ ht₁
  have ⟨_, _, _, _, _, _, _, _, _, h₂, _⟩ := Defeq.proj_typed hE hΓ ht₂
  refine ⟨⟨_, _, _, _, hρ, hΓ, _, _, hx, hy, .majors h₁ h₂
    (Mode.Typed.ind_ne_forallE hE hΓ) (Mode.Typed.ind_ne_forallE hE hΓ)⟩, ?_⟩
  intro b _ hpq hkl hxy
  cases hpq
  cases hkl
  cases Option.some.inj (hm₁.symm.trans hm₂)
  arena_mono b at hρ hx hy hf' hg'
  have heq := hxy.defeq hρ hx hy hE hΓ h₁
  have ha : E[_] ⊢ v ≡ v args := ⟨rfl, rfl, hp, hv⟩
  exact .of_defeq hρ hΓ hf' hg' (pr.projection_congr hE (.id hΓ) j ha heq)

theorem LevelId.Denotes.eq_of_cast {ℓ₁ ℓ₂ : Nat} {i j : LevelId}
    {u₁ v₁ : RawLevel ℓ₁} {u₂ v₂ : RawLevel ℓ₂}
    (hi₁ : Denotes a.level? i u₁) (hj₁ : Denotes a.level? j v₁)
    (hi₂ : Denotes a.level? i u₂) (hj₂ : Denotes a.level? j v₂)
    (h : (⟦u₁⟧ : Level ℓ₁) = ⟦v₁⟧) : (⟦u₂⟧ : Level ℓ₂) = ⟦v₂⟧ := by
  let hl₁ := le_max_left ℓ₁ ℓ₂
  let hl₂ := le_max_right ℓ₁ ℓ₂
  have he : (⟦u₂{RawLevel.param ∘ Fin.castLE hl₂}⟧ : Level (Nat.max ℓ₁ ℓ₂)) =
      ⟦v₂{RawLevel.param ∘ Fin.castLE hl₂}⟧ := by
    rw [(hi₂.castLE hl₂).unique (hi₁.castLE hl₁), (hj₂.castLE hl₂).unique (hj₁.castLE hl₁),
      Level.mk_inst, Level.mk_inst, h]
  have ⟨τ, ht⟩ := (Fin.castLE_injective hl₂).surjective_comp_right'
    (fun _ => Level.zero) (@Level.param ℓ₂)
  rw [Level.mk_inst, Level.mk_inst] at he
  change (fun p : Fin ℓ₂ => τ (p.castLE hl₂)) = Level.param at ht
  change (⟦u₂⟧ : Level ℓ₂){Level.param ∘ Fin.castLE hl₂} =
    (⟦v₂⟧ : Level ℓ₂){Level.param ∘ Fin.castLE hl₂} at he
  simpa [Function.comp_def, ht] using congrArg (fun u : Level (Nat.max ℓ₁ ℓ₂) => u{τ}) he

def LevelId.Equal (a : LocalArena) (i j : LevelId) : Prop :=
  ∀ {ℓ} {u v : RawLevel ℓ}, Denotes a.level? i u → Denotes a.level? j v →
    (⟦u⟧ : Level ℓ) = ⟦v⟧

theorem isDefEqLevel_sound (ℓ : Nat) (i j : LevelId) (post : Bool → Caches → Prop) :
    ⦃ fun s => ∀ b, (b = true → LevelId.Equal s.arena i j) → post b s ⦄
    isDefEqLevel ℓ i j
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [isDefEqLevel]
  case vc1 hp he =>
    cases eq_of_beq he
    exact hp true fun _ _ _ _ h₁ h₂ => congrArg _ (h₁.unique h₂)
  case vc2 hp _ _ _ =>
    apply hp
    intro he _ _ _ h₁ h₂
    exact l₁.property.eq_of_cast l₂.property h₁ h₂ (of_decide_eq_true he)

theorem isDefEqLevels_sound (ℓ : Nat) (ls₁ ls₂ : Array LevelId)
    (post : Bool → Caches → Prop) :
    ⦃ fun s => ∀ b,
      (b = true → ls₁.size = ls₂.size ∧
        ∀ (k : Nat) (i j : LevelId), ls₁[k]? = some i → ls₂[k]? = some j →
          LevelId.Equal s.arena i j) → post b s ⦄
    isDefEqLevels ℓ ls₁ ls₂
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [isDefEqLevels, isDefEqLevel_sound] invariants
  | inv1 => by
    rename_i s₀ _ _
    exact fun pref _ _ s => s = s₀ ∧
      ∀ k ∈ pref, ∀ (i j : LevelId), ls₁[k]? = some i → ls₂[k]? = some j →
        LevelId.Equal s.arena i j
  all_goals grind [Std.Internal.LawfulMemForInId.mem_toList_iff]

theorem ExprId.Denotes.const_eq {p : Nat} {ls₁ ls₂ : Array LevelId} {k : Nat}
    (h₁ : Denotes a D ρ k f e₁) (h₂ : Denotes a D ρ k g e₂)
    (hf : a.node? f = some (.const p ls₁)) (hg : a.node? g = some (.const p ls₂))
    (hl : ls₁.size = ls₂.size)
    (hv : ∀ (k : Nat) (i j : LevelId), ls₁[k]? = some i → ls₂[k]? = some j →
      LevelId.Equal a i j) : e₁ = e₂ := by
  obtain ⟨_, σ₁, hc, hs₁, rfl⟩ := h₁.of_const hf
  have ⟨_, σ₂, _, hs₂, _⟩ := h₂.of_const hg
  let τ := fun j : Fin ls₁.size => σ₂ (j.cast hl)
  have hd := Denotes.const_of_size (us := τ) (k := k) (n := n) (ρ := ρ)
    hg hc hl.symm fun j => hs₂ (j.cast hl)
  have he : (fun j => (⟦σ₁ j⟧ : Level ℓ)) = fun j => (⟦τ j⟧ : Level ℓ) := by
    funext j
    exact hv _ _ _ (Array.getElem?_eq_getElem j.isLt) (Array.getElem?_eq_getElem (j.cast hl).isLt)
      (hs₁ j) (hs₂ (j.cast hl))
  rw [he]
  exact hd.unique h₂

theorem ExprId.Comparable.const {p : Nat} {ls₁ ls₂ : Array LevelId}
    (h : Caches.Realized a D E (i.Comparable j mode))
    (hs₁ : Spine a i f xs) (hs₂ : Spine a j g ys)
    (hf : a.node? f = some (.const p ls₁)) (hg : a.node? g = some (.const p ls₂))
    (hl : ls₁.size = ls₂.size ∧ ∀ (k : Nat) (i j : LevelId),
      ls₁[k]? = some i → ls₂[k]? = some j → LevelId.Equal a i j) :
    f.Equivalent a D E g := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  have ⟨_, _, hf', ht₁, _⟩ := hs₁.typed hi ht.left
  have ⟨_, _, hg', _⟩ := hs₂.typed hj ht.symm.left
  cases hf'.const_eq hg' hf hg hl.1 hl.2
  exact .of_defeq hρ hΓ hf' hg' ht₁

theorem ExprId.Comparable.sort {l₁ l₂ : LevelId}
    (h : Caches.Realized a D E (i.Comparable j mode))
    (hi : a.node? i = some (.sort l₁)) (hj : a.node? j = some (.sort l₂))
    (hl : LevelId.Equal a l₁ l₂) : i.Equivalent a D E j := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd₁, hd₂, ht⟩ := h
  obtain ⟨_, hu, rfl⟩ := hd₁.of_sort hi
  obtain ⟨_, hv, rfl⟩ := hd₂.of_sort hj
  have ⟨_, hu'⟩ := ht.left
  rw [← hl hu hv] at hd₂
  exact .of_defeq hρ hΓ hd₁ hd₂ hu'

end

section

variable {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n m k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}

variable {D : Interpretation ζ} {a : LocalArena} {ρ : Nat → Option Nat} {i f : ExprId}
  {args : Array ExprId} {p : Nat} {ls : Array LevelId}

theorem Interpretation.Declares.exact_arity {u : Expr ζ ℓ' m} (h : D.Declares p u)
    (hE : E ⊢ ok) (hs : ExprId.Spine a i f args) (hf : a.node? f = some (.const p ls))
    (hd : ExprId.Denotes a D ρ k i e) (hl : ls.size = ℓ') (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ e : t) (ht' : ∀ v w, ¬ E[Γ] ⊢ t ≡ .forallE v w typ)
    (hu : ∀ (σ : Param ℓ' → Level ℓ) (τ : Metalean.Subst ζ ℓ m n) v w,
      ¬ E[Γ] ⊢ u{σ}.subst τ : .forallE v w) :
    args.size = m := by
  have hlen : m ≤ args.size := by
    have ⟨Δ, hc⟩ := h
    obtain ⟨σ, xs, _, hx, rfl⟩ := hs.const_denotes hf hd hc hl
    have he := hx.length_eq
    rw [Array.length_toList] at he
    rw [he]
    rw [Ctx.lam_instL] at ht
    exact Ctx.lam_arity hE hΓ ht' ht
  have ⟨_, _, ys, _, hx, hr⟩ := h.saturated hE hs hf hd hl hlen
  have he := hx.length_eq
  cases ys with
  | nil => simpa using he
  | cons y ys =>
    have hy := (hr.eq hΓ ht).right
    have ⟨⟨_, hv⟩, _⟩ := Defeq.appList_inv (f := .app _ _) (xs := ys) hy
    have ⟨_, _, hf, _, _⟩ := hv.app_inv
    exact False.elim (hu _ _ _ _ hf)

end

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i j r t : ExprId}

variable {mode : Mode} {f g x y : ExprId} {xs ys : Array ExprId} {us vs : List ExprId}
  {equal : ExprId → ExprId → Mode → CheckM Bool}

def ExprId.Applied (i j : ExprId) (us vs : List ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∃ f g es ts t t₁ t₂,
    Denotes a D ρ 0 i (Expr.appList f es) ∧
    Denotes a D ρ 0 j (Expr.appList g ts) ∧
    List.Forall₂ (Denotes a D ρ 0) us es ∧ List.Forall₂ (Denotes a D ρ 0) vs ts ∧
    E[Γ] ⊢ f ≡ g : t ∧ E[Γ] ⊢ f.appList es : t₁ ∧ E[Γ] ⊢ g.appList ts : t₂

theorem ExprId.Applied.head (hE : E ⊢ ok)
    (h : Caches.Realized a D E (i.Comparable j mode))
    (hs₁ : Spine a i f xs) (hs₂ : Spine a j g ys) (hfg : f.Equivalent a D E g) :
    Caches.Realized a D E (i.Applied j xs.toList ys.toList) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hi, hj, ht⟩ := h
  have ⟨_, _, hf, hv, _, _, hi, he, ht₁⟩ := hs₁.typed hi ht.left
  have ⟨_, _, hg, _, _, _, hj, hu, ht₂⟩ := hs₂.typed hj ht.symm.left
  exact ⟨_, _, _, _, hρ, hΓ, _, _, _, _, _, _, _, hi, hj, he, hu, hfg.defeq hρ hf hg hE hΓ hv,
    ht₁, ht₂⟩

theorem ExprId.Applied.cons (hE : E ⊢ ok)
    (h : Caches.Realized a D E (i.Applied j (x :: us) (y :: vs))) :
    Caches.Realized a D E (x.Comparable y .arguments) ∧
    ∀ {b}, b.Extends a → x.Equivalent b D E y → Caches.Realized b D E (i.Applied j us vs) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, _, _, _, _, hi, hj, hus, hvs, hfg, ht₁, ht₂⟩ := h
  cases hus with | @cons _ _ _ ds hx hus =>
  cases hvs with | @cons _ _ _ es hy hvs =>
  have ⟨⟨_, hv₁⟩, _⟩ := Defeq.appList_inv (f := .app _ _) (xs := ds) ht₁
  have ⟨⟨_, hv₂⟩, _⟩ := Defeq.appList_inv (f := .app _ _) (xs := es) ht₂
  have ⟨_, _, hf, ha, _⟩ := hv₁.app_inv
  have ⟨_, _, hg, hb, _⟩ := hv₂.app_inv
  have hfg := Defeq.retype hE hΓ hfg hf
  have ⟨hd, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfg.right hg)
  refine ⟨⟨_, _, _, _, hρ, hΓ, _, _, hx, hy, .arguments ha (hd.symm.conv hb)⟩, ?_⟩
  intro b _ hxy
  arena_mono b at hρ hx hy hi hj hus hvs
  have heq := hxy.defeq hρ hx hy hE hΓ ha
  exact ⟨_, _, _, _, hρ, hΓ, .app _ _, .app _ _, ds, es, _, _, _, hi, hj,
    hus, hvs, hfg.app heq, ht₁, ht₂⟩

theorem ExprId.Applied.nil (h : Caches.Realized a D E (i.Applied j [] [])) :
    i.Equivalent a D E j := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, _, _, _, _, hi, hj, hu, hv, hfg, _, _⟩ := h
  cases hu
  cases hv
  exact .of_defeq hρ hΓ hi hj hfg

theorem alignment_spec (F : FEnv) (i j : ExprId) (post : Alignment → Caches → Prop) :
    ⦃ fun s => ∀ z, post z s ⦄
    alignment F i j
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [alignment]
  all_goals solve_by_elim

theorem canEta_spec (F : FEnv) (i : ExprId) (post : Bool → Caches → Prop) :
    ⦃ fun s => ∀ v, post v s ⦄
    canEta F i
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [canEta]
  all_goals solve_by_elim

theorem canEliminate_spec (F : FEnv) (i : ExprId) (post : Bool → Caches → Prop) :
    ⦃ fun s => ∀ v, post v s ⦄
    canEliminate F i
    ⦃ post; fun _ _ => True ⦄ := by
  induction i using canEliminate.induct generalizing post with
  | case1 i ih =>
    rw [canEliminate]
    constructor
    intro s hp
    vcgen
    all_goals try exact hp _
    case vc5 c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact c.property
    case vc6 => assumption
    case vc7 x _ => exact x.property

theorem equalArgs.next_none {u : Subarray ExprId}
    (h : Std.Stream.next? u = none) : u.toList = [] := by
  simp [Std.Stream.next?] at h
  have hlen : u.size = 0 := by rw [Subarray.size_eq]; omega
  exact List.length_eq_zero_iff.mp (by rw [Subarray.length_toList, hlen])

theorem equalArgs.next_cons {u v : Subarray ExprId}
    (h : Std.Stream.next? u = some (x, v)) : u.toList = x :: v.toList := by
  simp only [Std.Stream.next?] at h
  split at h
  · rename_i he
    cases Option.some.inj h
    rw [Subarray.toList_eq_drop_take, Subarray.toList_eq_drop_take]
    have hl : u.start < (u.array.toList.take u.stop).length := by
      simp [he, Nat.lt_of_lt_of_le he u.stop_le_array_size]
    rw [List.drop_eq_getElem_cons hl]
    simp [Subarray.start, Subarray.stop, Subarray.array]
  contradiction

theorem equalArgs.loop_spec (hE : E ⊢ ok)
    (hc : ∀ i j m, Compares F D E i j m (equal i j m))
    (i j : ExprId) (xs ys : Array ExprId) :
    CheckM.Spec F D E
      (fun a => xs.size = ys.size ∧ Caches.Realized a D E (i.Applied j xs.toList ys.toList))
      (fun v a => v = true → i.Equivalent a D E j) (do
        for x in xs, y in ys[*...*] do
          if x != y then
            unless ← equal x y .arguments do return false
        return true) := by
  intro post
  constructor
  intro s ⟨hv, ⟨hl, ha⟩, hp⟩
  unfold Compares CheckM.Spec at hc
  vcgen [hc] invariants
  | inv1 => fun _ suff u b => b.Valid F D E ∧ b.arena.Extends s.arena ∧
    suff.length = u.toList.length ∧ Caches.Realized b.arena D E (i.Applied j suff u.toList)
  case vc1 => exact hv
  case vc2 => exact .refl _
  case vc3 =>
    change (ForIn.toList xs).length = ys[*...*].toList.length
    simp [hl]
  case vc4 =>
    change Caches.Realized _ D E (i.Applied j (ForIn.toList xs) ys[*...*].toList)
    simpa using ha
  case vc5 | vc6 | vc9 | vc11 | vc16 | vc17 => assumption
  case vc7 hl _ hn | vc8 hl _ hn =>
    rw [equalArgs.next_none hn] at hl
    simp at hl
  case vc10 h _ _ hh _ =>
    rw [equalArgs.next_cons hh] at h
    exact (ExprId.Applied.cons hE h).1
  case vc12 => arena_mono
  case vc13 hl _ _ _ hh _ _ _ _ _ _ _ | vc18 hl _ _ _ hh _ =>
    rw [equalArgs.next_cons hh] at hl
    exact Nat.succ.inj hl
  case vc14 h _ _ hh _ _ _ _ he heq hr =>
    rw [equalArgs.next_cons hh] at h
    exact (ExprId.Applied.cons hE h).2 he (heq hr)
  case vc15 hv _ _ _ => exact hp _ _ hv (by arena_mono) nofun
  case vc19 h _ _ hh he =>
    rw [equalArgs.next_cons hh] at h
    exact (ExprId.Applied.cons hE h).2 (.refl _) (.inl (by simpa using he))
  case vc20 hv he hl h =>
    rw [List.length_nil, eq_comm, List.length_eq_zero_iff] at hl
    rw [hl] at h
    exact hp true _ hv he fun _ => ExprId.Applied.nil h

def ExprId.Matching (a : LocalArena) (f g : ExprId) : Prop :=
  ∀ p ls, a.node? f = some (.const p ls) → ∃ us, a.node? g = some (.const p us)

variable (hw : D.WF F E) (hr : F.Recursors D E)
  (hc : ∀ i j m, Compares F D E i j m (equal i j m))

include hw hc in
theorem equalArgs.heads_spec (ℓ : Nat) (i j : ExprId) (mode : Mode)
    (f g : ExprId) (xs ys : Array ExprId) (k : CheckM Bool) (post : Bool → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ Caches.Realized s.arena D E (i.Comparable j mode) ∧
      ExprId.Spine s.arena i f xs ∧ ExprId.Spine s.arena j g ys ∧
      (∀ s' : Caches, s'.Valid F D E → s'.arena.Extends s.arena →
        f.Equivalent s'.arena D E g → ExprId.Matching s'.arena f g →
        wp k post (fun _ _ => True) s') ∧
      (∀ s' : Caches, s'.Valid F D E → s'.arena.Extends s.arena → post false s') ⦄
    (do
      if f != g then
        match ← node f, ← node g with
        | .const p ls, .const q us =>
          if p != q || !(← isDefEqLevels ℓ ls us) then return false
        | .proj p i e₁, .proj q j e₂ =>
          if p != q || i != j || !(← equal e₁ e₂ .terms) then return false
        | _, _ => return false
      k : CheckM Bool)
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, h, hs₁, hs₂, hp, hn⟩
  unfold Compares CheckM.Spec at hc
  vcgen -errorOnMissingSpec [hc, isDefEqLevels_sound]
  all_goals try exact hn _ hv (.refl _)
  case vc2 hf _ hg p _ q _ hq hp' b hl he =>
    have ⟨heq, hb⟩ : p = q ∧ b = true := by simpa using he
    cases heq
    have hf := hp' ▸ hf
    have hg := hq ▸ hg
    refine hp _ hv (.refl _) (ExprId.Comparable.const h hs₁ hs₂ hf hg (hl hb)) ?_
    intro q us hn
    cases Option.some.inj (hn.symm.trans hf)
    exact ⟨_, hg⟩
  case vc3 => exact hv
  case vc4 hf _ hg _ _ _ _ _ _ hq hp' =>
    exact (ExprId.Comparable.proj h hw.env hs₁ hs₂ (hp' ▸ hf) (hq ▸ hg)).1
  case vc5 hv' he _ _ => exact hn _ hv' he
  case vc6 hf _ hg p i _ q j _ hq hp' b _ hv' he hc hb =>
    have ⟨⟨hpq, hij⟩, hb⟩ : (p = q ∧ i = j) ∧ b = true := by simpa using hb
    have hf := hp' ▸ hf
    have h := (ExprId.Comparable.proj h hw.env hs₁ hs₂ hf (hq ▸ hg)).2 he hpq hij (hc hb)
    refine hp _ hv' he h ?_
    intro _ _ hh
    cases Option.some.inj (hh.symm.trans (he.node hf))
  case vc8 h =>
    have he : f = g := by simpa using h
    cases he
    exact hp _ hv (.refl _) (.inl rfl) fun _ _ hh => ⟨_, hh⟩

include hw hr hc in
theorem equalArgs.scrutiny_spec (i j : ExprId) (mode : Mode)
    (f g : ExprId) (xs ys : Array ExprId) (k : CheckM Bool) (post : Bool → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ Caches.Realized s.arena D E (i.Comparable j mode) ∧
      ExprId.Spine s.arena i f xs ∧ ExprId.Spine s.arena j g ys ∧ ExprId.Matching s.arena f g ∧
      (∀ s' : Caches, s'.Valid F D E → s'.arena.Extends s.arena →
        wp k post (fun _ _ => True) s') ∧
      (∀ s' : Caches, s'.Valid F D E → s'.arena.Extends s.arena → post false s') ⦄
    (do
      if let .const p _ ← node f then
        match (← F.get? p).entry with
        | .def d h =>
          if h == .abbrev || d.scrutiny == .constant then return false
          if let .argument i := d.scrutiny then
            if i < xs.size then
              if ← canEliminate F (← xs[i]?) then return false
              if ← canEliminate F (← ys[i]?) then return false
        | .recr i =>
          let r ← F.recursors[i]?
          let j := r.common + r.numIndices
          if j < xs.size then
            unless ← equal (← xs[j]?) (← ys[j]?) .terms do return false
        | _ => pure ()
      k : CheckM Bool)
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, h, hs₁, hs₂, hm, hp, hn⟩
  unfold Compares CheckM.Spec at hc
  vcgen -errorOnMissingSpec [hc, canEliminate_spec]
  all_goals try exact hn _ hv (.refl _)
  all_goals try exact hp _ hv (.refl _)
  case vc7 => exact hv
  case vc8 hf _ _ hp' _ ht _ hq hd _ _ hx _ hy =>
    have hf := hp' ▸ hf
    have ⟨_, hg⟩ := hm _ _ hf
    exact ExprId.Comparable.recr h hw hr hs₁ hs₂ hf hg ht hq hd hx hy
  case vc9 hv' he _ _ => exact hp _ hv' he
  case vc10 hv' he _ _ => exact hn _ hv' he

include hw hr hc in
theorem equalArgs_spec (ℓ : Nat) (i j : ExprId) (mode : Mode) :
    Compares F D E i j mode (equalArgs F ℓ equal i j) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  unfold equalArgs
  rw [MonadicWP.wp_bind_eq]
  apply (spine_spec i _).le_wp s
  intro f xs hs₁
  dsimp only
  rw [MonadicWP.wp_bind_eq]
  apply (spine_spec j _).le_wp s
  intro g ys hs₂
  dsimp only
  split
  · vcgen
    exact hp false _ hv (.refl _) nofun
  next hl =>
    apply (equalArgs.heads_spec hw hc ℓ i j mode f g xs ys _ post).le_wp s
    refine ⟨hv, h, hs₁, hs₂, ?_, fun _ hv he => hp false _ hv he nofun⟩
    intro s₁ hv _ heq hm
    arena_mono s₁ at h hs₁ hs₂
    apply (equalArgs.scrutiny_spec hw hr hc i j mode f g xs ys _ post).le_wp s₁
    refine ⟨hv, h, hs₁, hs₂, hm, ?_, fun _ hv _ => hp false _ hv (by arena_mono) nofun⟩
    intro s₂ hv _
    arena_mono s₂ at h hs₁ hs₂ heq
    have ha := ExprId.Applied.head hw.env h hs₁ hs₂ heq
    exact (equalArgs.loop_spec hw.env hc i j xs ys post).le_wp s₂
      ⟨hv, ⟨by simpa using hl, ha⟩, fun _ _ hv _ => hp _ _ hv (by arena_mono)⟩

end Metalean.Checker.Fast
