/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Typing.Input
public import Metalean.Checker.Fast.Reduction.Projection

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Injectivity.Inversion
import Metalean.Typing.InstLevel
import Metalean.Typing.Env

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena}
  {ρ : Nat → Option Nat} {Γ : Ctx ζ ℓ 0 n} {F : FEnv} {i j r t : ExprId}

variable {b : LocalArena} {G : FCtx} {x y w : ExprId} {l : Nat} {u : Info}

namespace Application

abbrev FunctionType :=
  ∀ {ζ : Sigs} {ℓ n : Nat}, LocalArena → Interpretation ζ → Env ζ → Ctx ζ ℓ 0 n →
    (Nat → Option Nat) → Expr ζ ℓ n → Prop

def Pending (G : FCtx) (xs : List ExprId) (check : Bool) (P : FunctionType)
    (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  ∀ ⦃b : LocalArena⦄, b.Extends a → b.WF →
    ∃ ℓ n, ∃ Γ : Ctx ζ ℓ 0 n, ∃ ρ, Locals b D Γ ρ ∧ E[Γ] ⊢ ok ∧
      (check = true → b.DenotesLevels ℓ) ∧
      (∀ i ∈ xs, ExprId.InferInput G i true b D E Γ ρ) ∧
      ∃ f t, P b D E Γ ρ t ∧ E[Γ] ⊢ f : t ∧
        (check = false → ∃ es u, List.Forall₂ (ExprId.Opens b D E Γ ρ G) xs es ∧
          E[Γ] ⊢ f.appList es : u)

def Applied (G : FCtx) (xs : List ExprId) (check : Bool) (P : FunctionType)
    (r : ExprId) (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  (∀ i ∈ xs, ExprId.Linked a D i ∧ ExprId.Scoped a G.size i) ∧
    Caches.Stable a D E fun a D E Γ ρ =>
      ∀ {f t es}, P a D E Γ ρ t → E[Γ] ⊢ f : t →
        List.Forall₂ (ExprId.Opens a D E Γ ρ G) xs es →
        (check = false → ∃ u, E[Γ] ⊢ f.appList es : u) →
        ∃ u, ExprId.Denotes a D ρ 0 r u ∧ E[Γ] ⊢ f.appList es : u

def Applies (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FCtx) (xs : List ExprId) (check : Bool) (P : FunctionType) :
    CheckM ExprId → Prop :=
  CheckM.Spec F D E (fun a => Pending G xs check P a D E)
    (fun r a => Applied G xs check P r a D E)

def Converts (P Q : FunctionType) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {f t}, P a D E Γ ρ t → E[Γ] ⊢ f : t →
    ∃ u, Q a D E Γ ρ u ∧ E[Γ] ⊢ f : u

def Consumes (G : FCtx) (i : ExprId) (check : Bool) (P Q : FunctionType) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {f t e}, P a D E Γ ρ t → E[Γ] ⊢ f : t →
    ExprId.Opens a D E Γ ρ G i e → (check = false → ∃ u, E[Γ] ⊢ .app f e : u) →
    ∃ u, Q a D E Γ ρ u ∧ E[Γ] ⊢ .app f e : u

def Argument (G : FCtx) (i : ExprId) (check : Bool) (P Q : FunctionType)
    (a : LocalArena) (D : Interpretation ζ) (E : Env ζ) : Prop :=
  ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
    Caches.Stable a D E (Consumes G i check P Q)

variable {P Q : FunctionType} {xs : List ExprId} {check : Bool}

theorem Pending.mono (h : Pending G xs check P a D E) (he : b.Extends a) :
    Pending G xs check P b D E :=
  fun {_} hb => h (hb.trans he)

theorem Pending.convert (h : Pending G xs check P a D E) (hE : E ⊢ ok)
    (hc : Caches.Stable a D E (Converts P Q)) : Pending G xs check Q a D E := by
  intro b he hb
  have ⟨_, _, _, _, hρ, hΓ, hl, hi, f, t, ht, hf, hs⟩ := h he hb
  have ⟨_, hu, hv⟩ := (hc.mono he).apply hb hE hρ hΓ ht hf
  exact ⟨_, _, _, _, hρ, hΓ, hl, hi, _, _, hu, hv, hs⟩

theorem Applied.convert (h : Applied G xs check Q r a D E)
    (hc : Caches.Stable a D E (Converts P Q)) : Applied G xs check P r a D E := by
  have ⟨hi, hr⟩ := h
  refine ⟨hi, ?_⟩
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ f t es ht hf hs
  have ⟨_, hu, hv⟩ := hc pre he hb hd hE hρ hΓ ht hf
  exact hr pre he hb hd hE hρ hΓ hu hv hs

theorem Argument.mono (h : Argument G i check P Q a D E) (he : b.Extends a) :
    Argument G i check P Q b D E := by
  have ⟨hi, hs, hc⟩ := h
  exact ⟨hi.mono he, hs.mono he, hc.mono he⟩

theorem Pending.tail (h : Pending G (i :: xs) check P a D E) (hE : E ⊢ ok)
    (hc : Argument G i check P Q a D E) : Pending G xs check Q a D E := by
  intro b he hb
  have ⟨_, _, _, _, hρ, hΓ, hl, hi, f, t, ht, hf, hs⟩ := h he hb
  have ⟨hj, hj', hc⟩ := hc.mono he
  have ⟨⟨hfv, hg, _⟩, hi⟩ := List.forall_mem_cons.mp hi
  refine ⟨_, _, _, _, hρ, hΓ, hl, hi, ?_⟩
  cases check with
  | false =>
    have ⟨_, _, hy, hz⟩ := hs rfl
    cases hy with
    | cons ho hs =>
      rw [Expr.appList_cons] at hz
      have ⟨_, hu, hv⟩ := hc.apply hb hE hρ hΓ ht hf ho (fun _ => hz.appList_inv.1)
      exact ⟨_, _, hu, hv, fun _ => ⟨_, _, hs, hz⟩⟩
  | true =>
    have ⟨_, ho⟩ := hj.opens hb (hl rfl) hρ hfv hj' hg
    have ⟨_, hu, hv⟩ := hc.apply hb hE hρ hΓ ht hf ho nofun
    exact ⟨_, _, hu, hv, nofun⟩

theorem Applied.cons (h : Applied G xs check Q r a D E)
    (hc : Argument G i check P Q a D E) : Applied G (i :: xs) check P r a D E := by
  have ⟨hi, hr⟩ := h
  have ⟨hj, hj', hc⟩ := hc
  refine ⟨List.forall_mem_cons.mpr ⟨⟨hj, hj'⟩, hi⟩, ?_⟩
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ f t es ht hf hs hv
  cases hs with
  | cons ho hs =>
    simp only [Expr.appList_cons] at hv ⊢
    have ⟨_, hu, hw⟩ := hc pre he hb hd hE hρ hΓ ht hf ho (fun h => by
      have ⟨_, h⟩ := hv h
      exact h.appList_inv.1)
    exact hr pre he hb hd hE hρ hΓ hu hw hs hv

def Binder (G : FCtx) (i : ExprId) (P R Q : FunctionType) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {t}, P a D E Γ ρ t →
    ∃ u v, t = .forallE u v ∧ R a D E Γ ρ u ∧
      ∀ {e}, ExprId.Opens a D E Γ ρ G i e → E[Γ] ⊢ e : u → Q a D E Γ ρ (v.inst e)

variable {R : FunctionType}

theorem Pending.unchecked (h : Pending G (i :: xs) false P a D E) (ha : a.WF)
    (hc : Caches.Stable a D E (Binder G i P R Q)) : Argument G i false P Q a D E := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs⟩ := h (.refl _) ha
  have ⟨_, _, hy, _⟩ := hs rfl
  cases hy with
  | cons ho _ =>
    refine ⟨ho.linked, ho.scoped ha, ?_⟩
    intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ f t e ht hf hx hz
    obtain ⟨_, _, rfl, _, hv⟩ := hc pre he hb hd hE hρ hΓ ht
    have ⟨_, hy⟩ := hz rfl
    have ⟨_, _, hf', hy, _⟩ := hy.app_inv
    have ⟨hd, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf' hf)
    exact ⟨_, hv hx (hd.conv hy), .app hf (hd.conv hy)⟩

def Represents (R : FunctionType) (t : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {u}, R a D E Γ ρ u → ExprId.Denotes a D ρ 0 t u

theorem Pending.checkInput (h : Pending G (i :: xs) true P a D E) (ha : a.WF) (hE : E ⊢ ok)
    (hb : Caches.Stable a D E (Binder G i P R Q))
    (hr : Caches.Stable a D E (Represents R t)) :
    Caches.Realized a D E (i.CheckInput G t) := by
  have ⟨_, _, _, _, hρ, hΓ, _, hi, f, v, hv, hf, _⟩ := h (.refl _) ha
  obtain ⟨_, _, rfl, hu, _⟩ := hb.apply ha hE hρ hΓ hv
  have ⟨_, ht⟩ := hf.regular
  exact ⟨_, _, _, _, hρ, hΓ, hi _ (.head _), _, hr.apply ha hE hρ hΓ hu, ht.forallE_inv.1⟩

theorem Argument.checked (hb : Caches.Stable a D E (Binder G i P R Q))
    (hr : Caches.Stable a D E (Represents R t))
    (hi : ExprId.Linked a D i) (hs : ExprId.Scoped a G.size i)
    (hc : Caches.Stable a D E (i.Checks G t)) : Argument G i true P Q a D E := by
  refine ⟨hi, hs, ?_⟩
  intro ζ' b D' E' pre he ha hd hE ℓ n Γ ρ hρ hΓ f v e hv hf hx _
  obtain ⟨_, _, rfl, hu, hw⟩ := hb pre he ha hd hE hρ hΓ hv
  have ⟨_, ht⟩ := hf.regular
  have hy := hc pre he ha hd hE hρ hΓ hx (hr pre he ha hd hE hρ hΓ hu) ht.forallE_inv.1
  exact ⟨_, hw hx hy, .app hf hy⟩

theorem Applied.nil (h : Caches.Stable a D E (Represents P r)) : Applied G [] check P r a D E := by
  refine ⟨by simp, ?_⟩
  intro ζ' b D' E' pre he ha hd hE ℓ n Γ ρ hρ hΓ f v es hv hf hs _
  cases hs
  exact ⟨_, h pre he ha hd hE hρ hΓ hv, hf⟩

def Opened (G : FCtx) (t : ExprId) : FunctionType :=
  fun a D E Γ ρ => ExprId.Opens a D E Γ ρ G t

theorem represents_inst {args : FCtx} (h : Subst.Applies a (.inst args #[]) 0 i r) :
    Caches.Stable a D E (Represents (Opened args i) r) := by
  intro ζ' b D' E' pre he ha hd hE ℓ n Γ ρ hρ hΓ e ho
  exact ExprId.Opens.inst ho ha (h.mono he)

theorem Represents.convert (h : Caches.Stable a D E (Represents P r)) :
    Caches.Stable a D E (Converts P (Opened #[] r)) := by
  intro ζ' b D' E' pre he ha hd hE ℓ n Γ ρ hρ hΓ f t ht hf
  exact ⟨_, (h pre he ha hd hE hρ hΓ ht).opens ha #[], hf⟩

theorem Pending.typable (h : Pending G xs check P a D E) (ha : a.WF) (hE : E ⊢ ok)
    (hr : Caches.Stable a D E (Represents P t)) :
    Caches.Realized a D E t.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, _, _, hv, hf, _⟩ := h (.refl _) ha
  have ⟨_, ht⟩ := hf.regular
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hr.apply ha hE hρ hΓ hv, ht⟩

theorem Converts.whnf (hr : Caches.Stable a D E (Represents P t))
    (hw : Caches.Stable a D E (t.Reduces r)) :
    Caches.Stable a D E (Converts P (Opened #[] r)) := by
  intro ζ' b D' E' pre he ha hd hE ℓ n Γ ρ hρ hΓ f v hv hf
  have ⟨_, ht⟩ := hf.regular
  have ⟨_, hy, heq⟩ := hw pre he ha hd hE hρ hΓ (hr pre he ha hd hE hρ hΓ hv) ht
  exact ⟨_, hy.opens ha #[], (TypeEq.ofDefEq heq).conv hf⟩

variable {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}

theorem cached_spec (hc : CheckSpec F D E checkAgainst) (i t : ExprId) (k : CheckM ExprId)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => s.Valid F D E ∧ Caches.Realized s.arena D E (i.CheckInput #[] t) ∧
      ∀ s', s'.Valid F D E → s'.arena.Extends s.arena → ExprId.Linked s'.arena D i →
        ExprId.Scoped s'.arena 0 i → Caches.Stable s'.arena D E (i.Checks #[] t) →
        wp k post (fun _ _ => True) s' ⦄
    (do
      unless (← memo i).type.checkedAs Array.isEmpty t do checkAgainst #[] i t
      k)
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, h, hp⟩
  unfold CheckSpec CheckM.Spec at hc
  vcgen -errorOnMissingSpec [hc]
  all_goals try assumption
  case vc1 hm hx =>
    have ⟨_, _, _, _, _, _, ⟨hf, _⟩, _⟩ := h
    have ⟨_, hu⟩ := hf.info
    have ⟨hi, hs, ht⟩ := (hv.memo _ _ hm).type.checks (G := #[]) s.arenaWF hu
      (fun xs he => by cases Array.isEmpty_iff.mp he; exact fun _ _ _ => rfl) hx
    exact hp s hv (.refl _) hi hs ht
  case vc4 hv he hi hs hc => exact hp _ hv he hi hs hc

theorem Applies.cons {k : CheckM ExprId} (hk : Applies F D E G xs check Q k) (hE : E ⊢ ok)
    (post : ExprId → Caches → Prop) {s : Caches} (hv : s.Valid F D E)
    (h : Pending G (i :: xs) check P s.arena D E) (ha : Argument G i check P Q s.arena D E)
    (hp : ∀ r s', s'.Valid F D E → s'.arena.Extends s.arena →
      Applied G (i :: xs) check P r s'.arena D E → post r s') :
    wp k post (fun _ _ => True) s :=
  (hk post).le_wp s ⟨hv, h.tail hE ha,
    fun r s' hv he hr => hp r s' hv he (hr.cons (ha.mono he))⟩

theorem Applies.convert {k : CheckM ExprId} (hk : Applies F D E G xs check Q k) (hE : E ⊢ ok)
    (post : ExprId → Caches → Prop) {s : Caches} (hv : s.Valid F D E)
    (h : Pending G xs check P s.arena D E) (hc : Caches.Stable s.arena D E (Converts P Q))
    (hp : ∀ r s', s'.Valid F D E → s'.arena.Extends s.arena →
      Applied G xs check P r s'.arena D E → post r s') :
    wp k post (fun _ _ => True) s :=
  (hk post).le_wp s ⟨hv, h.convert hE hc,
    fun r s' hv he hr => hp r s' hv he (hr.convert (hc.mono he))⟩

end Application

end

open Application

section

variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena}
  {ρ : Nat → Option Nat} {Γ : Ctx ζ ℓ 0 n} {F : FEnv} {i j r t : ExprId}
  {b : LocalArena} {G args : FCtx} {x y w : ExprId} {u : Info}

theorem InMask.dependent {m : UInt64} (h : InMask 0 m) :
    m &&& (((1 : UInt64) <<< 63) ||| 1) != 0 := by
  apply bne_iff_ne.mpr
  intro he
  have hz (i : Nat) := congrArg (fun x : UInt64 => x.toNat.testBit i) he
  rcases h with ⟨_, h⟩ | h
  · have h₀ := hz 0
    rw [UInt64.toNat_and, Nat.testBit_and, h] at h₀
    contradiction
  have h₁ := hz 63
  rw [UInt64.toNat_and, Nat.testBit_and, h] at h₁
  contradiction

theorem Application.Opened.binder
    (h : InMask 0 u.looseMask → Subst.Applies a (.inst G #[]) 0 i x)
    (args : FCtx) (hn : a.node? t = some (.forallE j y)) (hu : a.info y = some u) :
    Caches.Stable a D E (Binder G i (Opened args t) (Opened args j)
      (Opened (if u.loose == 0 then #[] else args.push x) y)) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho
  arena_mono b at h hn hu
  obtain ⟨_, _, rfl, hj, hz⟩ := ExprId.Opens.apply_forallE ho hb hn hu
  refine ⟨_, _, rfl, hj, ?_⟩
  intro v hv ht
  have hs := hz (x := x) (fun hm => hv.inst hb (h hm)) ht
  unfold Opened
  split
  · next h =>
    have hl := eq_of_beq h
    exact hs.of_inputs hu (.closed hl)
  exact hs

namespace inferApp

variable {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {whnf : ExprId → CheckM ExprId} (hE : E ⊢ ok)
  (hc : CheckSpec F D E checkAgainst) (hw : Normalizes F D E whnf)

theorem prepare_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (G : FCtx)
    (i : ExprId) (dep : Bool) :
    CheckM.Spec F D E (fun _ => True)
      (fun x a => (dep = false → x = i) ∧
        (dep || G.isEmpty → Subst.Applies a (.inst G #[]) 0 i x))
      (if dep then instMany G i else pure i) := by
  intro post
  constructor
  intro s ⟨hv, _, hp⟩
  cases dep with
  | true =>
    exact (Caches.Valid.instMany_spec F D E G i #[] post).le_wp s
      ⟨hv, fun x s' hv he hx => hp x s' hv he ⟨nofun, fun _ => hx⟩⟩
  | false =>
    rw [ite_eq_right (by decide), MonadicWP.wp_pure_eq]
    refine hp _ _ hv (.refl _) ⟨fun _ => rfl, ?_⟩
    intro hg
    cases Array.isEmpty_iff.mp (by simpa using hg)
    exact .empty

include hE hc in
theorem binder_spec (G args : FCtx) (i t : ExprId) (check : Bool) (xs : List ExprId)
    (k : ExprId → FCtx → CheckM ExprId)
    (hk : ∀ y args, Applies F D E G xs check (Opened args y) (k y args)) :
    Applies F D E G (i :: xs) check (Opened args t) (do
      let .forallE j y ← node t | failure
      let u ← info y
      let dep := u.looseMask &&& (((1 : UInt64) <<< 63) ||| 1) != 0
      let x ← if dep then instMany G i else pure i
      if check then
        let j ← instMany args j
        if dep || G.isEmpty then
          unless (← memo x).type.checkedAs Array.isEmpty j do checkAgainst #[] x j
        else checkAgainst G i j
      if u.loose == 0 then return ← k y #[]
      k y (args.push x)) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (node_spec t _).le_wp s
  intro n hn
  cases n <;> try solve | vcgen
  case forallE j y =>
    dsimp only
    rw [MonadicWP.wp_bind_eq]
    apply (info_spec y _).le_wp s
    intro u hu
    rw [← ite_apply, ← apply_ite, MonadicWP.wp_bind_eq]
    apply (prepare_spec F D E G i _ _).le_wp s
    refine ⟨hv, trivial, ?_⟩
    intro x s₁ hv _ ⟨_, hx⟩
    arena_mono s₁ at hn hu h
    have hb := Opened.binder (D := D) (E := E)
      (fun hm => hx (Bool.or_eq_true_iff.mpr (.inl hm.dependent))) args hn hu
    have hk' : Applies F D E G xs check (Opened (if u.loose == 0 then #[] else args.push x) y)
        (if u.loose == 0 then k y #[] else k y (args.push x)) := by
      split <;> exact hk _ _
    split
    · next he =>
      cases he
      rw [MonadicWP.wp_bind_eq]
      apply (Caches.Valid.instMany_spec F D E args j #[] _).le_wp s₁
      refine ⟨hv, ?_⟩
      intro j' s₂ hv he₂ hj
      have hr := represents_inst (D := D) (E := E) hj
      arena_mono s₂ at h hb
      have hj := h.checkInput s₂.arenaWF hE hb hr
      have finish (s₃ : Caches) (hv : s₃.Valid F D E) (he₃ : s₃.arena.Extends s₂.arena)
          (hi : ExprId.Linked s₃.arena D i) (hs : ExprId.Scoped s₃.arena G.size i)
          (hc : Caches.Stable s₃.arena D E (i.Checks G j')) := by
        arena_mono s₃ at h hb hr
        exact hk'.cons hE post hv h (Argument.checked hb hr hi hs hc)
          fun _ _ hv _ => hp _ _ hv (by arena_mono)
      split
      · next hg =>
        have hx := (hx hg).mono he₂
        have ⟨_, _, _, _, hρ, hΓ, hi, ht⟩ := hj
        refine (cached_spec hc x j' _ post).le_wp s₂
          ⟨hv, ⟨_, _, _, _, hρ, hΓ, hi.inst s₂.arenaWF hx, ht⟩, ?_⟩
        intro s₃ hv he₃ hi hs hc
        have hx := hx.mono he₃
        have ⟨hi, hs⟩ := hx.linked_scoped s₃.arenaWF hi hs
        refine finish _ hv he₃ hi hs ?_
        intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ v u ho
        exact hc pre he hb hd hE hρ hΓ ((ho.inst hb (hx.mono he)).opens hb #[])
      rw [MonadicWP.wp_bind_eq]
      apply (hc G i j' _).le_wp s₂
      exact ⟨hv, hj, fun _ _ hv he ⟨hi, hs, hc⟩ => finish _ hv he hi hs hc⟩
    next he =>
      cases Bool.eq_false_iff.mpr he
      exact hk'.cons hE post hv h (h.unchecked s₁.arenaWF hb)
        fun _ _ hv _ => hp _ _ hv (by arena_mono)

include hE hw in
theorem normalize_spec (G args : FCtx) (t : ExprId) (check : Bool) (xs : List ExprId)
    (k : ExprId → FCtx → CheckM ExprId)
    (hk : ∀ y args, Applies F D E G xs check (Opened args y) (k y args)) :
    Applies F D E G xs check (Opened args t) (do
      let mut t := t
      let mut args := args
      unless (← node t) matches .forallE .. do
        t ← whnf (← instMany args t)
        args := #[]
      k t args) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  unfold Normalizes CheckM.Spec at hw
  vcgen -errorOnMissingSpec [hw, Caches.Valid.instMany_spec F D E]
  all_goals try assumption
  case vc1 => exact (hk t args post).le_wp s ⟨hv, h, hp⟩
  case vc4 s' _ he hi =>
    exact (h.mono he).typable s'.arenaWF hE (represents_inst hi)
  case vc5 hi y s₂ hv _ hw =>
    arena_mono s₂ at h hi
    exact (hk y #[]).convert hE post hv h (.whnf (represents_inst hi) hw)
      fun _ _ hv _ => hp _ _ hv (by arena_mono)

include hE hw hc in
theorem go_spec (G : FCtx) (xs : Array ExprId) (check : Bool) (t : ExprId) (args : FCtx)
    (k : Nat) (hk : k ≤ xs.size) :
    Applies F D E G (xs.toList.drop (xs.size - k)) check (Opened args t)
      (go whnf checkAgainst G xs check t args k) := by
  induction k generalizing t args with
  | zero =>
    simp only [Nat.sub_zero, go, List.drop_eq_nil_of_le (le_of_eq (Array.length_toList))]
    intro post
    constructor
    intro s ⟨hv, _, hp⟩
    exact (Caches.Valid.instMany_spec F D E args t #[] post).le_wp s
      ⟨hv, fun r s' hv he hr => hp _ _ hv he (.nil (represents_inst hr))⟩
  | succ k ih =>
    rw [go]
    intro post
    constructor
    intro s ⟨hv, h, hp⟩
    rw [MonadicWP.wp_bind_eq]
    apply (liftOption_spec xs[xs.size - (k + 1)]? _).le_wp s
    intro i hi
    rw [ExprId.drop_args_cons hi, show xs.size - (k + 1) + 1 = xs.size - k by omega] at h hp
    apply (normalize_spec hE hw G args t check (i :: xs.toList.drop (xs.size - k))
      _ _ post).le_wp s ⟨hv, h, hp⟩
    intro y args
    exact binder_spec hE hc G args i y check _ (fun z args => go whnf checkAgainst G xs
      check z args k) fun z args => ih z args (by omega)

include hE hw hc in
theorem spec (G : FCtx) (t : ExprId) (xs : Array ExprId) (check : Bool) :
    Applies F D E G xs.toList check (Opened #[] t) (inferApp whnf checkAgainst G t xs check) := by
  simpa [inferApp] using go_spec hE hc hw G xs check t #[] xs.size le_rfl

end inferApp

end

section

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {a : LocalArena} {F : FEnv}
  {args : FCtx} {lps : List Lean.Name} {ls : Array LevelId}

def Application.Translated (F : FEnv) (lps : List Lean.Name) (ls : Array LevelId)
    (args : FCtx) (t : Export.ExprRef) : FunctionType :=
  fun {ζ ℓ n} a D _ _ ρ v => ∃ (m : Nat) (u : Expr ζ lps.length m)
      (σ : Param lps.length → RawLevel ℓ) (τ : Metalean.Subst ζ ℓ m n),
    F.Reads D lps t u ∧ LevelId.Arguments a ls σ ∧ FCtx.Denotes a D ρ args τ ∧
    u{fun p => (⟦σ p⟧ : Level ℓ)}.subst τ = v

theorem Application.Translated.binder {t j y : Export.ExprRef}
    {hn : (Export.ExprNode.forallE j y).Below t.idx} (i : ExprId)
    (lps : List Lean.Name) (ls : Array LevelId) (args : FCtx)
    (h : F.source.view t = some ⟨.forallE j y, hn⟩) :
    Caches.Stable a D E (Binder #[] i (Translated F lps ls args t)
      (Translated F lps ls args j) (Translated F lps ls (args.push i) y)) := by
  rintro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ v ⟨_, _, σ, τ, hx, hl, hg, rfl⟩
  obtain ⟨_, _, hu, hw, rfl⟩ := hx.forallE_view h
  rw [Expr.inst_forallE, Expr.subst]
  refine ⟨_, _, rfl, ⟨_, _, _, _, hu, hl, hg, rfl⟩, ?_⟩
  intro e ho _
  rw [Expr.inst_subst_lift]
  exact ⟨_, _, _, _, hw, hl, .push hg (ho.nil hb), rfl⟩

theorem Translation.Valid.represents {v : Translation} {t : Export.ExprRef}
    (h : Valid F a lps ls args 0 t v) :
    Caches.Stable a D E (Represents (Translated F lps ls args t) v.value) := by
  rintro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ u ⟨_, _, _, _, ht, hl, hg, rfl⟩
  exact (h.mono (F₂ := F) he (.refl _) (fun _ _ => id)).closed hb hl hg ht

theorem Caches.Valid.translateClosed_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (ls : Array LevelId) (args : FCtx) (t : Export.ExprRef)
    (post : ExprId → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ ∀ r s', Valid F D E s' → s'.arena.Extends s.arena →
      Stable s'.arena D E (Represents (Translated F lps ls args t) r) → post r s' ⦄
    translateClosed F lps ls args t
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  refine (Fast.translateClosed_spec F lps ls args t post).le_wp s ⟨hv.translations, ?_⟩
  intro r s' he _ _ ht _ _ _
  exact hp _ _ (hv.extend he) he.caches.arena ht.represents

variable {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {whnf : ExprId → CheckM ExprId} (hE : E ⊢ ok)
  (hc : CheckSpec F D E checkAgainst) (hw : Normalizes F D E whnf)

include hE hc hw in
theorem inferCall.translate_spec (args : FCtx) (lps : List Lean.Name)
    (ls : Array LevelId) (t : Export.ExprRef) (check : Bool) (xs : Array ExprId) :
    Applies F D E #[] xs.toList check (Translated F lps ls args t) (do
      let u ← translateClosed F lps ls args t
      inferApp whnf checkAgainst #[] u xs check) := by
  intro post
  constructor
  intro s ⟨hv, h, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (Caches.Valid.translateClosed_spec F D E lps ls args t _).le_wp s
  refine ⟨hv, ?_⟩
  intro u s' hv he hr
  exact (inferApp.spec hE hc hw #[] u xs check).convert hE post hv (h.mono he)
    (Represents.convert hr) fun _ _ hv _ => hp _ _ hv (by arena_mono)

include hE hc hw in
theorem inferCall.go_spec (c : FConst) (ls : Array LevelId) (xs : Array ExprId)
    (check : Bool) (t : Export.ExprRef) (args : FCtx) (k : Nat) (hk : args.size + k = xs.size) :
    Applies F D E #[] (xs.toList.drop args.size) check (Translated F c.levelParams ls args t)
      (go F whnf checkAgainst c ls xs check t args k) := by
  induction k generalizing t args with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [go, hk, List.drop_eq_nil_of_le (le_of_eq Array.length_toList)]
    intro post
    constructor
    intro s ⟨hv, _, hp⟩
    exact (Caches.Valid.translateClosed_spec F D E c.levelParams ls args t post).le_wp s
      ⟨hv, fun _ _ hv he hr => hp _ _ hv he (.nil hr)⟩
  | succ k ih =>
    rw [go]
    intro post
    constructor
    intro s ⟨hv, h, hp⟩
    rw [MonadicWP.wp_bind_eq]
    apply (liftOption_spec xs[args.size]? _).le_wp s
    intro i hi
    dsimp only
    rw [MonadicWP.wp_bind_eq]
    apply (liftOption_spec (F.source.view t) _).le_wp s
    intro n hn
    have ht := translate_spec hE hc hw args c.levelParams ls t check (xs.extract args.size xs.size)
    rw [Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by simp)] at ht
    cases n with
    | mk n hb =>
      cases n <;> try exact (ht post).le_wp s ⟨hv, h, hp⟩
      case forallE j y =>
        rw [ExprId.drop_args_cons hi, ← Array.size_push i] at h hp
        have hrec := ih y (args.push i) (by simp; omega)
        have hb := Translated.binder (a := s.arena) (D := D) (E := E) i c.levelParams ls args hn
        cases check with
        | false => exact hrec.cons hE post hv h (h.unchecked s.arenaWF hb) hp
        | true =>
          dsimp only
          rw [ite_eq_left rfl, MonadicWP.wp_bind_eq]
          apply (Caches.Valid.translateClosed_spec F D E c.levelParams ls args j _).le_wp s
          refine ⟨hv, ?_⟩
          intro u s' hv _ hr
          arena_mono s' at h hb
          refine (cached_spec hc i u _ post).le_wp s' ⟨hv, h.checkInput s'.arenaWF hE hb hr, ?_⟩
          intro s'' hv _ hi hs hc
          arena_mono s'' at h hb hr
          have ha := Argument.checked hb hr hi hs hc
          exact hrec.cons hE post hv h ha fun _ _ hv _ => hp _ _ hv (by arena_mono)

include hE hc hw in
theorem inferCall.spec (c : FConst) (ls : Array LevelId) (xs : Array ExprId) (check : Bool) :
    Applies F D E #[] xs.toList check (Translated F c.levelParams ls #[] c.type)
      (inferCall F whnf checkAgainst c ls xs check) := by
  simpa [inferCall] using go_spec hE hc hw c ls xs check c.type
    (Array.emptyWithCapacity xs.size) xs.size (by simp)

end

variable {ζ : Sigs} {ℓ n : Nat} {E : Env ζ} {D : Interpretation ζ} {a b : LocalArena}
  {ρ : Nat → Option Nat} {Γ : Ctx ζ ℓ 0 n} {F : FEnv} {i f r t : ExprId}
  {xs ys : Array ExprId} {G : FCtx} {check : Bool} {e : Expr ζ ℓ n}

theorem ExprId.Opens.appList (h : Opens a D E Γ ρ G i e) (ha : a.WF)
    (hn : a.node? i = some (.app f xs)) :
    ∃ g es, e = g.appList es ∧ Opens a D E Γ ρ G f g ∧
      List.Forall₂ (Opens a D E Γ ρ G) xs.toList es := by
  obtain ⟨g, args, rfl, hf, hx⟩ := h.of_app ha hn
  exact ⟨g, _, Expr.apps_eq_appList _ args, hf, Array.forall₂_ofFn.mpr ⟨rfl, hx⟩⟩

theorem ExprId.InferInput.of_app (h : InferInput G i check a D E Γ ρ) (ha : a.WF)
    (hn : a.node? i = some (.app f xs)) :
    InferInput G f check a D E Γ ρ ∧ ∀ x ∈ xs.toList, InferInput G x true a D E Γ ρ := by
  have ⟨hf, hg, ht⟩ := h
  have ⟨_, hu⟩ := hf.info
  have ⟨hf, hx⟩ := hf.of_app hn
  have ⟨⟨_, hv, hs⟩, hxs⟩ := ha.appInfo hn hu
  have hg := hg _ hu
  refine ⟨⟨hf, (hg.subset hs).at_info hv, ?_⟩, ?_⟩
  · intro h
    have ⟨_, _, ho, ht⟩ := ht h
    obtain ⟨_, _, rfl, hf, _⟩ := ho.appList ha hn
    have ⟨_, hf'⟩ := ht.appList_inv.1
    exact ⟨_, _, hf, hf'⟩
  intro x h
  have hm := Array.mem_toList_iff.mp h
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hm
  have ⟨_, hv, hs⟩ := hxs ⟨j, hj⟩
  exact ⟨hx _ hm, (hg.subset hs).at_info hv, nofun⟩

def Application.Callee (G : FCtx) (f : ExprId) (check : Bool) (P : FunctionType) :
    Caches.Claim :=
  fun a D E Γ ρ => ∀ {e}, ExprId.Opens a D E Γ ρ G f e →
    (check = false → ∃ u, E[Γ] ⊢ e : u) → ∃ t, P a D E Γ ρ t ∧ E[Γ] ⊢ e : t

theorem ExprId.Infers.callee (h : Caches.Stable a D E (f.Infers G t check)) :
    Caches.Stable a D E (Callee G f check (Opened #[] t)) := by
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho hp
  have ⟨_, hu, ht⟩ := h pre he hb hd hE hρ hΓ ho hp
  exact ⟨_, hu.opens hb #[], ht⟩

variable {P : FunctionType}

theorem Application.Pending.app (hE : E ⊢ ok) (h : Caches.Realized a D E (i.InferInput G check))
    (ha : b.Extends a)
    (hn : a.node? i = some (.app f xs)) (hf : ExprId.Linked a D f)
    (hs : ExprId.Scoped a G.size f) (ht : Caches.Stable a D E (Callee G f check P)) :
    Pending G xs.toList check P b D E := by
  intro b' _ hb
  arena_mono b' at hn hf hs ht
  have ⟨_, _, _, _, hρ, hΓ, hl, hi⟩ := h.inferInputLevels (by arena_mono) hb
  have ⟨hf', hx⟩ := hi.of_app hb hn
  refine ⟨_, _, _, _, hρ, hΓ, hl, hx, ?_⟩
  cases check with
  | false =>
    have ⟨_, _, hp⟩ := hi
    have ⟨_, _, ho, hp⟩ := hp rfl
    obtain ⟨_, _, rfl, hf, hx⟩ := ho.appList hb hn
    have ⟨_, hu, hv⟩ := ht.apply hb hE hρ hΓ hf (fun _ => hp.appList_inv.1)
    exact ⟨_, _, hu, hv, fun _ => ⟨_, _, hx, hp⟩⟩
  | true =>
    have ⟨hfv, hg, _⟩ := hf'
    have ⟨_, ho⟩ := hf.opens hb (hl rfl) hρ hfv hs hg
    have ⟨_, hu, hv⟩ := ht.apply hb hE hρ hΓ ho nofun
    exact ⟨_, _, hu, hv, nofun⟩

theorem Application.Applied.infers (h : Applied G xs.toList check P r a D E)
    (ha : a.WF) (hn : a.node? i = some (.app f xs)) (hf : ExprId.Linked a D f)
    (hs : ExprId.Scoped a G.size f) (ht : Caches.Stable a D E (Callee G f check P)) :
    ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧ Caches.Stable a D E (i.Infers G r check) := by
  have ⟨hx, hr⟩ := h
  refine ⟨.app hn hf fun _ hm => (hx _ (Array.mem_toList_iff.mpr hm)).1,
    .app ha hn hs fun _ hm => (hx _ (Array.mem_toList_iff.mpr hm)).2, ?_⟩
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho hp
  obtain ⟨_, _, rfl, hf, hx⟩ := ho.appList hb (he.node hn)
  have ⟨_, hu, hv⟩ := ht pre he hb hd hE hρ hΓ hf fun hc => by
    have ⟨_, hp⟩ := hp hc
    exact hp.appList_inv.1
  exact hr pre he hb hd hE hρ hΓ hu hv hx hp

variable {p : Nat} {ls : Array LevelId} {c : FConst}

theorem Interpretation.Valid.constant (h : D.Valid F E)
    (hn : a.node? f = some (.const p ls)) (hc : F.get? p = some c) (hs : ls.size = c.nlevels) :
    ExprId.Linked a D f ∧ Caches.Stable a D E (Callee G f check
      (Translated F c.levelParams ls #[] c.type)) := by
  have ⟨_, _, _, _, hu, ht, hv, _⟩ := h.entries _ _ hc
  refine ⟨?_, ?_⟩
  · have ⟨_, he⟩ : ∃ e, D.code p ls.size = some e := by rw [hs]; exact ⟨_, hu⟩
    exact .const hn he
  intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho _
  have hf := he.node hn
  have h := ho.closed hb (.closed hb hf rfl)
  obtain ⟨σ, es, hl, hx, rfl⟩ := ExprId.Spine.const_denotes .nil hf h (hd.code _ _ _ hu) hs
  cases hx
  refine ⟨_, ⟨_, _, _, _, ht.map hd, hl, .nil, ?_⟩,
    ((hv.map pre).instLevel (fun j => (⟦σ j⟧ : Level ℓ))).wkClosed⟩
  exact Expr.subst_closed _ _

theorem visit.const_spec (h : D.Valid F E) (p : Nat) (ls : Array LevelId)
    (G : FCtx) (i : ExprId) (check : Bool) :
    Branch F D E G i check (.const p ls) (visit.const F p ls) := by
  unfold visit.const
  intro post
  constructor
  intro s ⟨hv, ⟨_, hn⟩, hp⟩
  vcgen [Caches.Valid.translateClosed_spec F D E]
  case vc1 => exact hv
  case vc2 hc hs _ s' hv he hr =>
    have hn := he.node hn
    have ⟨hf, ht⟩ := h.constant (G := G) (check := check) hn hc (eq_of_beq hs)
    refine hp _ _ hv he ⟨hf, .closed s'.arenaWF hn rfl, ?_⟩
    intro ζ' b D' E' pre he hb hd hE ℓ n Γ ρ hρ hΓ e ho hp
    have ⟨_, hu, hv⟩ := ht pre he hb hd hE hρ hΓ ho hp
    exact ⟨_, hr pre he hb hd hE hρ hΓ hu, hv⟩

variable {checkAgainst : FCtx → ExprId → ExprId → CheckM Unit}
  {whnf : ExprId → CheckM ExprId} {inferOpen : FCtx → ExprId → Bool → CheckM ExprId}
  (hE : E ⊢ ok) (hc : CheckSpec F D E checkAgainst) (hw : Normalizes F D E whnf)
  (hi : ∀ G i c, InferSpec F D E G i c (inferOpen G i c))

include hE hc hw hi in
theorem visit.inferApp_spec (G : FCtx) (i f : ExprId) (xs : Array ExprId) (check : Bool) :
    Branch F D E G i check (.app f xs) (do
      let t ← inferOpen G f check
      inferApp whnf checkAgainst G t xs check) := by
  intro post
  constructor
  intro s ⟨hv, ⟨⟨_, _, _, _, hρ, hΓ, h⟩, hn⟩, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (hi G f check _).le_wp s
  refine ⟨hv, ⟨_, _, _, _, hρ, hΓ, (h.of_app s.arenaWF hn).1⟩, ?_⟩
  intro t s' hv _ ⟨hf, hs, ht⟩
  apply (inferApp.spec hE hc hw G t xs check post).le_wp s'
  have ht := ExprId.Infers.callee ht
  arena_mono s' at hρ h hn
  refine ⟨hv, Pending.app hE ⟨_, _, _, _, hρ, hΓ, h⟩ (.refl _) hn hf hs ht, ?_⟩
  intro r s'' hv _ hr
  arena_mono s'' at hn hf hs ht
  exact hp _ _ hv (by arena_mono) (hr.infers s''.arenaWF hn hf hs ht)

theorem ExprId.Opens.instArgs {xs ys : List ExprId} {es : List (Expr ζ ℓ n)}
    (h : List.Forall₂ (Opens a D E Γ ρ G) xs es)
    (ha : a.WF) (he : a.Extends b)
    (hs : List.Forall₂ (Subst.Applies b (.inst G #[]) 0) xs ys) :
    List.Forall₂ (Opens a D E Γ ρ #[]) ys es := by
  induction hs generalizing es with
  | nil => cases h; exact .nil
  | cons hi _ ih =>
    cases h with
    | cons ho h => exact .cons ((ho.inst ha (hi.mono he)).opens ha #[]) (ih h)

theorem Application.Pending.inst {xs ys : List ExprId}
    (h : Pending G xs check P a D E)
    (hs : List.Forall₂ (Subst.Applies a (.inst G #[]) 0) xs ys) :
    Pending #[] ys check P a D E := by
  intro b he hb
  have ⟨_, _, _, _, hρ, hΓ, hl, hi, _, _, ht, hf, hp⟩ := h he hb
  refine ⟨_, _, _, _, hρ, hΓ, hl, ?_, _, _, ht, hf, ?_⟩
  · exact hs.forall_mem hi fun h hi => hi.inst hb (h.mono he)
  intro hc
  have ⟨_, _, ho, hv⟩ := hp hc
  exact ⟨_, _, ExprId.Opens.instArgs ho hb he hs, hv⟩

theorem Application.Applied.of_inst {xs ys : List ExprId}
    (h : Applied #[] ys check P r a D E) (ha : a.WF) (he : a.Extends b)
    (hs : List.Forall₂ (Subst.Applies b (.inst G #[]) 0) xs ys) :
    Applied G xs check P r a D E := by
  have ⟨hi, hr⟩ := h
  refine ⟨?_, ?_⟩
  · have hs : List.Forall₂ (fun i j => Subst.Applies b (.inst G #[]) 0 j i) ys xs := hs.flip
    exact hs.forall_mem hi fun h ⟨hl, hv⟩ => (h.mono he).linked_scoped ha hl hv
  intro ζ' a' D' E' pre he' ha' hd hE ℓ n Γ ρ hρ hΓ f t es ht hf ho
  exact hr pre he' ha' hd hE hρ hΓ ht hf (ExprId.Opens.instArgs ho ha' (by arena_mono) hs)

theorem Caches.Valid.instArgs_spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FCtx) (xs : Array ExprId) (post : Array ExprId → Caches → Prop) :
    ⦃ fun s => Valid F D E s ∧ ∀ ys s', Valid F D E s' → s'.arena.Extends s.arena →
      List.Forall₂ (Subst.Applies s'.arena (.inst G #[]) 0) xs.toList ys.toList → post ys s' ⦄
    xs.mapM (instMany G ·)
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hv, hp⟩
  apply (Subst.mapM_spec xs _ (fun a => Subst.Applies a (.inst G #[]) 0)
    Subst.Applies.mono (fun x => Fast.instMany_spec G x #[]) post).le_wp s
  exact ⟨hv.translations.replacements, fun _ _ he hs =>
    hp _ _ (hv.of_subst he) he.caches.arena hs⟩

include hE hc hw hi in
theorem visit.app_spec (hD : D.Valid F E) (G : FCtx) (i f : ExprId)
    (xs : Array ExprId) (check : Bool) :
    Branch F D E G i check (.app f xs) (visit.app F whnf inferOpen checkAgainst G f xs check) := by
  unfold visit.app
  intro post
  constructor
  intro s ⟨hv, ⟨h, hn⟩, hp⟩
  have ha := (inferApp_spec hE hc hw hi G i f xs check post).le_wp s ⟨hv, ⟨h, hn⟩, hp⟩
  rw [MonadicWP.wp_bind_eq]
  apply (node_spec f _).le_wp s
  intro n hf
  cases n <;> try exact ha
  case const p ls =>
    dsimp only
    rw [MonadicWP.wp_bind_eq]
    apply (memo_spec f _).le_wp s
    intro m _
    split <;> try exact ha
    have call (c : FConst) (ys : Array ExprId) (s' : Caches)
        (hget : F.get? p = some c) (hls : ls.size == c.nlevels)
        (hv : s'.Valid F D E) (he : s'.arena.Extends s.arena)
        (hm : List.Forall₂ (Subst.Applies s'.arena (.inst G #[]) 0) xs.toList ys.toList) :
        wp (inferCall F whnf checkAgainst c ls ys check) post (fun _ _ => True) s' := by
      have ⟨hl, ht⟩ := hD.constant (G := G) (check := check) hf hget (eq_of_beq hls)
      have hs := ExprId.Scoped.closed (n := G.size) s.arenaWF hf rfl
      apply (inferCall.spec hE hc hw c ls ys check post).le_wp s'
      refine ⟨hv, (Pending.app hE h he hn hl hs ht).inst hm, ?_⟩
      intro r s'' hv he' hr
      arena_mono s'' at hn hl hs ht
      exact hp _ _ hv (by arena_mono) ((hr.of_inst s''.arenaWF he' hm).infers s''.arenaWF
        hn hl hs ht)
    vcgen -errorOnMissingSpec [Caches.Valid.instArgs_spec F D E]
    case vc1 hget hs hg =>
      cases Array.isEmpty_iff.mp hg
      exact call _ xs s hget hs hv (.refl _) (List.forall₂_same.mpr fun _ _ => .empty)
    case vc2 => exact hv
    case vc3 hget hs _ _ hv he hm => exact call _ _ _ hget hs hv he hm

end Metalean.Checker.Fast
