/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.Spec

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Injectivity.Inversion
import Metalean.Typing.InstLevel

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

variable {ζ : Sigs} {E : Env ζ} {D : Interpretation ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a : LocalArena} {ρ : Nat → Option Nat} {F : FEnv} {i r : ExprId}

def ExprId.Typable (i : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∃ e t, Denotes a D ρ 0 i e ∧ E[Γ] ⊢ e : t

def ExprId.IsType (i : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∃ e, Denotes a D ρ 0 i e ∧ E[Γ] ⊢ e typ

def ExprId.InferInput (G : FCtx) (i : ExprId) (check : Bool) : Caches.Claim :=
  fun a D E Γ ρ => AllFVars a (fun x => (ρ x.idx).isSome) i ∧
    (∀ u, a.info i = some u → FCtx.Supplies a D E Γ ρ G u) ∧
    (check = false → ∃ e t, Opens a D E Γ ρ G i e ∧ E[Γ] ⊢ e : t)

def ExprId.CheckInput (G : FCtx) (i t : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => i.InferInput G true a D E Γ ρ ∧ t.IsType a D E Γ ρ

def ExprId.Sorted (i : ExprId) (l : LevelId) (check : Bool) : Caches.Claim :=
  fun {_ ℓ _} a D E Γ ρ => ∀ {e}, Denotes a D ρ 0 i e → (check = false → ∃ u, E[Γ] ⊢ e : u) →
    ∃ v : RawLevel ℓ, LevelId.Denotes a.level? l v ∧ E[Γ] ⊢ e : .sort ⟦v⟧

def InferSpec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (G : FCtx) (i : ExprId) (check : Bool) : CheckM ExprId → Prop :=
  CheckM.Spec F D E (fun a => Caches.Realized a D E (i.InferInput G check))
    (fun r a => ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
      Caches.Stable a D E (i.Infers G r check))

def visit.Branch (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (G : FCtx) (i : ExprId)
    (check : Bool) (v : ExprNode) : CheckM ExprId → Prop :=
  CheckM.Spec F D E (fun a => Caches.Realized a D E (i.InferInput G check) ∧ a.node? i = some v)
    (fun r a => ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
      Caches.Stable a D E (i.Infers G r check))

def CheckSpec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (f : FCtx → ExprId → ExprId → CheckM Unit) : Prop :=
  ∀ G i t, CheckM.Spec F D E (fun a => Caches.Realized a D E (i.CheckInput G t))
    (fun _ a => ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
      Caches.Stable a D E (i.Checks G t)) (f G i t)

def checkAgainst.Branch (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (G : FCtx) (i t : ExprId)
    (v : ExprNode) : CheckM Unit → Prop :=
  CheckM.Spec F D E (fun a => Caches.Realized a D E (i.CheckInput G t) ∧ a.node? i = some v)
    (fun _ a => ExprId.Linked a D i ∧ ExprId.Scoped a G.size i ∧
      Caches.Stable a D E (i.Checks G t))

def SortSpec (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (f : ExprId → Bool → CheckM LevelId) : Prop :=
  ∀ i check, CheckM.Spec F D E (fun a => Caches.Realized a D E (i.InferInput #[] check))
    (fun l a => ExprId.Linked a D i ∧ ExprId.Scoped a 0 i ∧
      Caches.Stable a D E (i.Sorted l check)) (f i check)

theorem FCtx.Supplies.castLE {ℓ' : Nat} {G : FCtx} {u : Info}
    (h : Supplies a D E Γ ρ G u) (hl : ℓ ≤ ℓ') :
    Supplies a D E Γ{Level.param ∘ Fin.castLE hl} ρ G u := by
  intro j hj hm x hx
  have ⟨_, _, hd, ht⟩ := h j hj hm x hx
  exact ⟨_, _, hd.castLE hl, ht.instLevel _⟩

theorem ExprId.AllFVars.info {P : ExprId → Prop} (h : AllFVars a P i) :
    ∃ u, a.info i = some u := by
  cases h <;> apply LocalArena.info_of_node <;> assumption

theorem ExprId.InferInput.mono {b : LocalArena} {G : FCtx} {check : Bool}
    (h : InferInput G i check a D E Γ ρ) (he : b.Extends a) : InferInput G i check b D E Γ ρ := by
  have ⟨hf, hg, ht⟩ := h
  refine ⟨hf.mono he, ?_, ?_⟩
  · have ⟨_, hv⟩ := hf.info
    exact ((hg _ hv).mono he).at_info (he.info hv)
  intro hc
  have ⟨_, _, hd, ht⟩ := ht hc
  exact ⟨_, _, hd.mono he, ht⟩

theorem Caches.Realized.typable (h : Realized a D E i.IsType) : Realized a D E i.Typable := by
  have ⟨_, _, _, _, hρ, hΓ, _, hd, _, ht⟩ := h
  exact ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩

theorem ExprId.InferInput.castLE {G : FCtx} (h : InferInput G i true a D E Γ ρ)
    {ℓ' : Nat} (hl : ℓ ≤ ℓ') :
    InferInput G i true a D E Γ{Level.param ∘ Fin.castLE hl} ρ := by
  have ⟨hf, hg, _⟩ := h
  exact ⟨hf, fun _ hu => (hg _ hu).castLE hl, nofun⟩

theorem ExprId.InferInput.levels {G : FCtx} (h : InferInput G i true a D E Γ ρ)
    (ha : a.WF) (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok) :
    ∃ (ℓ' : Nat) (hl : ℓ ≤ ℓ'), a.DenotesLevels ℓ' ∧
      let Γ' := Γ{Level.param ∘ Fin.castLE hl}
      Locals a D Γ' ρ ∧ E[Γ'] ⊢ ok ∧ InferInput G i true a D E Γ' ρ := by
  have ⟨_, hl, hd⟩ := ha.denotesLevels ℓ
  exact ⟨_, hl, hd, hρ.castLE hl, hΓ.instLevel _, h.castLE hl⟩

theorem Caches.Realized.inferInputLevels {G : FCtx} {check : Bool} {b : LocalArena}
    (h : Realized a D E (i.InferInput G check)) (he : b.Extends a) (hb : b.WF) :
    ∃ ℓ n, ∃ Γ : Ctx ζ ℓ 0 n, ∃ ρ, Locals b D Γ ρ ∧ E[Γ] ⊢ ok ∧
      (check = true → b.DenotesLevels ℓ) ∧ ExprId.InferInput G i check b D E Γ ρ := by
  have ⟨ℓ, _, _, _, hρ, hΓ, hi⟩ := h
  arena_mono b at hρ hi
  cases check with
  | false => exact ⟨_, _, _, _, hρ, hΓ, nofun, hi⟩
  | true =>
    have ⟨_, _, hd, hρ, hΓ, hi⟩ := hi.levels hb hρ hΓ
    exact ⟨_, _, _, _, hρ, hΓ, fun _ => hd, hi⟩

theorem Caches.Realized.inferred {b : LocalArena} {G : FCtx} {check : Bool}
    (h : Realized a D E (i.InferInput G check)) (he : b.Extends a)
    (hb : b.WF) (hE : E ⊢ ok) (hi : ExprId.Linked b D i) (hs : ExprId.Scoped b G.size i)
    (ht : Stable b D E (i.Infers G r check)) : Realized b D E r.IsType := by
  have ⟨_, _, Γ, ρ, hρ, hΓ, hl, hf, hg, hx⟩ := h.inferInputLevels he hb
  have ⟨_, ho, hp⟩ : ∃ e, ExprId.Opens b D E Γ ρ G i e ∧
      (check = false → ∃ t, E[Γ] ⊢ e : t) := by
    cases check with
    | false =>
      have ⟨_, _, ho, ht⟩ := hx rfl
      exact ⟨_, ho, fun _ => ⟨_, ht⟩⟩
    | true =>
      have ⟨_, ho⟩ := hi.opens hb (hl rfl) hρ hf hs hg
      exact ⟨_, ho, nofun⟩
  have ⟨_, ht, hv⟩ := ht.apply hb hE hρ hΓ ho hp
  exact ⟨_, _, _, _, hρ, hΓ, _, ht, hv.regular⟩

theorem Caches.Realized.checkInput {t : ExprId} {v : Expr ζ ℓ n}
    (hρ : Locals a D Γ ρ) (hΓ : E[Γ] ⊢ ok) (hi : ExprId.AllFVars a (fun z => (ρ z.idx).isSome) i)
    (ht : ExprId.Denotes a D ρ 0 t v) (hv : E[Γ] ⊢ v typ) :
    Realized a D E (i.CheckInput #[] t) :=
  ⟨_, _, _, _, hρ, hΓ, ⟨hi, fun _ _ => .nil, nofun⟩, _, ht, hv⟩

theorem CheckSpec.against {f : FCtx → ExprId → ExprId → CheckM Unit}
    {s : Caches} {t : ExprId} {u : Expr ζ ℓ n} {post : Unit → Caches → Prop}
    (hc : CheckSpec F D E f) (hE : E ⊢ ok) (hv : s.Valid F D E)
    (hρ : Locals s.arena D Γ ρ) (hΓ : E[Γ] ⊢ ok)
    (hf : ExprId.AllFVars s.arena (fun x => (ρ x.idx).isSome) i)
    (ht : ExprId.Denotes s.arena D ρ 0 t u) (hu : E[Γ] ⊢ u typ)
    (hp : ∀ s' : Caches, s'.Valid F D E → s'.arena.Extends s.arena → ExprId.Linked s'.arena D i →
      (∀ {e : Expr ζ ℓ n}, ExprId.Denotes s'.arena D ρ 0 i e → E[Γ] ⊢ e : u) → post () s') :
    wp (f #[] i t) post (fun _ _ => True) s := by
  refine (hc #[] i t post).le_wp s ⟨hv, .checkInput hρ hΓ hf ht hu, ?_⟩
  intro _ s' hv' he ⟨hi, _, h⟩
  arena_mono s' at hρ ht
  exact hp s' hv' he hi fun hd => h.apply s'.arenaWF hE hρ hΓ (hd.opens s'.arenaWF #[]) ht hu

theorem Inference.of_specs (hE : E ⊢ ok)
    (hs : ∀ ℓ, SortSpec F D E (@inferSortedLevel F ℓ))
    (hc : ∀ ℓ, CheckSpec F D E (checkAgainst F ℓ)) :
    Inference F D E (Caches.Valid F D E) := by
  refine ⟨fun h => h.translations, Caches.Valid.extend, ?_, ?_⟩
  · intro ℓ n Γ ρ hΓ i post
    constructor
    intro s ⟨hv, hρ, hf, hp⟩
    refine (hs ℓ i true post).le_wp s ⟨hv, ⟨_, _, Γ, ρ, hρ, hΓ, hf, fun _ _ => .nil, nofun⟩, ?_⟩
    intro l s' hv' he ⟨hi, _, ht⟩
    exact hp l s' hv' he hi fun hd => ht.apply s'.arenaWF hE (hρ.mono he) hΓ hd nofun
  intro ℓ n Γ ρ hΓ i t post
  constructor
  intro s ⟨hv, hρ, hf, ⟨_, ht, hty⟩, hp⟩
  refine (hc ℓ).against hE hv hρ hΓ hf ht hty ?_
  intro s' hv' he hi hc
  exact hp s' hv' he hi fun hu hd => (ht.mono he).unique hu ▸ hc hd

theorem Caches.Realized.inferInput (h : Realized a D E i.Typable) (ha : a.WF) (check : Bool) :
    Realized a D E (i.InferInput #[] check) := by
  have ⟨_, _, _, _, hρ, hΓ, _, _, hd, ht⟩ := h
  exact ⟨_, _, _, _, hρ, hΓ, hd.allFVars, fun _ _ => .nil, fun _ => ⟨_, _, hd.opens ha #[], ht⟩⟩

variable {t : ExprId} {b : LocalArena} {G : FCtx}

theorem ExprId.IsType.mono (h : IsType t a D E Γ ρ) (he : b.Extends a) :
    IsType t b D E Γ ρ := by
  have ⟨_, hd, ht⟩ := h
  exact ⟨_, hd.mono he, ht⟩

theorem ExprId.CheckInput.mono (h : CheckInput G i t a D E Γ ρ) (he : b.Extends a) :
    CheckInput G i t b D E Γ ρ := by
  have ⟨hi, _, hd, ht⟩ := h
  exact ⟨hi.mono he, _, hd.mono he, ht⟩

theorem ExprId.IsType.castLE {ℓ' : Nat} (h : IsType i a D E Γ ρ) (hl : ℓ ≤ ℓ') :
    IsType i a D E Γ{Level.param ∘ Fin.castLE hl} ρ := by
  have ⟨_, hd, _, ht⟩ := h
  exact ⟨_, hd.castLE hl, _, ht.instLevel _⟩

end Metalean.Checker.Fast
