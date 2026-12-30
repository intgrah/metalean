/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Inductive.Block
public import Metalean.Checker.Fast.Declaration.Recursor.Computation

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.List
import Metalean.Typing.Env
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import Metalean.Typing.Inductive.Lifting
import Metalean.Typing.Inductive.Interpret

@[expose] public section

namespace Metalean.Checker.Fast.FRecursor

open Std.WP

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {ι : IndSig} {lps : List Lean.Name}
  {u : ELevel} {v : Level lps.length}

def checkAllowed (ι : IndSig) (u : ELevel) : Bool :=
  ι.hasLargeElim || decide (u = .zero)

private theorem largeElim {I : Inductive ζ ι} (h : InductiveWF E I) (hl : ι.hasLargeElim) :
    I.LargeElim E := by
  have ⟨hi, ha⟩ := h.flags.largeElim hl
  refine ⟨hl, Or.imp_left ?_ ha.symm⟩
  intro hs
  have ⟨hn, hs⟩ := hs
  have shape (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
      ι.nctors s = 1 ∧ (∀ j, (ι.fields s c j).Nonrecursive) ∧
      (ι.hasEta[s] ∧ ι.nindices s = 0 ∨
        I.level = .zero ∧ (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nposFields = 0) := by
    rcases hs s with hz | he | hk
    · exact (Nat.ne_of_gt c.pos hz).elim
    · have ⟨hp, hf⟩ := h.flags.eta s he
      have ⟨_, hc, hi⟩ := h.flags.projections s hp
      exact ⟨hc, hf s c, .inl ⟨he, hi⟩⟩
    have ⟨_, hz, hk⟩ := h.flags.k hk
    have ⟨hc, hf⟩ := hk s
    exact ⟨hc, fun j => (Nat.ne_of_gt j.pos (hf c).2).elim, .inr ⟨hz, hf c⟩⟩
  refine ⟨hn, ?_, fun s c => (shape s c).2.1, ?_, ?_, ?_⟩
  · intro s c₁ c₂
    have hc := (shape s c₁).1
    exact Fin.ext (by omega)
  · intro s c
    have ⟨_, _, hh⟩ := shape s c
    exact hh
  · intro s c f
    exact ((h.ctors s c).ordinary f).levelOK.resolve_left fun h => hi h.2
  intro s c j
  exact ((h.ctors s c).levelOK j).resolve_left fun h => hi h.2

theorem checkAllowed_spec (η : Head ζ (.inductive ι)) (hE : E ⊢ ok)
    (hu : ReadsLevel lps u v) (h : checkAllowed ι u) :
    (E.get η).block.RecAllowed E v := by
  rcases Bool.or_eq_true_iff.mp h with hl | hz
  · exact .inl (largeElim (hE.entryWF η).block hl)
  cases of_decide_eq_true hz
  have ⟨_, he, hv⟩ := hu
  cases he
  exact .inr hv.symm

end

section

open Frontend (Declaration)
open Template

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n m start : Nat} {Γ : Ctx ζ lps.length 0 n}
  {S : Declaration m} {η : Head ζ (.inductive S.sig)}

def Domain.check (F : FEnv) (lps : List Lean.Name) (d : Domain) (G : FCtx) :
    CheckM (RawLevel lps.length) := do
  let e ← d.render F
  return (← sorted F lps G e).2

theorem Domain.check_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) (d : Domain) :
    ChecksLevel D P Γ (fun v => ∃ e, d.Denotes F D lps e ∧ E[Γ] ⊢ e : .sort v)
      (d.check F lps) := by
  intro G ρ used post
  constructor
  intro t ⟨ht, hg, hp⟩
  vcgen [check, sorted_spec h lps G]
  · exact ht
  next he =>
    refine ⟨_, Γ, ρ, used, hΓ, hg, ?_⟩
    intro _ u t' ht' he' v hv' _ hvu
    have ⟨w, hw⟩ := of_render hv hr he hv'
    have ⟨_, he'', ha⟩ := hw.render hv hr hv.wf.env
    cases Option.some.inj (he''.symm.trans he)
    simp only [binderNameHint]
    vcgen
    exact hp u _ ht' he' ⟨w, hw, ((ha.step.of_generates hv').eq hΓ hvu).right⟩

namespace Parameters

def Valid (p : Parameters) (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (Γ : Ctx ζ lps.length 0 n)
    {ι : IndSig} (η : Head ζ (.inductive ι)) : Prop :=
  ∃ a : IndArgs ζ lps.length n ι,
    a.head = η ∧ E[Γ] ⊢ a ≡ a args ∧ ReadsLevels lps p.levels a.levels ∧
    F.GeneratesArgs D lps p.params a.params ∧ ∃ ds : Fin ι.nnestables → Input,
      p.inputs = List.ofFn (fun i => (ι.arity i, ds i)) ∧
      ∀ i, (ds i).type.Denotes F D lps (a.inputs i)

def check (F : FEnv) (lps : List Lean.Name) (G : FCtx) (S : Declaration m) (p : Parameters) :
    CheckM Unit := do
  guard (p.inputs.map Prod.fst == List.ofFn S.sig.arity)
  let ls ← readLevels lps S.sig.nlevels p.levels
  let ys ← Template.arguments F lps G p.params (paramType F S ls)
  let inputs := p.inputs.toArray
  checkAll fun i => do
    let (_, d) ← inputs[i.val]?
    checkNestedInput F lps.length S G ys ls i (d.type.check F lps)

theorem check_spec (hv : F.Valid D E) (hr : F.Registrations D E)
    (hb : F.DeclaresBlock D E start S η) (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64) (p : Parameters)
    (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena → p.Valid F D E lps Γ η → post () t' ⦄
    p.check F lps G S
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hg, hp⟩
  rw [check, MonadicWP.wp_bind_eq]
  apply (guard_spec _ _).le_wp t
  intro hds
  have ⟨ds, hds⟩ := inputs_eq (eq_of_beq hds)
  simp only [MonadicWP.wp_bind_eq]
  refine nestedArgs_spec h hv.wf.env hΓ hb.templates.toGeneratesHeader ρ G used p.levels p.params
    (fun i => (ds i).type.check F lps)
    (fun i Δ v => ∃ e, (ds i).type.Denotes F D lps e ∧ E[Δ] ⊢ e : .sort v)
    (fun i _ hΔ => Domain.check_spec hv hr h hΔ (ds i).type) _ ?_ (fun _ _ => post) t ht hg ?_
  · intro ls ys i
    rw [show p.inputs.toArray[i.val]? = some (S.sig.arity i, ds i) by simp [hds]]
    rfl
  intro _ _ t' ht' he u qs _ _ hlen hls hq hw hargs
  choose as hd ha using hargs
  exact hp t' ht' he ⟨⟨η, fun j => ⟦u j⟧, qs, as⟩, rfl, ⟨rfl, rfl, hw, ha⟩,
    ⟨hlen, hls⟩, hq, ds, hds, hd⟩

end Parameters

end

section

variable {ζ : Sigs} {α : Type} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {n m k : Nat} {ι : IndSig}

def agreeList (f : α → α → CheckM Unit) : List α → List α → CheckM Unit
  | [], [] => pure ()
  | x :: xs, y :: ys => do f x y; agreeList f xs ys
  | _, _ => failure

def agreeExpr (F : FEnv) (lps : List Lean.Name) (x y : EExpr) : CheckM Unit := do
  guard ((← translateGenerated F lps x) == (← translateGenerated F lps y))

def agreeLevel (lps : List Lean.Name) (x y : ELevel) : CheckM Unit := do
  guard ((← translateLevel lps #[] x) == (← translateLevel lps #[] y))

mutual

def Domain.agree (F : FEnv) (lps : List Lean.Name) : Domain → Domain → CheckM Unit
  | .raw x, .raw y => agreeExpr F lps x y
  | .pi x b₁, .pi y b₂ => do
    agreeExpr F lps x y
    b₁.agree F lps b₂
  | .ind p₁ s₁ ls₁ ps₁ ds₁ is₁, .ind p₂ s₂ ls₂ ps₂ ds₂ is₂ => do
    guard (p₁ == p₂ && s₁ == s₂)
    agreeList (agreeLevel lps) ls₁ ls₂
    agreeList (agreeExpr F lps) ps₁ ps₂
    ds₁.agree F lps ds₂
    agreeList (agreeExpr F lps) is₁ is₂
  | _, _ => failure

def Domains.agree (F : FEnv) (lps : List Lean.Name) : Domains → Domains → CheckM Unit
  | .nil, .nil => pure ()
  | .cons k₁ d₁ ds₁, .cons k₂ d₂ ds₂ => do
    guard (k₁ == k₂)
    d₁.agree F lps d₂
    ds₁.agree F lps ds₂
  | _, _ => failure

end

def Domain.Agrees (x : Domain) (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (y : Domain) : Prop :=
  ∀ {n} {t : Expr ζ lps.length n}, x.Denotes F D lps t → y.Denotes F D lps t

def Input.agreeWith (F : FEnv) (lps : List Lean.Name) : Input → Input → CheckM Unit
  | .skip x, .skip y => x.agree F lps y
  | .pi x b₁, .pi y b₂ => do
    agreeExpr F lps x y
    b₁.agreeWith F lps b₂
  | .call i₁ s₁ is₁ d₁, .call i₂ s₂ is₂ d₂ => do
    guard (i₁ == i₂ && s₁ == s₂)
    agreeList (agreeExpr F lps) is₁ is₂
    d₁.agree F lps d₂
  | _, _ => failure

def agreeInput (F : FEnv) (lps : List Lean.Name) : Nat × Input → Nat × Input → CheckM Unit
  | (k₁, d₁), (k₂, d₂) => do
    guard (k₁ == k₂)
    d₁.agreeWith F lps d₂

def Parameters.agreeWith (F : FEnv) (lps : List Lean.Name) (x y : Parameters) : CheckM Unit := do
  guard (x.pos == y.pos)
  agreeList (agreeLevel lps) x.levels y.levels
  agreeList (agreeExpr F lps) x.params y.params
  agreeList (agreeInput F lps) x.inputs y.inputs

def Parameters.Agrees (x : Parameters) (F : FEnv) (D : Interpretation ζ)
    (lps : List Lean.Name) (y : Parameters) : Prop :=
  ∀ {n m ι} {r : Assignment ζ lps.length n} {σ : Metalean.Subst ζ lps.length n m}
    {R : Eliminator ζ lps.length m ι}, x.Denotes F D lps r σ R → y.Denotes F D lps r σ R

private def SameGenerated (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (x y : EExpr) : Prop :=
  ∀ {n} {t : Expr ζ lps.length n}, F.Generates D lps x t → F.Generates D lps y t

private def SameLevel (lps : List Lean.Name) (x y : ELevel) : Prop :=
  ∀ {u}, ReadsLevel lps x u → ReadsLevel lps y u

def Validates (x : CheckM Unit) (P : Prop) : Prop :=
  ∀ post, ⦃ fun s => ∀ t, Caches.Extends t s → P → post () t ⦄
    x
    ⦃ post; fun _ _ => True ⦄

namespace Validates

variable {x y : CheckM Unit} {P Q : Prop}

private theorem pure (hp : P) : Validates (Pure.pure ()) P := by
  intro post
  vcgen
  next h => exact h _ (.refl _) hp

private theorem failure : Validates Alternative.failure P :=
  fun _ => CheckM.spec_iff.mpr fun _ _ _ _ h => nomatch h

private theorem guard [Decidable P] : Validates (guard P) P := by
  intro post
  vcgen
  next h hp => exact h _ (.refl _) hp

theorem map (hx : Validates x P) (h : P → Q) : Validates x Q :=
  fun post => ⟨fun s hp => (hx post).le_wp s fun t he p => hp t he (h p)⟩

private theorem bind (hx : Validates x P) (hy : P → Validates y Q) :
    Validates (do x; y) Q := by
  intro post
  constructor
  intro s hp
  rw [MonadicWP.wp_bind_eq]
  exact (hx _).le_wp s fun t _ h =>
    (hy h post).le_wp t fun u _ => hp u (by arena_mono)

theorem ofOption {x : Option α} {f : α → CheckM Unit}
    (h : ∀ a, x = some a → Validates (f a) P) :
    Validates (do let a ← x; f a) P := by
  intro post
  constructor
  intro s hp
  rw [MonadicWP.wp_bind_eq]
  exact (liftOption_spec _ _).le_wp s fun a ha => (h a ha post).le_wp s hp

theorem forIn {f : α → CheckM Unit} {R : α → Prop} (xs : List α)
    (h : ∀ x, Validates (f x) (R x)) :
    Validates (do for x in xs do f x) (∀ x ∈ xs, R x) := by
  intro post
  constructor
  intro s hp
  have step x post := h x post
  vcgen [step] invariants
  | inv1 => fun pref _ _ t => t.Extends s ∧ ∀ x ∈ pref, R x
  case vc1 => exact .refl _
  case vc2 h => cases h
  case vc3 h hh => exact hp _ h hh
  case vc4 => arena_mono
  case vc5 hh _ _ hv x hx =>
    exact List.forall_mem_append.mpr ⟨hh, by simpa using hv⟩ x hx

end Validates

private theorem agreeExpr_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (x y : EExpr) :
    Validates (agreeExpr F lps x y) (SameGenerated F D lps x y) := by
  intro post
  vcgen [agreeExpr, translateGenerated.valid D]
  rename_i hp _ _ _ _ hx _ s₂ he₂ hv hy hij
  cases eq_of_beq hij
  apply hp s₂ (by arena_mono)
  intro n t ht
  have hd := (hx ht).mono he₂.arena
  have ⟨_, h⟩ := (hv.generates (.refl _) s₂.arenaWF hd.linked (hd.scoped s₂.arenaWF)).1
  exact (hd.unique (hy h)).symm ▸ h

private theorem agreeLevel_spec (lps : List Lean.Name) (x y : ELevel) :
    Validates (agreeLevel lps x y) (SameLevel lps x y) := by
  intro post
  vcgen [agreeLevel]
  rename_i hp _ _ _ hx _ s₂ he₂ hy hij
  cases eq_of_beq hij
  apply hp s₂ (by arena_mono)
  rintro u ⟨l, hl, rfl⟩
  have ⟨_, hu, h₁⟩ := hx he₂.arena (fun _ => ⟨rfl, rfl⟩)
  cases hu.symm.trans hl
  have ⟨v, hv, h₂⟩ := hy (.refl _) (fun _ => ⟨rfl, rfl⟩)
  have he : l = v := by simpa using (h₁ _ .nil).unique (h₂ _ .nil)
  exact ⟨v, hv, by rw [he]⟩

private theorem agreeList_spec {R : α → α → Prop} {f : α → α → CheckM Unit}
    (hf : ∀ x y, Validates (f x y) (R x y)) (xs ys : List α) :
    Validates (agreeList f xs ys) (List.Forall₂ R xs ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .pure .nil
    | cons => exact .failure
  | cons x xs ih =>
    cases ys with
    | nil => exact .failure
    | cons y ys => exact (hf x y).bind fun h => (ih ys).map (.cons h)

private theorem transfer {β : Type} {R : α → α → Prop} {P : α → β → Prop}
    {xs ys : List α} {ts : Fin k → β} (h : List.Forall₂ R xs ys)
    (hp : ∀ {x y t}, R x y → P x t → P y t)
    (hx : xs.length = k ∧ ∀ i, ∃ x, xs[i.val]? = some x ∧ P x (ts i)) :
    ys.length = k ∧ ∀ i, ∃ y, ys[i.val]? = some y ∧ P y (ts i) := by
  have he := h.length_eq.symm.trans hx.1
  refine ⟨he, fun i => ?_⟩
  have ⟨x, hx, ht⟩ := hx.2 i
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hj : i.val < ys.length := he.symm ▸ i.isLt
  exact ⟨_, List.getElem?_eq_getElem hj, hp (h.get hi hj) ht⟩

private theorem transferArgs {xs ys : List EExpr} {ts : Fin k → Expr ζ lps.length n}
    (h : List.Forall₂ (SameGenerated F D lps) xs ys) (hx : F.GeneratesArgs D lps xs ts) :
    F.GeneratesArgs D lps ys ts :=
  transfer (ts := ts) (P := F.Generates D lps) h (fun he => he) hx

private theorem transferLevels {xs ys : List ELevel} {ts : Fin k → Level lps.length}
    (h : List.Forall₂ (SameLevel lps) xs ys) (hx : ReadsLevels lps xs ts) :
    ReadsLevels lps ys ts :=
  transfer (ts := ts) (P := ReadsLevel lps) h (fun he => he) hx

private def SameArity (R : α → α → Prop) (x y : Nat × α) : Prop :=
  x.1 = y.1 ∧ R x.2 y.2

private theorem transferDomains {R : α → α → Prop} {xs : Fin k → α} {ks : Fin k → Nat}
    {ys : List (Nat × α)}
    (h : List.Forall₂ (SameArity R) (List.ofFn fun i => (ks i, xs i)) ys) :
    ∃ zs : Fin k → α, ys = List.ofFn (fun i => (ks i, zs i)) ∧ ∀ i, R (xs i) (zs i) := by
  obtain ⟨zs, rfl⟩ := List.exists_ofFn (show ys.length = k by simpa using h.length_eq.symm)
  have hi (i : Fin k) : ks i = (zs i).1 ∧ R (xs i) (zs i).2 := by
    simpa [SameArity] using h.get (i := i.val) (by simp) (by simp)
  refine ⟨Prod.snd ∘ zs, List.ofFn_inj.mpr ?_, fun i => (hi i).2⟩
  exact funext fun i => Prod.ext (hi i).1.symm rfl

theorem Domain.agree_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (x y : Domain) :
    Validates (x.agree F lps y) (x.Agrees F D lps y) := by
  have hl := agreeList_spec (agreeLevel_spec lps)
  have he := agreeList_spec (agreeExpr_spec D F lps)
  induction x using Domain.rec (motive_2 := fun xs => ∀ ys,
      Validates (xs.agree F lps ys)
        (List.Forall₂ (SameArity fun x y => x.Agrees F D lps y) xs.toList ys.toList))
      generalizing y with
  | raw x =>
    cases y with
    | raw y =>
      refine (agreeExpr_spec D F lps x y).map ?_
      intro h n t ht
      cases ht with
      | raw ht => exact .raw (h ht)
    | _ => exact .failure
  | pi x b ih =>
    cases y with
    | pi y c =>
      refine (agreeExpr_spec D F lps x y).bind fun ht => (ih c).map ?_
      intro hb n t h
      cases h with
      | pi h h' => exact .pi (ht h) (hb h')
    | _ => exact .failure
  | ind p s ls ps ds is ih =>
    cases y with
    | ind q t us qs es js =>
      rw [Domain.agree]
      refine Validates.guard.bind ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl, rfl⟩
      refine (hl ls us).bind fun hls => (he ps qs).bind fun hps => ?_
      refine (ih es).bind fun hd => (he is js).map ?_
      intro hi n t ht
      cases ht with
      | ind hr hs hu hq he ha hj =>
        rw [he] at hd
        have ⟨_, hv, hh⟩ := transferDomains hd
        exact .ind hr hs (transferLevels hls hu) (transferArgs hps hq) hv
          (fun i => hh i (ha i)) (transferArgs hi hj)
    | _ => exact .failure
  | nil ys =>
    cases ys with
    | nil => exact .pure .nil
    | cons => exact .failure
  | cons k d ds iht ih ys =>
    cases ys with
    | nil => exact .failure
    | cons j e es =>
      rw [Domains.agree]
      exact Validates.guard.bind fun hk =>
        (iht e).bind fun ht => (ih es).map (.cons ⟨eq_of_beq hk, ht⟩)

private def Input.Agrees (x : Input) (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (y : Input) : Prop :=
  ∀ {n m} {r : Assignment ζ lps.length n} {σ : Metalean.Subst ζ lps.length n m}
    {L : Lifting ζ lps.length m}, x.Denotes F D lps r σ L → y.Denotes F D lps r σ L

private theorem Input.agreeWith_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (x y : Input) :
    Validates (x.agreeWith F lps y) (x.Agrees F D lps y) := by
  have he := agreeList_spec (agreeExpr_spec D F lps)
  induction x generalizing y with
  | skip x =>
    cases y with
    | skip y =>
      refine Validates.map (Domain.agree_spec D F lps x y) ?_
      intro h n m r σ L ht
      cases ht with
      | skip ht => exact .skip (h ht)
    | _ => exact .failure
  | pi x b ih =>
    cases y with
    | pi y c =>
      refine (agreeExpr_spec D F lps x y).bind fun ht => (ih c).map ?_
      intro hb n m r σ L h
      cases h with
      | @pi _ _ _ _ _ v _ _ h h' => exact .pi (v := v) (ht h) (hb h')
    | _ => exact .failure
  | call i s is d =>
    cases y with
    | call j t js e =>
      rw [agreeWith]
      refine Validates.guard.bind ?_
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl, rfl⟩
      refine (he is js).bind fun hi => Validates.map (Domain.agree_spec D F lps d e) ?_
      intro hd n m r σ L h
      cases h with
      | call hr hs hq ht => exact .call hr hs (transferArgs hi hq) (hd ht)
    | _ => exact .failure

private theorem inputPair_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (x y : Nat × Input) :
    Validates (agreeInput F lps x y) (SameArity (fun a b : Input => a.Agrees F D lps b) x y) := by
  have ⟨k, a⟩ := x
  have ⟨j, b⟩ := y
  rw [agreeInput]
  exact Validates.guard.bind fun h =>
    (Input.agreeWith_spec D F lps a b).map fun hab => ⟨eq_of_beq h, hab⟩

theorem Parameters.agreeWith_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (x y : Parameters) :
    Validates (x.agreeWith F lps y) (x.Agrees F D lps y) := by
  have hl := agreeList_spec (agreeLevel_spec lps)
  have he := agreeList_spec (agreeExpr_spec D F lps)
  have hi := agreeList_spec (inputPair_spec D F lps)
  rw [agreeWith]
  refine Validates.guard.bind fun h => (hl x.levels y.levels).bind fun hv => ?_
  refine (he x.params y.params).bind fun hg => (hi x.inputs y.inputs).map ?_
  intro hs n m ι r σ R ht
  refine ⟨eq_of_beq h ▸ ht.head, transferLevels hv ht.levels, transferArgs hg ht.params, ?_⟩
  have ⟨_, he, ha⟩ := ht.inputs
  rw [he] at hs
  have ⟨_, hh, hd⟩ := transferDomains hs
  exact ⟨_, hh, fun i => hd i (ha i)⟩

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {lps : List Lean.Name}
  {ℓ n m k : Nat} {ι : IndSig} {s : Fin ι.nsorts} {d : Input} {p : Parameters}
  {r : Assignment ζ lps.length n} {ps : List (Nat × Parameters)}
  {σ : Metalean.Subst ζ lps.length n m} {xs : Fin n → EExpr}

structure Motivated (E : Env ζ) (Γ : Ctx ζ ℓ 0 m) (R : Eliminator ζ ℓ m ι) : Prop where
  args : E[Γ] ⊢ R.args ≡ R.args args
  motives : ∀ s, E[Γ] ⊢ R.motive s : R.motiveType s E

theorem Motivated.wkN {Γ : Ctx ζ ℓ 0 m} {R : Eliminator ζ ℓ m ι}
    (h : Motivated E Γ R) (Δ : Ctx ζ ℓ m (m + k)) :
    Motivated E (Γ ++ Δ) (R.subst (.wkN k)) :=
  ⟨h.args.wkN Δ, Defeq.motives_wkN (Θ := Δ) (F₁ := R) (F₂ := R) h.motives⟩

theorem Input.Denotes.typed {L : Lifting ζ lps.length m} {Γ : Ctx ζ lps.length 0 m}
    (h : d.Denotes F D lps r σ L) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ L.type typ)
    (hr : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
      Motivated E Γ (R.subst σ)) :
    (E[Γ.snoc L.type] ⊢ L.predicate typ) ∧
      ((∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
        Typed E Γ (R.subst σ)) → E[Γ.snoc L.type] ⊢ L.value : L.predicate) := by
  induction h with
  | @skip _ _ _ t u _ =>
    have ⟨w, ht⟩ := ht
    exact ⟨⟨w, ht.wk t⟩, fun _ => ht.varLast⟩
  | @pi _ _ _ _ t _ L _ _ _ ih =>
    have ⟨_, hf⟩ := ht
    have ⟨⟨v, ht⟩, hb⟩ := Defeq.forallE_inv hf
    have ⟨⟨w, hp⟩, hv⟩ := ih (hΓ.snoc ⟨v, ht⟩) hb fun i _ R h => by
      rw [← Eliminator.subst_subst]
      exact (hr i R h).wkN (Tele.nil.snoc t)
    have ⟨u, hb⟩ := hb
    have he : PredicateEq E (Γ.snoc t) u
        { L with level := w } { L with level := w } := ⟨hb, rfl, hp⟩
    refine ⟨⟨.imax v w, (PredicateEq.pi hΓ ht he).predicate⟩, ?_⟩
    intro hs
    refine (LiftingEq.pi hΓ ht ⟨he, hv ?_⟩).value
    intro i ι R h
    rw [← Eliminator.subst_subst]
    exact (hs i R h).wkN (Tele.nil.snoc t)
  | @call _ σ i _ _ _ _ R s is _ h _ _ _ =>
    have ⟨_, ht⟩ := ht
    have hm := hr i R h
    have ⟨_, _, hi⟩ := Defeq.ind_typed (a := (R.subst σ).args) (s := s) (is := is) hE hΓ ht
    have ⟨hp, hv⟩ := LiftingEq.ofEliminator (R.subst σ) (R.subst σ) rfl hm.args (hm.motives s) hi
    refine ⟨⟨_, hp.predicate⟩, ?_⟩
    intro hs
    have ht := hs i R h
    exact (hv (fun i => ⟨⟨ht.args.inputs i, rfl, ht.predicates i⟩, ht.sections i⟩)
      ht.allowed ht.motives ht.minors ht.choices).value

theorem Input.Denotes.predicate {L : Lifting ζ lps.length m} {Γ : Ctx ζ lps.length 0 m}
    (h : d.Denotes F D lps r σ L) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ L.type typ)
    (hr : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ →
      Motivated E Γ (R.subst σ)) :
    E[Γ.snoc L.type] ⊢ L.predicate typ :=
  (h.typed hE hΓ ht hr).1

def vars (n k : Nat) (i : Fin n) : EExpr :=
  .bvar (k + i.rev.val)

theorem generates_vars (n k : Nat) (i : Fin n) :
    F.Generates D lps (vars n k i)
      ((Metalean.Subst.wkN k : Metalean.Subst ζ lps.length n (n + k)) i) :=
  .bvar (i.castAdd k) (by simp; omega)

def Assigned (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (r : Assignment ζ lps.length n) : Prop :=
  ∀ i p, ps.lookup i = some p →
    ∃ (ι : IndSig) (R : Eliminator ζ lps.length n ι),
      r i = some ⟨ι, R⟩ ∧ p.Denotes F D lps r .id R

def Input.agree (F : FEnv) (lps : List Lean.Name) (ps : List (Nat × Parameters))
    (xs : Fin n → EExpr) : Input → CheckM Unit
  | .skip _ => pure ()
  | .pi _ d => d.agree F lps ps fun i => (xs i).rename (· + 1)
  | .call i s is d => do
    let p ← ps.lookup i
    d.agree F lps ((p.subst xs).ind s is)

def Parameters.agree (F : FEnv) (lps : List Lean.Name) (ps : List (Nat × Parameters))
    (n : Nat) (p : Parameters) : CheckM Unit := do
  for (k, d) in p.inputs do
    d.agree F lps ps (vars n k)

def Input.Compatible (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (xs : Fin n → EExpr) (d : Input) : Prop :=
  ∀ {r : Assignment ζ lps.length n} {m : Nat} {σ : Metalean.Subst ζ lps.length n m}
    {t : Expr ζ lps.length m}, Assigned F D lps ps r →
    (∀ i, F.Generates D lps (xs i) (σ i)) → d.type.Denotes F D lps t →
    ∃ L, d.Denotes F D lps r σ L ∧ L.type = t

def Parameters.Compatible (F : FEnv) (D : Interpretation ζ) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (n : Nat) (p : Parameters) : Prop :=
  ∀ kd ∈ p.inputs, kd.2.Compatible F D lps ps (vars n kd.1)

theorem Input.agree_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (xs : Fin n → EExpr) (d : Input) :
    Validates (d.agree F lps ps xs) (d.Compatible F D lps ps xs) := by
  induction d generalizing xs with
  | skip d => exact .pure fun _ _ ht => ⟨_, .skip (u := .zero) ht, rfl⟩
  | pi x b ih =>
    refine (ih fun i => (xs i).rename (· + 1)).map ?_
    intro hy r m σ t hr hx ht
    rw [type] at ht
    cases ht with
    | pi he ht =>
      have ⟨L, hL, heq⟩ := hy (σ := σ.comp .wk) hr (fun i => Template.generates_wkN (hx i) 1) ht
      exact ⟨_, .pi (v := .zero) (u := .zero) he hL, by simp [Lifting.pi, heq]⟩
  | call i s is d =>
    rw [agree]
    refine Validates.ofOption fun p he => Validates.map (Domain.agree_spec D F lps _ _) ?_
    intro hv r m σ t hr hx ht
    have ⟨ι, R, hR, hp⟩ := hr i p he
    have hq := hp.subst hx
    rw [Metalean.Subst.id_comp] at hq
    cases hv ht with
    | @ind _ _ _ κ _ j _ _ _ _ _ _ _ _ _ hr hs hl hps hd ha hi =>
      have ⟨hκ, _⟩ := hq.head.unique hr
      subst κ
      have ht' := Domain.Denotes.ind hr hs hl hps hd ha hi
      have hw := hq.ind hi
      rw [hs] at ht' ⊢
      have heq := hw.unique ht'
      exact ⟨_, .call (u := .zero) hR rfl hi (by rwa [heq]), heq⟩

theorem Parameters.agree_spec (D : Interpretation ζ) (F : FEnv) (lps : List Lean.Name)
    (ps : List (Nat × Parameters)) (n : Nat) (p : Parameters) :
    Validates (p.agree F lps ps n) (p.Compatible F D lps ps n) :=
  Validates.forIn p.inputs (f := fun (k, d) => d.agree F lps ps (vars n k))
    (R := fun kd => kd.2.Compatible F D lps ps (vars n kd.1))
    (fun (k, d) => Input.agree_spec D F lps ps (vars n k) d)

theorem Parameters.Valid.form {Γ : Ctx ζ lps.length 0 n} {η : Head ζ (.inductive ι)}
    (h : p.Valid F D E lps Γ η)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hη : F.Resolves D p.pos η)
    (hp : Assigned F D lps ps r) (ha : p.Compatible F D lps ps n)
    (hr : ∀ i {ι} (R : Eliminator ζ lps.length n ι), r i = some ⟨ι, R⟩ → Motivated E Γ R)
    (b : BlockElim ζ lps.length n ι) :
    ∃ R : Eliminator ζ lps.length n ι,
      R.args.head = η ∧ R.blockElim = b ∧ p.Denotes F D lps r .id R ∧
      E[Γ] ⊢ R.args ≡ R.args args ∧ PredicatesWF E Γ R := by
  obtain ⟨⟨η, ls, qs, inputs⟩, rfl, hargs, hl, hps, ds, he, hd⟩ := h
  have hm (i : Fin ι.nnestables) :
      ∃ L, (ds i).Denotes F D lps r (.wkN (ι.arity i)) L ∧ L.type = inputs i :=
    ha (ι.arity i, ds i) (by
      rw [he]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩) hp (generates_vars _ _) (hd i)
  choose as hs ht using hm
  cases show inputs = fun i => (as i).type from (funext ht).symm
  have ht' (i : Fin ι.nnestables) :=
    (hs i).predicate hE (((hE.entryWF η).block.inputTele i hargs.params).appendCtxWF hΓ)
      ⟨_, hargs.inputs i⟩ fun j _ R h => (hr j R h).wkN _
  choose us hu using ht'
  refine ⟨Eliminator.ofLiftings η ls qs (fun i => { as i with level := us i }) b, ?_⟩
  cases b
  refine ⟨rfl, rfl, ⟨hη, hl, hps, ds, he, ?_⟩, hargs,
    ⟨hargs.params, fun i => ⟨hargs.inputs i, rfl, hu i⟩⟩⟩
  intro i
  rw [Metalean.Subst.id_comp]
  exact (hs i).level (us i)

theorem Parameters.Denotes.sections {Γ : Ctx ζ lps.length 0 n}
    {R : Eliminator ζ lps.length n ι}
    (h : p.Denotes F D lps r .id R) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hargs : E[Γ] ⊢ R.args ≡ R.args args)
    (hr : ∀ i {ι} (Q : Eliminator ζ lps.length n ι), r i = some ⟨ι, Q⟩ → Typed E Γ Q) :
    ∀ i, E[(Γ ++ (E.get R.args.head).block.inputTele R.args.levels
      R.args.params i).snoc (R.args.inputs i)] ⊢ R.sections i : R.predicates i := by
  intro i
  have ⟨_, _, hs⟩ := h.inputs
  have hΔ := (hE.entryWF R.args.head).block.inputTele i hargs.params
  have he := hs i
  rw [Metalean.Subst.id_comp] at he
  have hs j {κ} (Q : Eliminator ζ lps.length n κ) (hj : r j = some ⟨κ, Q⟩) :=
    (hr j Q hj).wkN ((E.get R.args.head).block.inputTele R.args.levels R.args.params i)
  exact (he.typed hE (hΔ.appendCtxWF hΓ) ⟨_, hargs.inputs i⟩
    (fun j _ Q hj => ⟨(hs j Q hj).args, (hs j Q hj).motives⟩)).2 hs

end

section

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {P : Caches → Prop}
  {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
  {blocks : Array Frontend.Specialization} {elim : Frontend.Elimination} {u : ELevel}

def adapter (elim : Frontend.Elimination) (i : Fin elim.minors.size) : EExpr :=
  elim.minors[i].adapter.rename (· + (elim.minors.size - 1 - i.val))

def raw (elim : Frontend.Elimination) (i : Fin elim.minors.size) : EExpr :=
  Frontend.applyArgs (elim.common.foldr .lam (adapter elim i))
    (List.ofFn fun i : Fin elim.common.toArray.size => .bvar i.rev.val)

structure Context (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (blocks : Array Frontend.Specialization) (elim : Frontend.Elimination) (u : ELevel)
    (Γ : Ctx ζ lps.length 0 elim.common.toArray.size)
    (r : Elimination ζ lps.length elim.common.toArray.size) : Prop where
  ctx : E[Γ] ⊢ ok
  common : ∀ i : Fin elim.common.toArray.size,
    F.Generates D lps elim.common.toArray[i] (Γ.entry (Nat.zero_le i.val) i.isLt)
  tele : F.GeneratesTele D E lps elim.common Γ
  blocks : r.blocks = blocks
  level : ReadsLevel lps u r.level
  adapters : ∀ i : Fin elim.minors.size, ∃ e,
    F.Generates D lps (adapter elim i) e ∧ r.minor i.val = some (minor Γ e) ∧
    F.GeneratesUniform D E lps (raw elim i) (minor Γ e)
  elim : r.elim = elim

theorem Context.minor {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
    {r : Elimination ζ lps.length elim.common.toArray.size}
    (h : Context F D E lps blocks elim u Γ r) :
    ∀ i < r.elim.minors.size, (r.minor i).isSome := by
  rw [h.elim]
  intro i hi
  have ⟨_, _, he, _⟩ := h.adapters ⟨i, hi⟩
  simp [he]

def checkAdapter (F : FEnv) (lps : List Lean.Name) (G : FCtx) : EExpr → CheckM Unit
  | .bvar i => guard (i < G.size)
  | .app f a => do
    checkAdapter F lps G f
    checkAdapter F lps G a
  | .lam t b => do
    let (i, _) ← Template.sorted F lps G t
    checkAdapter F lps (G.push (← fresh i)) b
  | _ => failure

theorem checkAdapter_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (x : EExpr)
    (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        (∃ e : Expr ζ lps.length n, F.Generates D lps x e) → post () s' ⦄
    checkAdapter F lps G x
    ⦃ post; fun _ _ => True ⦄ := by
  induction x generalizing n ρ G used post with
  | bvar i =>
    vcgen [checkAdapter]
    next hs hg hp hi =>
      have he := hi.trans_eq hg.denotes.size
      exact hp _ hs (.refl _) ⟨_, .bvar ⟨n - 1 - i, by omega⟩ (by simp; omega)⟩
  | app f a ih₁ ih₂ =>
    vcgen [checkAdapter, ih₁ hΓ ρ G used, ih₂ hΓ ρ G used]
    all_goals try assumption
    case vc4 hg _ _ _ he _ => exact hg.mono he
    case vc5 hp _ _ _ hf _ hs _ ha =>
      have ⟨_, hf⟩ := hf
      have ⟨_, ha⟩ := ha
      exact hp _ hs (by arena_mono) ⟨_, .app hf ha⟩
  | lam t b _ ih =>
    constructor
    intro s ⟨hs, hg, hp⟩
    vcgen [checkAdapter, Template.sorted_spec h]
    · exact hs
    · refine ⟨_, Γ, ρ, used, hΓ, hg, ?_⟩
      intro i v s' hs' he t ht hd hv
      simp only [binderNameHint, MonadicWP.wp_bind_eq]
      refine (fresh_spec i _).le_wp s' ?_
      intro x s'' he' hx hf
      have ⟨used', hg'⟩ := (hg.mono he).fresh he'.arena s''.arenaWF hd hx hf
      refine (ih (hΓ.snoc ⟨_, hv⟩) _ _ used' post).le_wp s''
        ⟨h.mono hs' he', hg', ?_⟩
      intro s₃ hs₃ _ ⟨_, hb⟩
      exact hp _ hs₃ (by arena_mono) ⟨_, .lam ht hb⟩
  | _ =>
    rw [checkAdapter]
    · vcgen
    all_goals simp

private theorem rename_id (e : EExpr) (ρ : Nat → Nat) (h : ∀ i, ρ i = i) :
    e.rename ρ = e := by
  induction e generalizing ρ <;>
    simp (disch := intro i; cases i <;> simp [h]) [EExpr.rename, *]

private theorem raw_spec {i : Fin elim.minors.size}
    {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
    {e : Expr ζ lps.length elim.common.toArray.size}
    (hg : F.GeneratesTele D E lps elim.common Γ)
    (he : F.Generates D lps (adapter elim i) e) :
    F.GeneratesUniform D E lps (raw elim i) (minor Γ e) := by
  have hl := hg.lam (.refl he)
  have hw := hl.rename (ρ := id)
    (σ := (Fin.elim0 : Metalean.Subst ζ lps.length 0 elim.common.toArray.size))
    fun i => Fin.elim0 i
  rw [rename_id _ id (fun _ => rfl), Expr.subst_closed] at hw
  exact hw.apps fun i => .bvar i (by rw [Fin.val_rev]; omega)

def context (F : FEnv) (lps : List Lean.Name)
    (elim : Frontend.Elimination) (u : ELevel) : CheckM FCtx := do
  let _ ← readLevelExpr lps u
  let xs := elim.common.toArray
  let G ← Template.context F lps fun i : Fin xs.size => some xs[i]
  Template.checkAll fun i => checkAdapter F lps G (adapter elim i)
  return G

theorem context_spec (h : Inference F D E P) (lps : List Lean.Name)
    (blocks : Array Frontend.Specialization) (elim : Frontend.Elimination) (u : ELevel)
    (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ ∀ G s', P s' → s'.arena.Extends s.arena →
      ∀ Γ r, Context F D E lps blocks elim u Γ r →
        ∀ ρ used, FCtx.Binders s'.arena D Γ ρ G used → post G s' ⦄
    context F lps elim u
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hp⟩
  vcgen [context, Template.context_spec h] until Template.checkAll _
  · exact hs
  next v hu s₁ h₁ _ Γ hΓ hh ρ used hg =>
    refine (Template.checkBinders_spec (lps := lps) Γ ρ G used _ P _
      (fun i => checkAdapter_spec h hΓ ρ G used (adapter elim i)) _).le_wp s₁ ⟨h₁, hg, ?_⟩
    intro s₂ h₂ he' ha
    simp only [binderNameHint, MonadicWP.wp_pure_eq]
    let xs := elim.common.toArray
    have hc (i : Fin xs.size) :
        F.Generates D lps xs[i] (Ctx.entry Γ (Nat.zero_le i.val) i.isLt) := by
      simpa [xs] using hh i
    have ht : F.GeneratesTele D E lps elim.common Γ := by
      simpa [xs] using FEnv.GeneratesTele.ofArray (E := E) (Γ := Γ) xs hc
    choose es hes using ha
    let r : Elimination ζ lps.length xs.size := ⟨blocks, elim, ⟦v⟧, fun i =>
      if hi : i < elim.minors.size then some (minor Γ (es ⟨i, hi⟩)) else none⟩
    refine hp _ _ h₂ (by arena_mono) Γ r ⟨hΓ, hc, ht, rfl, ⟨_, hu, rfl⟩, ?_, rfl⟩ ρ used
      (hg.mono he')
    intro i
    exact ⟨_, hes i, by simp [r], raw_spec ht (hes i)⟩

end

open Frontend (Declaration Specialization)

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {P : Caches → Prop} {n m start : Nat} {ι : IndSig} {S : Declaration m} {a : Arguments S}
  {p : Parameters} {blocks : Array Specialization} {elim : Frontend.Elimination} {u : ELevel}
  {ps : List (Nat × Parameters)} {i : Nat} {B : Specialization}

structure Header (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (Γ : Ctx ζ lps.length 0 n) (b : Elimination ζ lps.length n) (r : Assignment ζ lps.length n)
    (i : Nat) (p : Parameters) (R : Eliminator ζ lps.length n ι) : Prop where
  denotes : p.Denotes F D lps r .id R
  block : b.Block .id i R.blockElim
  predicates : PredicatesWF E Γ R
  motivated : Motivated E Γ R
  allowed : (E.get R.args.head).block.RecAllowed E R.level
  size : ∀ S, b.blocks[i]? = some S → ι.nsorts = S.block.sig.nsorts

def Parameters.render (F : FEnv) (S : Declaration m) (p : Parameters) : Option (Arguments S) := do
  let params := p.params.toArray
  if h : params.size = S.sig.nparams then
    let inputs := p.inputs.toArray
    let xs ← Fin.mapM fun i : Fin S.sig.nnestables => do
      let (_, d) ← inputs[i.val]?
      d.type.render F
    return ⟨p.levels, fun i => params[i.val]'(h.symm ▸ i.isLt), xs⟩
  else none

theorem Parameters.render_spec {r : Assignment ζ lps.length n}
    {R : Eliminator ζ lps.length n S.sig}
    (hv : F.Valid D E) (hr : F.Registrations D E) (h : p.Denotes F D lps r .id R) :
    ∃ a, p.render F S = some a ∧ a.Generates F D E lps R.args := by
  have ⟨ps, hp, hps⟩ := h.params.repr
  have ⟨ds, he, hd⟩ := h.inputs
  have hi (i : Fin S.sig.nnestables) := (hd i).type.render hv hr hv.wf.env
  choose xs hx hg using hi
  let f := fun i : Fin S.sig.nnestables => (do
    let (_, d) ← p.inputs.toArray[i.val]?
    d.type.render F : Option EExpr)
  have hf : Fin.mapM f = some xs := Fin.mapM_eq_pure fun i => by simp [f, he, hx]
  refine ⟨⟨p.levels, ps, xs⟩, ?_, h.levels, hps, hg⟩
  unfold render
  simp only [hp, List.size_toArray, List.length_ofFn, dite_true, List.getElem_toArray,
    List.getElem_ofFn]
  exact congrArg (fun z => z.bind fun ys => some (Arguments.mk p.levels ps ys)) hf

def motiveVar (elim : Frontend.Elimination) (B : Specialization) (s : Nat) : EExpr :=
  .bvar (elim.common.toArray.size - 1 - (elim.params.length + B.motiveStart + s))

variable {Γ : Ctx ζ lps.length 0 elim.common.toArray.size}
  {b : Elimination ζ lps.length elim.common.toArray.size}
  {r : Assignment ζ lps.length elim.common.toArray.size}

theorem motiveVar_spec {R : Eliminator ζ lps.length elim.common.toArray.size ι}
    (hctx : Context F D E lps blocks elim u Γ b)
    (hblock : b.Block .id i R.blockElim) (hB : blocks[i]? = some B) (s : Fin ι.nsorts) :
    F.GeneratesUniform D E lps (motiveVar elim B s.val) (R.motive s) := by
  have ⟨h, he⟩ := hblock.motive (S := B) (by rw [hctx.blocks]; exact hB) s
  change R.motive s = _ at he
  rw [he]
  apply FEnv.GeneratesUniform.bvar
  simp only [Elimination.motivePos, hctx.elim] at h ⊢
  omega

def checkMotive (F : FEnv) (lps : List Lean.Name) (G : FCtx) (elim : Frontend.Elimination)
    (u : ELevel) (B : Specialization) (S : Declaration m) (a : Arguments S)
    (s : Fin S.sig.nsorts) : CheckM Unit := do
  checkTerm F lps G (motiveVar elim B s.val) (← motiveType S a s u)

theorem checkMotive_spec {R : Eliminator ζ lps.length elim.common.toArray.size S.sig}
    (h : Inference F D E P) (hE : E ⊢ ok) (hctx : Context F D E lps blocks elim u Γ b)
    (hb : F.DeclaresBlock D E start S R.args.head)
    (hblock : b.Block .id i R.blockElim) (hB : blocks[i]? = some B)
    (ha : a.Generates F D E lps R.args) (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64)
    (s : Fin S.sig.nsorts) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
      E[Γ] ⊢ R.motive s : R.motiveType s E → post () t' ⦄
    checkMotive F lps G elim u B S a s
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨t, ht, hg⟩ := motiveType_spec (R := R) hE hb ha s (hblock.level ▸ hctx.level)
  constructor
  intro t₁ ⟨h₁, hb₁, hp⟩
  rw [checkMotive, ht]
  refine (checkTerm_spec h hctx.ctx ρ G used (motiveVar elim B s.val) hg post).le_wp t₁
    ⟨h₁, hb₁, ?_⟩
  intro t₂ h₂ ha₂ v hv ht
  have hs := (motiveVar_spec hctx hblock hB s).step.of_generates hv
  exact hp _ h₂ ha₂ (hs.eq hctx.ctx ht).right

def header (F : FEnv) (lps : List Lean.Name) (G : FCtx) (blocks : Array Specialization)
    (elim : Frontend.Elimination) (u : ELevel) (ps : List (Nat × Parameters)) (i : Nat)
    (p : Parameters) : CheckM Unit := do
  let I ← F.inductive? p.pos
  let S := I.shape
  let B ← blocks[i]?
  guard (S.sig.nsorts == B.block.sig.nsorts)
  guard (checkAllowed S.sig u &&
    Elimination.checkBlock elim blocks elim.common.toArray.size S.sig i)
  p.agree F lps ps elim.common.toArray.size
  p.check F lps G S
  let a ← p.render F S
  Template.checkAll (checkMotive F lps G elim u B S a)

theorem header_spec (hv : F.Valid D E) (hr : F.Registrations D E) (h : Inference F D E P)
    (hctx : Context F D E lps blocks elim u Γ b) (hx : Assigned F D lps ps r)
    (hms : ∀ i {ι} (R : Eliminator ζ lps.length elim.common.toArray.size ι),
      r i = some ⟨ι, R⟩ → Motivated E Γ R)
    (G : FCtx) (ρ : Nat → Option Nat) (used : UInt64) (i : Nat) (p : Parameters)
    (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena →
      (∃ (ι : IndSig) (R : Eliminator ζ lps.length elim.common.toArray.size ι),
        Header F D E lps Γ b r i p R) → post () t' ⦄
    header F lps G blocks elim u ps i p
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hg, hp⟩
  have agree post := Parameters.agree_spec D F lps ps elim.common.toArray.size p post
  vcgen [header, agree] until Parameters.check _ _ _ _ _
  next hI hB hsize hc t₁ ha₁ hag =>
    have ⟨η, hd, hη⟩ := hr.declaration hv hI
    have ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp hc
    have hb : Elimination.checkBlock b.elim b.blocks elim.common.toArray.size I.shape.sig i := by
      rw [hctx.elim, hctx.blocks]
      exact hb
    have ⟨b', hblock⟩ := Elimination.checkBlock_spec hctx.minor hb
    refine (Parameters.check_spec hv hr hd h hctx.ctx G ρ used p _).le_wp t₁
      ⟨h.mono ht ha₁, hg.mono ha₁.arena, ?_⟩
    intro t₂ h₂ _ hvalid
    obtain ⟨R, he, rfl, hp', hargs, hw⟩ := hvalid.form hv.wf.env hctx.ctx hη hx hag hms b'
    have hd' : F.DeclaresBlock D E I.block I.shape R.args.head := he ▸ hd
    have ⟨a, hr, ha'⟩ := Parameters.render_spec hv hr hp'
    rw [hr]
    arena_mono t₂ at hg
    refine (Template.checkBinders_spec (lps := lps) Γ ρ G used _ P _
      (checkMotive_spec h hv.wf.env hctx hd' hblock hB ha' G ρ used)
      post).le_wp t₂ ⟨h₂, hg, ?_⟩
    intro t₃ h₃ _ hm
    refine hp t₃ h₃ (by arena_mono) ⟨_, R, hp', hblock, hw, ⟨hargs, hm⟩,
      checkAllowed_spec _ hv.wf.env (hblock.level ▸ hctx.level) ha, ?_⟩
    intro S hS
    rw [hctx.blocks] at hS
    cases Option.some.inj (hB.symm.trans hS)
    exact eq_of_beq hsize

end Metalean.Checker.Fast.FRecursor
