/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Registration
public import Metalean.Typing.Inductive.Basic
public import Metalean.Checker.Fast.Declaration.Inductive.Sort

import Metalean.Checker.Fast.Arena.Preservation

@[expose] public section

namespace Metalean.Checker.Fast.Template

open Std.WP
open Frontend (Declaration FieldShape Scope)

set_option experimental.vcgen true

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {a : LocalArena} {lps : List Lean.Name} {ℓ n m k : Nat}
  {G H : FCtx} {ρ : Nat → Option Nat} {used : UInt64} {ls : Array LevelId}

def readLevels (lps : List Lean.Name) (k : Nat) (us : List ELevel) : CheckM (Array LevelId) := do
  guard (us.length == k)
  translateLevels lps #[] #[] us

theorem readLevels_spec (lps : List Lean.Name) (k : Nat) (us : List ELevel)
    (post : Array LevelId → Caches → Prop) :
    ⦃ fun s => us.length = k → ∀ ls s', s'.Extends s →
      ∀ u : Param k → RawLevel lps.length, LevelId.Arguments s'.arena ls u →
        (∀ j, ∃ l, us[j.val]? = some l ∧ ReadsLevel lps l ⟦u j⟧) → post ls s' ⦄
    readLevels lps k us
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [readLevels]
  next hp hlen is t he hs =>
    have hlen := eq_of_beq hlen
    subst k
    have ht (j : Fin us.length) := hs.get j.isLt (hs.length_eq ▸ j.isLt)
      (.refl _) (fun _ => ⟨rfl, rfl⟩)
    choose u hu hd using ht
    refine hp rfl _ t he u (.inst ?_) ?_
    · intro j
      have hj : j.val < is.length := hs.length_eq ▸ j.isLt
      exact ⟨is[j.val], by simp [hj], by simpa using hd j _ .nil⟩
    intro j
    exact ⟨_, List.getElem?_eq_getElem j.isLt, _, hu j, rfl⟩

def instantiateLevel (ℓ : Nat) (lps : List Lean.Name) (ls : Array LevelId) (e : ELevel) :
    CheckM (RawLevel ℓ) := do
  let i ← translateLevel lps ls e
  let s ← get
  return (← checkLevel s.arena s.arenaWF ℓ i).val

theorem instantiateLevel_spec {l : ELevel} {v : Level lps.length}
    (u : Param lps.length → RawLevel ℓ) (hl : ReadsLevel lps l v)
    (ls : Array LevelId) (post : RawLevel ℓ → Caches → Prop) :
    ⦃ fun s => LevelId.Arguments s.arena ls u ∧
      ∀ w s', s'.Extends s → (⟦w⟧ : Level ℓ) = v{fun p => (⟦u p⟧ : Level ℓ)} → post w s' ⦄
    instantiateLevel ℓ lps ls l
    ⦃ post; fun _ _ => True ⦄ := by
  vcgen [instantiateLevel]
  next hs hp he ht w _ =>
    have ⟨v, hv, hv'⟩ := hl
    have ⟨v', hv'', hd⟩ := ht (.refl _) (fun _ => ⟨rfl, rfl⟩)
    cases hv.symm.trans hv''
    have heq := (hd u (hs.mono he.arena)).unique w.property
    exact hp _ s he (by rw [← heq, ← hv', Level.mk_inst])

def localArgs (F : FEnv) (lps : List Lean.Name) (G : FCtx) (np : Nat) (xs : List EExpr)
    (raw : Fin k → EExpr) : CheckM FCtx :=
  arguments F lps G xs (fun i ys => instantiate F lps (G.extract 0 np ++ ys) #[] (raw i))

theorem localArgs_spec {Γ : Ctx ζ lps.length 0 n}
    (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok) {ps : Metalean.Subst ζ lps.length m n}
    (hps : Params ps) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (xs : List EExpr)
    (raw : Fin k → EExpr)
    (ht : ∀ i, ∃ t : Expr ζ lps.length (m + i.val), F.Generates D lps (raw i) t)
    (post : FCtx → Caches → Prop) :
    ⦃ fun s => P s ∧ G.Binders s.arena D Γ ρ used ∧
      ∀ ys s', P s' → s'.arena.Extends s.arena →
        ∀ es : Metalean.Subst ζ lps.length k n, FCtx.Denotes s'.arena D ρ ys es →
          F.GeneratesArgs D lps xs es →
          (∀ i t, F.Generates D lps (raw i) t →
            E[Γ] ⊢ es i : t.subst (Fin.append ps (fun z => es (z.castLE i.isLt.le)))) →
          post ys s' ⦄
    localArgs F lps G m xs raw
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, hp⟩
  choose ts ht using ht
  have hu := Domains.localTelescope h (hps.denotes hg) ht
  refine (arguments_spec h hΓ hu G used xs post).le_wp s ⟨hs, .refl _, hg, ?_⟩
  intro ys s' hv he es hd hs ht'
  apply hp ys s' hv he es hd hs
  intro i t h
  cases h.unique (ht i)
  exact ht' i

structure Available (F : FEnv) (D : Interpretation ζ) (S : Declaration m) : Prop where
  inputs : ∀ i (j : Fin (S.sig.arity i)),
    ∃ t : Expr ζ S.sig.nlevels (S.sig.nparams + j.val),
      F.Generates D S.levelParams (input S i j) t
  indices : ∀ s (i : Fin (S.sig.nindices s)),
    ∃ t : Expr ζ S.sig.nlevels (S.sig.nparams + i.val),
      F.Generates D S.levelParams (index S s i) t

def Positive (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (S : Declaration m)
    (Γ : Ctx ζ S.sig.nlevels 0 n) (ps : Metalean.Subst ζ S.sig.nlevels S.sig.nparams n)
    (δ : Scope n) (d : FieldShape S.arity) (u : Level S.sig.nlevels) : Prop :=
  ∃ fd, F.Describes D S.levelParams δ d fd ∧
    ∀ I : Inductive ζ S.sig, F.GeneratesHeader D S I →
      E[Γ] ⊢[I; ps] fd pos ∧ fd.level E I Level.param = u

def ChecksLevel (D : Interpretation ζ) (P : Caches → Prop) (Γ : Ctx ζ ℓ 0 n)
    (Q : Level ℓ → Prop) (f : FCtx → CheckM (RawLevel ℓ)) : Prop :=
  ∀ G ρ used post,
    ⦃ fun s => P s ∧ FCtx.Binders s.arena D Γ ρ G used ∧
      ∀ u s', P s' → s'.arena.Extends s.arena → Q ⟦u⟧ → post u s' ⦄
    f G
    ⦃ post; fun _ _ => True ⦄

def Positive.Spec (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (P : Caches → Prop)
    (S : Declaration m) (δ : Scope n) (d : FieldShape S.arity)
    (f : FCtx → CheckM (RawLevel S.levelParams.length)) : Prop :=
  ∀ {Γ : Ctx ζ S.sig.nlevels 0 n} {ps : Metalean.Subst ζ S.sig.nlevels S.sig.nparams n},
    E[Γ] ⊢ ok → Params ps →
    ChecksLevel (ℓ := S.levelParams.length) D P Γ (Positive F D E S Γ ps δ d) f

def checkNestedInput (F : FEnv) (ℓ : Nat) (K : Declaration k) (G ys : FCtx) (ls : Array LevelId)
    (i : Fin K.sig.nnestables) (f : FCtx → CheckM (RawLevel ℓ)) : CheckM Unit := do
  let (xs, _) ← bindTele F K.levelParams G ys ls (input K i)
  let u ← f xs
  let v ← instantiateLevel ℓ K.levelParams ls K.inputs[i].level
  guard (decide ((⟦u⟧ : Level ℓ) = ⟦v⟧))

variable {S : Declaration m} {K : Declaration k} {η : Head ζ (.inductive K.sig)}
  {δ : Scope n}

theorem checkNestedInput_spec {Γ : Ctx ζ lps.length 0 n}
    {qs : Metalean.Subst ζ lps.length K.sig.nparams n}
    {u : Param K.sig.nlevels → RawLevel lps.length}
    (h : Inference F D E P) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hk : F.GeneratesHeader D K (E.get η).block)
    (hqs : ∀ j, E[Γ] ⊢ qs j : (E.get η).block.paramType (fun p => ⟦u p⟧) qs j)
    (i : Fin K.sig.nnestables) {f : FCtx → CheckM (RawLevel lps.length)}
    (R : Ctx ζ lps.length 0 (n + K.sig.arity i) → Level lps.length → Prop)
    (hf : ∀ Γ', E[Γ'] ⊢ ok → ChecksLevel D P Γ' (R Γ') f)
    (ρ : Nat → Option Nat) (used : UInt64) (G ys : FCtx)
    (ls : Array LevelId) (post : Unit → Caches → Prop) :
    ⦃ fun s => P s ∧ FCtx.Binders s.arena D Γ ρ G used ∧ FCtx.Denotes s.arena D ρ ys qs ∧
      LevelId.Arguments s.arena ls u ∧
      ∀ s', P s' → s'.arena.Extends s.arena →
        R (Γ ++ (E.get η).block.inputTele (fun p => ⟦u p⟧) qs i)
          (((E.get η).block.inputLevels i){fun p => (⟦u p⟧ : Level lps.length)}) →
        post () s' ⦄
    checkNestedInput F lps.length K G ys ls i f
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro s ⟨hs, hg, hy, hu, hp⟩
  rw [checkNestedInput, MonadicWP.wp_bind_eq]
  refine (bindTele_spec u h Γ ρ G ys used qs _ _ (hk.inputs i) _).le_wp s
    ⟨hs, hg, hy, hu, ?_⟩
  intro xs ys₁ s₁ hv₁ _ ρ₁ used₁ hx _
  have hΔ := ((hE.entryWF η).block.inputTele i hqs).appendCtxWF hΓ
  have ha := hf _ hΔ xs ρ₁ used₁
  vcgen [ha, instantiateLevel_spec u (hk.inputLevels i) ls]
  all_goals try assumption
  case vc3 => exact hu.mono (by arena_mono)
  case vc4 hv₂ _ hd _ he₃ he hl =>
    exact hp _ (h.mono hv₂ he₃) (by arena_mono) (((of_decide_eq_true hl).trans he) ▸ hd)

theorem nestedArgs_spec {Γ : Ctx ζ lps.length 0 n}
    (h : Inference F D E P) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hk : F.GeneratesHeader D K (E.get η).block)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (us : List ELevel) (params : List EExpr)
    (f : Fin K.sig.nnestables → FCtx → CheckM (RawLevel lps.length))
    (R : ∀ i, Ctx ζ lps.length 0 (n + K.sig.arity i) → Level lps.length → Prop)
    (hf : ∀ i Γ', E[Γ'] ⊢ ok → ChecksLevel D P Γ' (R i Γ') (f i))
    (task : Array LevelId → FCtx → Fin K.sig.nnestables → CheckM Unit)
    (htask : ∀ ls ys i, task ls ys i = checkNestedInput F lps.length K G ys ls i (f i))
    (post : Array LevelId → FCtx → Unit → Caches → Prop)
    (t : Caches) (ht : P t) (hg : G.Binders t.arena D Γ ρ used)
    (hp : ∀ ls ys t', P t' → t'.arena.Extends t.arena →
      ∀ (u : Param K.sig.nlevels → RawLevel lps.length)
        (qs : Metalean.Subst ζ lps.length K.sig.nparams n),
      LevelId.Arguments t'.arena ls u → FCtx.Denotes t'.arena D ρ ys qs →
      us.length = K.sig.nlevels →
      (∀ i : Fin K.sig.nlevels, ∃ l, us[i.val]? = some l ∧ ReadsLevel lps l ⟦u i⟧) →
      F.GeneratesArgs D lps params qs →
      (∀ j, E[Γ] ⊢ qs j : (E.get η).block.paramType (fun p => ⟦u p⟧) qs j) →
      (∀ i, R i (Γ ++ (E.get η).block.inputTele (fun p => ⟦u p⟧) qs i)
        (((E.get η).block.inputLevels i){fun p => (⟦u p⟧ : Level lps.length)})) →
      post ls ys () t') :
    wp (readLevels lps K.sig.nlevels us) (fun ls =>
      wp (arguments F lps G params (paramType F K ls)) (fun ys =>
        wp (checkAll (task ls ys)) (post ls ys) (fun _ _ => True)) (fun _ _ => True))
      (fun _ _ => True) t := by
  apply (readLevels_spec lps K.sig.nlevels us _).le_wp t
  intro hlen ls t₁ hv₁ u hu hls
  have hd := Domains.params (ρ := ρ) (n := n) h hu hk
  refine (arguments_spec h hΓ hd G used _ _).le_wp t₁
    ⟨h.mono ht hv₁, .refl _, hg.mono hv₁.arena, ?_⟩
  intro ys t₂ ht₂ _ qs hys hq hw
  let vs := fun j => (⟦u j⟧ : Level lps.length)
  let Q := fun i => R i (Γ ++ (E.get η).block.inputTele vs qs i)
    (((E.get η).block.inputLevels i){vs})
  refine (checkAll_spec _ (fun x => P x ∧ x.arena.Extends t₂.arena) Q ?_ _).le_wp t₂
    ⟨⟨ht₂, .refl _⟩, ?_⟩
  · intro i post
    rw [htask]
    constructor
    intro x ⟨⟨hx, _⟩, hp'⟩
    arena_mono x at hg hys hu
    refine (checkNestedInput_spec h hE hΓ hk hw i (R i) (hf i) ρ used G ys ls post).le_wp x
      ⟨hx, hg, hys, hu, ?_⟩
    exact fun x' hx' he' hq => hp' _ ⟨hx', by arena_mono⟩ he' hq
  intro t₃ ⟨ht₃, _⟩ _ hargs
  arena_mono t₃ at hu hys
  exact hp ls ys t₃ ht₃ (by arena_mono) u qs hu hys hlen hls hq hw hargs

def nested (F : FEnv) (S : Declaration m) (G : FCtx) (δ : Scope n)
    (K : Declaration k) (s : Fin k) (us : List ELevel) (params : List EExpr)
    (f : Fin K.sig.nnestables → FCtx → CheckM (RawLevel S.levelParams.length))
    (indices : List EExpr) : CheckM (RawLevel S.levelParams.length) := do
  let ls ← readLevels S.levelParams K.sig.nlevels us
  let ys ← arguments F S.levelParams G (params.map (reorder δ)) (paramType F K ls)
  checkAll fun i => checkNestedInput F S.levelParams.length K G ys ls i (f i)
  let _ ← arguments F S.levelParams G (indices.map (reorder δ))
    (fun i zs => instantiate F K.levelParams (ys ++ zs) ls (index K s i))
  instantiateLevel S.levelParams.length K.levelParams ls (K.sorts s).level

theorem nested_spec {p : Nat} (h : Inference F D E P) (hE : E ⊢ ok)
    (hr : F.Resolves D p η) (hk : F.GeneratesHeader D K (E.get η).block)
    (s : Fin k) (us : List ELevel) (params : List EExpr)
    (args : Fin K.sig.nnestables → FieldShape S.arity)
    (f : Fin K.sig.nnestables → FCtx → CheckM (RawLevel S.levelParams.length))
    (indices : List EExpr)
    (hf : ∀ i, Positive.Spec F D E P S (δ.pushN (K.sig.arity i)) (args i) (f i)) :
    Positive.Spec F D E P S δ (.nested p K.sig s us params args indices)
      (fun G => nested F S G δ K s us params f indices) := by
  intro Γ ps hΓ hps G ρ used post
  constructor
  intro t ⟨ht, hg, hp⟩
  simp only [nested, MonadicWP.wp_bind_eq]
  let R := fun i Γ' => Positive F D E S Γ' (ps.comp (Metalean.Subst.wkN (K.sig.arity i)))
    (δ.pushN (K.sig.arity i)) (args i)
  refine nestedArgs_spec (lps := S.levelParams) h hE hΓ hk ρ G used us (params.map (reorder δ))
    f R (fun i _ hΓ' => hf i hΓ' (hps.comp (K.sig.arity i)))
    (fun ls ys i => checkNestedInput F _ K G ys ls i (f i)) (fun _ _ _ => rfl) _ t ht hg ?_
  intro ls ys t₁ ht₁ hv₁ u qs hu hys hlen hls hq hw hargs
  have ha := Domains.telescope h hu hys (hk.indices s)
  refine (arguments_spec h hΓ ha G used _ _).le_wp t₁
    ⟨ht₁, .refl _, hg.mono hv₁, ?_⟩
  intro is t₂ ht₂ hv₂ es _ he hi
  refine (instantiateLevel_spec u (hk.level s) ls post).le_wp t₂ ⟨hu.mono hv₂, ?_⟩
  intro w t₃ hv₃ hw'
  apply hp w t₃ (h.mono ht₂ hv₃) (by arena_mono)
  unfold R Positive at hargs
  choose as hd ht' using hargs
  refine ⟨.nested η (fun j => ⟦u j⟧) qs as es, .nested hr hlen hls hq hd he, ?_⟩
  intro I hI
  exact ⟨.nested hw (fun i => (ht' i I hI).1) (fun i => (ht' i I hI).2) hi, hw'.symm⟩

def checkPositive (F : FEnv) (S : Declaration m) {n : Nat} (G : FCtx) (δ : Scope n) :
    FieldShape S.sig.toIndArity → CheckM (RawLevel S.levelParams.length)
  | .const t => do return (← sorted F S.levelParams G (reorder δ t)).2
  | .pi t b => do
    let (i, u) ← sorted F S.levelParams G (reorder δ t)
    let v ← checkPositive F S (G.push (← fresh i)) δ.push b
    return .imax u v
  | .leaf s xs => do
    let i : Fin m := ⟨s.val, s.isLt⟩
    let _ ← localArgs F S.levelParams G S.sig.nparams (xs.map (reorder δ)) (index S i)
    readLevelExpr S.levelParams (S.sorts i).level
  | .input i xs => do
    let _ ← localArgs F S.levelParams G S.sig.nparams (xs.map (reorder δ)) (input S i)
    readLevelExpr S.levelParams S.inputs[i].level
  | .nested p κ s us params args indices => do
    let I ← F.inductive? p
    if h : κ = I.shape.sig then
      let f := fun i xs => checkPositive F S xs (δ.pushN (κ.arity i)) (args i)
      nested F S G δ I.shape (h ▸ s : Fin I.shape.sig.nsorts) us params (h ▸ f) indices
    else failure

theorem checkPositive_spec (h : Inference F D E P) (hv : F.Valid D E)
    (hr : F.Registrations D E) (ht : Available F D S) (δ : Scope n)
    (d : FieldShape S.sig.toIndArity) :
    Positive.Spec F D E P S δ d (fun G => checkPositive F S G δ d) := by
  induction d generalizing n <;>
    intro Γ ps hΓ hps G ρ used post <;>
    constructor <;> intro x ⟨hs, hg, hp⟩ <;> simp only [checkPositive, MonadicWP.wp_bind_eq]
  case const t =>
    refine (sorted_spec h _ _ _ _).le_wp x ⟨hs, _, Γ, ρ, used, hΓ, hg, ?_⟩
    intro i u s₁ hv₁ he₁ t ht hd hty
    vcgen
    exact hp _ _ hv₁ he₁ ⟨.const t ⟦u⟧, .const ht, fun _ _ => ⟨.const hty, rfl⟩⟩
  case pi t b ih =>
    refine (sorted_spec h _ _ _ _).le_wp x ⟨hs, _, Γ, ρ, used, hΓ, hg, ?_⟩
    intro i u s₁ hv₁ he₁ t ht hd hty
    refine (fresh_spec i _).le_wp s₁ ?_
    intro x s₂ he₂ hx hf
    have ⟨used₁, hx'⟩ := (hg.mono he₁).fresh he₂.arena s₂.arenaWF hd hx hf
    have ha := ih δ.push (hΓ.snoc ⟨_, hty⟩) (hps.comp 1) (G.push x)
      (Function.update ρ x.idx (some n)) used₁
    refine (ha _).le_wp s₂ ⟨h.mono hv₁ he₂, hx', ?_⟩
    intro v s₃ hv₃ _ ⟨fd, hf, hw⟩
    vcgen
    apply hp _ _ hv₃ (by arena_mono)
    refine ⟨.pi t ⟦u⟧ fd, .pi ht hf, ?_⟩
    intro I hI
    have ⟨hpos, hl⟩ := hw I hI
    exact ⟨.pi hty hpos, congrArg (Level.imax ⟦u⟧) hl⟩
  case leaf s xs =>
    refine (localArgs_spec h hΓ hps ρ G used _ _ (ht.indices s) _).le_wp x ⟨hs, hg, ?_⟩
    intro _ _ hv₁ he₁ es _ hx ht
    vcgen
    next u hu =>
      apply hp _ _ hv₁ he₁
      refine ⟨.leaf es, .leaf hx, ?_⟩
      intro I hI
      have ⟨_, hl, he⟩ := hI.level s
      cases hl.symm.trans hu
      refine ⟨.leaf (fun i => ?_), ?_⟩
      · simpa [Inductive.indexType] using! ht i _ (hI.indices s i)
      change I.level{Level.param} = _
      simpa using! he.symm
  case input i xs =>
    refine (localArgs_spec h hΓ hps ρ G used _ _ (ht.inputs i) _).le_wp x ⟨hs, hg, ?_⟩
    intro _ _ hv₁ he₁ es _ hx ht
    vcgen
    next u hu =>
      apply hp _ _ hv₁ he₁
      refine ⟨.input es, .input hx, ?_⟩
      intro I hI
      have ⟨_, hl, he⟩ := hI.inputLevels i
      cases hl.symm.trans hu
      refine ⟨.input (fun j => ?_), ?_⟩
      · simpa [Inductive.inputType] using! ht j _ (hI.inputs i j)
      change (I.inputLevels i){Level.param} = _
      simpa using! he.symm
  case nested p κ s us params args indices ih =>
    apply (liftOption_spec (F.inductive? p) _).le_wp x
    intro family hi
    by_cases hκ : κ = family.shape.sig
    · rw [dite_eq_left hκ]
      subst κ
      have ⟨η, hb, hη⟩ := hr.declaration hv hi
      exact (nested_spec h hv.wf.env hη hb.templates.toGeneratesHeader s us params args
        (fun i xs => checkPositive F S xs (δ.pushN _) (args i)) indices
        (fun i => ih i (δ.pushN _)) hΓ hps G ρ used post).le_wp x ⟨hs, hg, hp⟩
    rw [dite_eq_right hκ]
    vcgen

end

section

variable {ζ : Sigs} {D : Interpretation ζ} {E : Env ζ} {F : FEnv} {P : Caches → Prop}
  {m n k : Nat} {lps : List Lean.Name} {Γ : Ctx ζ lps.length 0 n}

@[inline] def checkArity (F : FEnv) (lps : List Lean.Name) (G : FCtx)
    (f : Fin k → EExpr) (l : ELevel) (check : RawLevel lps.length → Bool) : CheckM Unit := do
  let v ← readLevelExpr lps l
  guard (check v)
  discard (telescope F lps G (some ∘ f) fun _ => true)

def checkHeader (F : FEnv) (S : Declaration m) : CheckM (FCtx × RawLevel S.levelParams.length) := do
  guard (decide S.levelParams.Nodup)
  let level := if hm : 0 < m then readLevelExpr S.levelParams (S.sorts ⟨0, hm⟩).level else none
  let u ← level
  guard (decide (S.sig.FlagsWF ⟦u⟧))
  let G ← context F S.levelParams (parameter S)
  checkAll fun i =>
    checkArity F S.levelParams G (input S i) S.inputs[i].level fun _ => true
  checkAll fun s =>
    checkArity F S.levelParams G (index S s) (S.sorts s).level fun v =>
      decide ((⟦v⟧ : Level S.levelParams.length) = ⟦u⟧)
  return (G, u)

def TypedArity (F : FEnv) (D : Interpretation ζ) (E : Env ζ)
    (lps : List Lean.Name) (Γ : Ctx ζ lps.length 0 n)
    (f : Fin k → EExpr) (l : ELevel) (Q : Level lps.length → Prop) : Prop :=
  ∃ (Δ : Ctx ζ lps.length n (n + k)) (v : Level lps.length),
    E[Γ] ⊢ Δ ctx ∧ (∀ j, F.Generates D lps (f j) (Δ.proj j)) ∧ ReadsLevel lps l v ∧ Q v

theorem checkArity_spec (h : Inference F D E P) (hΓ : E[Γ] ⊢ ok)
    (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) (f : Fin k → EExpr) (l : ELevel)
    (check : RawLevel lps.length → Bool) (Q : Level lps.length → Prop)
    (hq : ∀ v, check v → Q ⟦v⟧) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena → TypedArity F D E lps Γ f l Q → post () t' ⦄
    checkArity F lps G f l check
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hb, hp⟩
  vcgen [checkArity, telescope_spec h hΓ ρ G used _ _ (fun _ => True) (fun _ _ => trivial)]
  all_goals try assumption
  next hv hc _ _ ht' he Δ hΔ hf _ _ _ =>
    exact hp _ ht' he ⟨Δ, ⟦v⟧, hΔ, by simpa using hf, ⟨v, hv, rfl⟩, hq v hc⟩

theorem checkHeader_spec (h : Inference F D E P) (S : Declaration m)
    (post : FCtx × RawLevel S.levelParams.length → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ G u t', P t' → t'.arena.Extends t.arena →
      S.levelParams.Nodup → Available F D S →
      ∀ (Γ : Ctx ζ S.sig.nlevels 0 S.sig.nparams) ρ used,
        E[Γ] ⊢ ok → FCtx.Binders t'.arena D Γ ρ G used →
        ∀ inputs inputLevels indices,
          (∀ ctors, F.GeneratesHeader D S ⟨Γ, inputs, inputLevels, indices, ⟦u⟧, ctors⟩) →
          (∀ ctors, (∀ s c, CtorWF E ⟨Γ, inputs, inputLevels, indices, ⟦u⟧, ctors⟩ (ctors s c)) →
            InductiveWF E ⟨Γ, inputs, inputLevels, indices, ⟦u⟧, ctors⟩) → post (G, u) t' ⦄
    checkHeader F S
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hp⟩
  simp only [checkHeader, MonadicWP.wp_bind_eq]
  apply (guard_spec _ _).le_wp t
  intro hn
  apply (liftOption_spec _ _).le_wp t
  intro u _
  apply (guard_spec _ _).le_wp t
  intro hw
  refine (context_spec h S.levelParams (parameter S) _).le_wp t ⟨ht, ?_⟩
  intro G t₁ hv₁ _ Γ hΓ hparam ρ used hb
  refine (checkBinders_spec (lps := S.levelParams) Γ ρ G used _ P _
    (fun _ => checkArity_spec h hΓ ρ G used _ _ _ (fun _ => True) (fun _ _ => trivial)) _).le_wp t₁
    ⟨hv₁, hb, ?_⟩
  intro t₂ hv₂ he₂ hi
  refine (checkBinders_spec (lps := S.levelParams) Γ ρ G used _ P _
    (fun _ => checkArity_spec h hΓ ρ G used _ _ _ (· = ⟦u⟧)
      (fun _ hv => of_decide_eq_true hv)) _).le_wp t₂ ⟨hv₂, hb.mono he₂, ?_⟩
  intro t₃ hv₃ _ hs
  vcgen
  choose inputs inputLevels hinputs hgen hlevels _ using hi
  choose indices levels hindices hindex hsort hl using hs
  have ha : Available F D S :=
    ⟨fun i j => ⟨_, hgen i j⟩, fun s j => ⟨_, hindex s j⟩⟩
  arena_mono t₃ at hb
  refine hp G u t₃ hv₃ (by arena_mono) (of_decide_eq_true hn) ha
    Γ ρ used hΓ hb inputs inputLevels indices ?_ ?_
  · intro ctors
    refine ⟨hparam, hgen, hlevels, hindex, ?_⟩
    intro s
    have ⟨_, hv, he⟩ := hsort s
    exact ⟨_, hv, he.trans (hl s)⟩
  intro ctors hc
  exact ⟨of_decide_eq_true hw, hΓ.teleWF, hinputs, hindices, hc⟩

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {P : Caches → Prop}
  {ℓ n k m : Nat} {S : Declaration m}

private theorem ordinary_entries {Γ : Ctx ζ ℓ 0 n} {Q : Level ℓ → Prop}
    {ts : (i : Fin k) → Expr ζ ℓ (n + i.val)} (h : E[Γ] ⊢ (Ctx.ofEntries ts) ctx[Q])
    (i : Fin k) :
    ∃ u, Q u ∧ E[Γ ++ Ctx.ofEntries fun j : Fin i.val => ts (j.castLE i.isLt.le)] ⊢
      ts i : .sort u := by
  induction i using Fin.lastInduction with
  | last =>
    cases h with
    | snoc _ ht => exact ht
  | cast i ih =>
    cases h with
    | snoc h _ => exact ih (ts := fun j => ts j.castSucc) h

def checkFieldLevel (S : Declaration m) (u v : RawLevel S.levelParams.length) : Bool :=
  decide ((⟦u⟧ : Level S.levelParams.length) = Level.zero ∧ S.sig.isImpredicative ∨
    (⟦v⟧ : Level S.levelParams.length) ≤ ⟦u⟧)

def checkPrimitiveCtor (F : FEnv) (S : Declaration m) (G : FCtx)
    (u : RawLevel S.levelParams.length)
    (s : Fin m) (c : Fin (S.sig.nctors s)) : CheckM Unit := do
  let xs ← telescope F S.levelParams G (fun i => some (ordinary S s c i)) (checkFieldLevel S u)
  checkAll fun f => do
    let v ← checkPositive F S xs (positive S s c f) (S.fields s c f)
    guard (checkFieldLevel S u v)
  let _ ← localArgs F S.levelParams xs S.sig.nparams (target S s c) (index S s)
  return ()

def Fields (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (S : Declaration m)
    (Γ : Ctx ζ S.sig.nlevels 0 S.sig.nparams) (u : Level S.sig.nlevels)
    (s : Fin m) (c : Fin (S.sig.nctors s)) : Prop :=
  ∃ C : Ctor ζ S.sig s c,
    (∀ f, F.Generates D S.levelParams (ordinary S s c f) (C.ordinary f).type) ∧
    (∀ f, F.Describes D S.levelParams (positive S s c f) (S.fields s c f) (C.positive f)) ∧
    F.GeneratesArgs D S.levelParams (target S s c) C.targetIndices ∧
    ∀ I : Inductive ζ S.sig, F.GeneratesHeader D S I → I.params = Γ → I.level = u →
      CtorWF E I C

theorem checkPrimitiveCtor_spec (h : Inference F D E P) (hv : F.Valid D E)
    (hr : F.Registrations D E) (ht : Available F D S)
    {Γ : Ctx ζ S.levelParams.length 0 S.sig.nparams} (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat)
    (G : FCtx) (used : UInt64) (u : RawLevel S.levelParams.length)
    (s : Fin m) (c : Fin (S.sig.nctors s)) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena → Fields F D E S Γ ⟦u⟧ s c → post () t' ⦄
    checkPrimitiveCtor F S G u s c
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht₀, hg, hp⟩
  let Q := fun v : Level S.levelParams.length =>
    (⟦u⟧ : Level S.levelParams.length) = Level.zero ∧ S.sig.isImpredicative ∨ v ≤ ⟦u⟧
  have hq (v) (hc : checkFieldLevel S u v) : Q ⟦v⟧ := of_decide_eq_true hc
  let χ := S.sig.ctors s c
  simp only [checkPrimitiveCtor, MonadicWP.wp_bind_eq]
  refine (telescope_spec h hΓ ρ G used (fun i => some (ordinary S s c i))
    (checkFieldLevel S u) Q hq _).le_wp t ⟨ht₀, hg, ?_⟩
  intro xs t₁ ht₁ _ Δ hΔ hgen ρ₁ used₁ hx
  have hΓ' := hΔ.appendCtxWF hΓ
  let args := Metalean.Subst.wkN (ζ := ζ) (ℓ := S.sig.nlevels) (n := S.sig.nparams) χ.nfields
  let Q' := fun f => ∃ v, Positive F D E S (Γ ++ Δ) args (positive S s c f)
    (S.fields s c f) v ∧ Q v
  refine (checkBinders_spec (lps := S.levelParams) (Γ ++ Δ) ρ₁ xs used₁ _ P Q' ?_ _).le_wp t₁
    ⟨ht₁, hx, ?_⟩
  · intro f post
    constructor
    intro a ⟨ha, hb, hpost⟩
    rw [MonadicWP.wp_bind_eq]
    refine (checkPositive_spec h hv hr ht _ _ hΓ' (.wkN χ.nfields) xs ρ₁ used₁ _).le_wp a
      ⟨ha, hb, ?_⟩
    intro v b hb he' hpos
    vcgen
    next hv => exact hpost b hb he' ⟨_, hpos, hq v hv⟩
  intro t₂ ht₂ hv₂ hpos
  refine (localArgs_spec h hΓ' (.wkN χ.nfields) ρ₁ xs used₁ (target S s c) (index S s)
    (ht.indices s) _).le_wp t₂ ⟨ht₂, hx.mono hv₂, ?_⟩
  intro ys t₃ ht₃ _ es _ he ht'
  vcgen
  apply hp t₃ ht₃ (by arena_mono)
  have hΔ' : Δ = Ctx.ofEntries (fun i => Ctx.proj i Δ) := Ctx.ext _ _ fun i => by simp
  rw [hΔ'] at hΔ
  choose us hq₁ ho using ordinary_entries hΔ
  unfold Q' Positive at hpos
  choose vs hp₁ hq₂ using hpos
  choose fs hf hp₂ using hp₁
  let C : Ctor ζ S.sig s c := ⟨fun f => ⟨Ctx.proj f Δ, us f⟩, fs, es⟩
  refine ⟨C, by simpa [C] using! hgen, hf, he, ?_⟩
  intro I hI he₁ he₂
  have hC : C.ordinaryTele = Δ := hΔ'.symm
  constructor
  · intro i
    constructor
    · rw [he₁]
      exact ho i
    · simpa [Inductive.LevelOK, he₂] using! hq₁ i
  · intro i
    rw [he₁, hC]
    exact (hp₂ i I hI).1
  · intro i
    have hz := (hp₂ i I hI).2
    change I.LevelOK ((fs i).level E I Level.param)
    rw [hz]
    simpa [Inductive.LevelOK, he₂] using! hq₂ i
  · rw [he₁, hC]
    intro i
    simpa [Inductive.indexType] using! ht' i _ (hI.indices s i)

def checkBlock (F : FEnv) (S : Declaration m) : CheckM Unit := do
  let (G, u) ← checkHeader F S
  checkAll fun s => checkAll (checkPrimitiveCtor F S G u s)

theorem checkBlock_spec (h : Inference F D E P) (hv : F.Valid D E)
    (hr : F.Registrations D E) (S : Declaration m) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ t', P t' → t'.arena.Extends t.arena → S.levelParams.Nodup →
      ∀ J : Inductive ζ S.sig, InductiveWF E J → F.GeneratesBlock D S J → post () t' ⦄
    checkBlock F S
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht, hp⟩
  rw [checkBlock, MonadicWP.wp_bind_eq]
  refine (checkHeader_spec h S _).le_wp t ⟨ht, ?_⟩
  intro G u t₁ ht₁ _ hn ha Γ ρ used hΓ hb inputs levels indices hg hw
  have hc := checkPrimitiveCtor_spec h hv hr ha hΓ ρ G used u
  refine (checkBinders_spec (lps := S.levelParams) Γ ρ G used _ P _
    (fun s => checkBinders_spec (lps := S.levelParams) Γ ρ G used _ P _ (hc s)) post).le_wp t₁
    ⟨ht₁, hb, ?_⟩
  intro t₂ ht₂ _ hfields
  unfold Fields at hfields
  choose cs ho hf hi hc using hfields
  let J : Inductive ζ S.sig := ⟨Γ, inputs, levels, indices, ⟦u⟧, cs⟩
  exact hp t₂ ht₂ (by arena_mono) hn J
    (hw cs fun s c => hc s c J (hg cs) rfl rfl) ⟨hg cs, ho, hf, hi⟩

end Metalean.Checker.Fast.Template
