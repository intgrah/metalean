/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.SafeFast.Conversion
public import Metalean.Checker.Shared.Source
public import Metalean.Checker.Shared.TypedSubst

import Metalean.Meta.IfRfl
import Metalean.Meta.Typing
import Std.Data.HashMap.Lemmas

@[expose] public section

namespace Metalean.Checker.SafeFast

open Shared Normalisation
open scoped Shared.Cache

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
variable {ω : Type} {trial : Bool}

structure Arrow (ζ : Sigs) (ℓ n : Nat) where
  {ζ₀ : Sigs}
  {ℓ₀ k : Nat}
  domain : Expr ζ ℓ n
  source : Source ζ ℓ ζ₀ ℓ₀
  args : Subst ζ ℓ k n
  body : Expr ζ₀ ℓ₀ (k + 1)

def Arrow.range (p : Arrow ζ ℓ n) := p.source.apply p.args.lift p.body

def Arrow.rangeImpl (p : Arrow ζ ℓ n) :=
  p.source.apply (Source.Lifted.values p.args false 0).val p.body

@[csimp] theorem Arrow.range_eq : @Arrow.range = @Arrow.rangeImpl := by
  funext ζ ℓ n p
  rw [rangeImpl, (Source.Lifted.values p.args false 0).property]
  rfl

inductive Result (ζ : Sigs) (ℓ n : Nat) where
  | term (t : Expr ζ ℓ n)
  | arrow (p : Arrow ζ ℓ n)

def Result.type : Result ζ ℓ n → Expr ζ ℓ n
  | .term t => t
  | .arrow p => .forallE p.domain p.range

def Result.instantiate {ζ₀ : Sigs} {ℓ₀ k : Nat} (s : Source ζ ℓ ζ₀ ℓ₀)
    (σ : Subst ζ ℓ k n) :
    (t : Expr ζ₀ ℓ₀ k) → {r : Result ζ ℓ n // r.type = s.apply σ t}
  | .forallE A B => ⟨.arrow ⟨s.apply σ A, s, σ, B⟩, by cases s <;> rfl⟩
  | t => ⟨.term (s.apply σ t), rfl⟩

def Arrow.apply (p : Arrow ζ ℓ n) (a : Thunk (Expr ζ ℓ n)) : Result ζ ℓ n :=
  (Result.instantiate p.source (Source.extend p.args a).val p.body).val

def Result.read (h : m ≤ n) : (r : Result ζ ℓ m) → {s : Result ζ ℓ n // s.type = Slot.read h r.type}
  | .term t => ⟨.term (Slot.read h t), rfl⟩
  | .arrow p => by
    by_cases he : m = n
    · subst m
      exact ⟨.arrow p, by simp [Slot.read]⟩
    let ⟨σ, hs⟩ := Source.arguments (f := p.args.rename (Fin.castLE h))
      fun i => Source.rename (Fin.castLE h) (p.args i)
    exact ⟨.arrow ⟨Slot.read h p.domain, p.source, σ, p.body⟩, by
      simp [Result.type, Slot.read_eq, Arrow.range, Source.apply, hs]⟩

theorem Arrow.apply_type (p : Arrow ζ ℓ n) (a : Thunk (Expr ζ ℓ n)) :
    (p.apply a).type = p.range.inst a.get := by
  rw [apply, (Result.instantiate _ _ _).property, range, Source.apply, Source.apply,
    Expr.inst_subst_lift, (Source.extend p.args a).property]

abbrev Inferred (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) :=
  DecidableExists fun t : Result ζ ℓ n => E[Γ] ⊢ e : t.type

structure Synthesis (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) where
  value : Thunk (Expr ζ ℓ n)
  eq : value.get = e
  result : Inferred E Γ e

def Synthesis.expr {e : Expr ζ ℓ n} (_ : Synthesis E Γ e) := e

@[inline] def Synthesis.force {e : Expr ζ ℓ n} (r : Synthesis E Γ e) := r.value.get

@[csimp] theorem Synthesis.expr_eq : @Synthesis.expr = @Synthesis.force := by
  funext ζ E ℓ n Γ e r
  exact r.eq.symm

namespace Cache

variable {α : Type}

inductive Instantiation {ζ : Sigs} {ℓ : Nat} :
    {m n : Nat} → Subst ζ ℓ m n → Type where
  | identity {n : Nat} : Instantiation (Subst.id (n := n))
  | deferred {m n : Nat} {σ : Subst ζ ℓ m n} (ρ : Source.Lifted ζ ℓ m n)
    (eq : ρ.subst = σ) : Instantiation σ

structure Cached (ζ : Sigs) (ℓ : Nat) where
  {p q : Nat}
  expr : Expr ζ ℓ p
  value : Thunk (Expr ζ ℓ q)
  result : Result ζ ℓ q

structure Cached.Valid (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ m n)
    (r : Cached ζ ℓ) : Prop where
  he : r.p ≤ m
  ht : r.q ≤ n
  eq : Slot.read ht r.value.get = (Slot.read he r.expr).subst σ
  typed : E[Γ] ⊢ (Slot.read he r.expr).subst σ : Slot.read ht r.result.type

section

variable {p q : Nat} {σ : Subst ζ ℓ p q}

def Instantiation.start (args : {τ // τ = σ}) : Instantiation σ :=
  .deferred (.start args.val 16) args.property

def Instantiation.liftN (k : Nat) : Instantiation σ → Instantiation (σ.liftN k)
  | .identity => by rw [Subst.liftN_id]; exact .identity
  | .deferred ρ h => .deferred (ρ.liftN k) (by rw [ρ.subst_liftN, h])

def Instantiation.value : Instantiation σ → ∀ e : Expr ζ ℓ p,
    {v : Thunk (Expr ζ ℓ q) // v.get = e.subst σ}
  | .identity => fun e => ⟨Thunk.pure e, (Expr.subst_id e).symm⟩
  | .deferred ρ h => fun e =>
    ⟨⟨fun _ => (Source.run .localType ρ e).val⟩,
      (Source.run .localType ρ e).property.trans (congrArg (fun τ => e.subst τ) h)⟩

def Instantiation.args : Instantiation σ → {τ // τ = σ}
  | .identity => ⟨Subst.id, rfl⟩
  | .deferred ρ h => ⟨ρ.subst, h⟩

def Instantiation.apply (_ : Instantiation σ) (e : Expr ζ ℓ p) := e.subst σ

@[inline] def Instantiation.force (s : Instantiation σ) (e : Expr ζ ℓ p) := (s.value e).val.get

@[csimp] theorem Instantiation.apply_eq : @apply = @force := by
  funext ζ ℓ p q σ s e
  exact (s.value e).property.symm

def Instantiation.block {ι : IndSig} (s : Instantiation σ) :
    BlockElim ζ ℓ p ι → BlockElim ζ ℓ q ι
  | ⟨u, ms, cs, qs⟩ =>
    ⟨u, fun i => s.apply (ms i), fun i j => s.apply (cs i j),
      fun i j k => (qs i j k).subst (σ.liftN _)⟩

def Instantiation.indArgs {ι : IndSig} (_ : Instantiation σ) (a : IndArgs ζ ℓ p ι) :=
  a.subst σ

def Instantiation.indArgsImpl {ι : IndSig} : Instantiation σ → IndArgs ζ ℓ p ι → IndArgs ζ ℓ q ι
  | .identity => id
  | .deferred ρ _ => fun a =>
    { a with
      params := (Source.arguments fun i => Source.run .localType ρ (a.params i)).val
      inputs :=
        (Source.arguments fun i => Source.run .localType (ρ.liftN (ι.arity i)) (a.inputs i)).val }

@[csimp] theorem Instantiation.indArgs_eq : @indArgs = @indArgsImpl := by
  funext ζ ℓ p q σ ι s a
  cases s with
  | identity => simp [indArgs, indArgsImpl]
  | deferred ρ h =>
    subst σ
    simp only [indArgs, indArgsImpl, (Source.arguments _).property]
    simp [IndArgs.subst, Source.instantiate, Source.Lifted.subst_liftN]

def Instantiation.extend (s : Instantiation σ) (v : Expr ζ ℓ q) : Instantiation (σ.extend v) :=
  let ⟨τ, ht⟩ := Source.extend s.args.val (Thunk.pure v)
  .start ⟨τ, by rw [ht, s.args.property]; rfl⟩

end

variable {σ : Subst ζ ℓ m n}

structure Scope (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ m n) where
  terms : Std.HashMap UInt64 (Cached ζ ℓ)
  valid : ∀ {key : UInt64} {r : Cached ζ ℓ}, terms[key]? = some r → r.Valid E Γ σ
  inst : Instantiation σ

def Scope.insert (s : Scope E Γ σ) (key : UInt64) (e : Expr ζ ℓ m)
    (r : Synthesis E Γ (e.subst σ)) : Scope E Γ σ :=
  match r.result with
  | .isFalse _ => s
  | .isTrue t ht => { s with
    terms := s.terms.insert key ⟨e, r.value, t⟩
    valid := by
      intro i v h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · cases h
        exact ⟨le_rfl, le_rfl, by simpa [Slot.read] using r.eq, by simpa [Slot.read] using ht⟩
      · exact s.valid h }

def Scope.wkN {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} (s : Scope E Γ σ) :
    Scope E (Γ ++ Δ) (σ.liftN k) where
  terms := s.terms
  inst := s.inst.liftN k
  valid := by
    intro key r h
    have hr := s.valid h
    refine ⟨hr.he.trans (Nat.le_add_right _ _), hr.ht.trans (Nat.le_add_right _ _), ?_, ?_⟩
    · rw [Slot.read_wkN hr.he, Slot.read_wkN hr.ht, Expr.wkN_subst, hr.eq]
    · rw [Slot.read_wkN hr.he, Slot.read_wkN hr.ht, Expr.wkN_subst]
      exact hr.typed.wkN

def Scope.extend (s : Scope E Γ σ) (v : Expr ζ ℓ n) : Scope E Γ (σ.extend v) where
  terms := s.terms
  inst := s.inst.extend v
  valid := by
    intro key r h
    have hr := s.valid h
    refine ⟨hr.he.trans (Nat.le_add_right _ 1), hr.ht, ?_, ?_⟩
    · rw [Slot.read_wkN hr.he, Expr.wkN, Expr.wk_subst_extend, hr.eq, Expr.wkN]
    · rw [Slot.read_wkN hr.he, Expr.wkN, Expr.wk_subst_extend]
      exact hr.typed

abbrev CheckM (ω : Type) (trial : Bool) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (σ : Subst ζ ℓ m n) :=
  StateRefT' ω (Scope E Γ σ) (CheckConvM ω trial E ℓ)

@[inline] def convert (f : ConvM ω E ℓ α) : CheckM ω trial E Γ σ α :=
  fun _ => ExceptT.lift f

@[inline] def run (f : ∀ ω, CheckM ω false E Γ Subst.id α) (hints : PArray Export.Hints := ∅) : α :=
  runST fun ω => do
    match ← ((f ω).run' ⟨∅, by simp, .identity⟩).run.run' { hints } with
    | .ok a => return a
    | .error ⟨h⟩ => nomatch h

def scopedRun (s : Scope E Γ σ) (f : CheckM ω trial E Γ σ α) (dataTrial : Bool) :
    ConvM ω E ℓ (Except (PLift (trial = true)) α) := do
  let memo ← get
  let initial : Memo E ℓ := {
    hints := memo.hints
    dataTrial
    depth := if dataTrial then 20 else memo.depth
  }
  fun _ => (f.run' s).run.run' initial

def localCache (f : CheckM ω trial E Γ σ α) : CheckM ω trial E Γ σ α := do
  let s ← get
  fun _ => ExceptT.mk do
    let memo ← get
    scopedRun s f memo.dataTrial

def attempt {A : Expr ζ ℓ n} (u : Level ℓ)
    (f : CheckM ω true E (Γ.snoc A) σ.lift α) : CheckM ω trial E Γ σ (Option α) := do
  let s ← get
  let s := s.wkN (Δ := .snoc .nil A)
  fun _ => do
    let result ← ExceptT.lift do
      if u == .zero && !(← get).dataTrial then return ← (f.run' s).run
      scopedRun s f (u != .zero)
    return result.toOption

def withLet {v : Expr ζ ℓ n}
    (f : CheckM ω trial E Γ (σ.extend v) α) : CheckM ω trial E Γ σ α := do
  let s ← get
  fun _ => f.run' (s.extend v)

def withTele {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    (f : CheckM ω trial E (Γ ++ Δ) (σ.liftN k) α) : CheckM ω trial E Γ σ α := do
  let s ← get
  fun _ => f.run' s.wkN

def withInputs (τ : TypedSubst E Γ m) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    (hΔ : E[Γ] ⊢ Δ ctx)
    (f : CheckM ω trial E (Γ ++ Δ) (τ.liftN hΔ).subst α) : CheckM ω trial E Γ τ.subst α := by
  by_cases h : k = 0
  · subst k
    have he : Δ = .nil := eq_of_heq (Δ.heq_nil le_rfl)
    subst Δ
    exact f
  · exact withTele (Δ := Δ) f

def Instantiation.synthesize (s : Instantiation σ) (e : Expr ζ ℓ m) (r : Inferred E Γ (e.subst σ)) :
    Synthesis E Γ (e.subst σ) :=
  let ⟨v, h⟩ := s.value e
  ⟨v, h, r⟩

@[inline] def Cached.read (r : Cached ζ ℓ) (hr : r.Valid E Γ σ) (s : Instantiation σ)
    (e : Expr ζ ℓ m) :
    Option (Synthesis E Γ (e.subst σ)) := do
  let ⟨he⟩ ← Slot.sameRead hr.he r.expr e
  if h : r.q = n then
    return ⟨h ▸ r.value, by
      subst n
      simpa [Slot.read] using hr.eq.trans (congrArg (Expr.subst σ) he),
      .isTrue (h ▸ r.result) (by
        subst n
        rw [← he]
        simpa [Slot.read] using hr.typed)⟩
  let ⟨t, ht⟩ := r.result.read hr.ht
  let result : Inferred E Γ (e.subst σ) := .isTrue t (by rw [← he, ht]; exact hr.typed)
  if m == n || (e matches .var .. | .const ..) then return s.synthesize e result
  return ⟨⟨fun _ => Slot.read hr.ht r.value.get⟩, hr.eq.trans (congrArg (Expr.subst σ) he), result⟩

@[inline] def memoize (τ : TypedSubst E Γ m) (e : Expr ζ ℓ m)
    (f : Instantiation τ.subst → CheckM ω trial E Γ τ.subst (Synthesis E Γ (e.subst τ.subst))) :
    CheckM ω trial E Γ τ.subst (Synthesis E Γ (e.subst τ.subst)) := do
  if e matches .sort .. then return ← f (← get).inst
  if let .var v := e then
    let slot := τ.slots[v.val]
    if slot.scope == n || (slot.type matches .var .. | .sort .. | .const ..) then
      return ← f (← get).inst
  let key := termKey e
  let s ← get
  if let some ⟨r, h⟩ := s.terms[key]?.attach then
    if let some v := r.read (s.valid h) s.inst e then
      if r.q != n then modify fun s => s.insert key e v
      return v
  let r ← f s.inst
  modify fun s => s.insert key e r
  return r

@[inline] def inferred {e : Expr ζ ℓ n} (v : {t : Thunk (Expr ζ ℓ n) // t.get = e})
    (f : CheckM ω trial E Γ σ (Inferred E Γ e)) : CheckM ω trial E Γ σ (Synthesis E Γ e) := do
  return ⟨v.val, v.property, ← f⟩

def lift (τ : TypedSubst E Γ m) {A : Expr ζ ℓ n} (hA : E[Γ] ⊢ A typ) :
    TypedSubst E (Γ.snoc A) (m + 1) :=
  let T := Source.rename (Ren.wkN 1) A
  let ρ : Subst ζ ℓ m (n + 1) := fun i => (τ.type i).wk
  TypedSubst.pack (τ.slots.push ⟨n + 1, .var (Fin.last n), T.val⟩)
    τ.subst.lift (ρ.extend A.wk) (by
      intro i
      cases i using Fin.lastCases with
      | last =>
        have he : T.val = A.wk := T.property.trans (A.wkN_eq_rename 1).symm
        simp [he, Slot.here]
      | cast i => simpa [ρ, Expr.wkN] using (τ.valid i).wkN 1) (τ.ok.snoc hA) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa using CtxWF.varLast (τ.ok.snoc hA)
        | cast i => simpa [ρ] using (τ.typed i).wk A)

end Cache

open Cache (CheckM)

variable {e t : Expr ζ ℓ n} {σ : Subst ζ ℓ m n} [Shortcuts E]

@[inline] def withHead {α : Type} {P : α → Prop} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (inv : ∀ {a}, P a → ∃ t, E[Γ] ⊢ e : t)
    (f : ∀ T, E[Γ] ⊢ e : T → E[Γ] ⊢ T whnf → DecidableExists P) :
    Inferred E Γ e → CheckM ω trial E Γ σ (DecidableExists P)
  | .isFalse hn => pure (.isFalse fun ⟨_, h⟩ => (inv h).elim fun t ht => hn ⟨.term t, ht⟩)
  | .isTrue t ht => do
    let ⟨T, hr, hw⟩ ← Cache.convert (typeHead hE hΓ 32 t.type ht.regular)
    return f T (hr.conv ht) hw

def expectSort (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (r : Synthesis E Γ e) :
    CheckM ω trial E Γ σ (DecidableExists fun u => E[Γ] ⊢ e : .sort u) :=
  withHead hE hΓ (fun h => ⟨_, h⟩) (fun T ht hw => by
    have hs (u : Level ℓ) (he : E[Γ] ⊢ e : .sort u) : T = .sort u := by
      have hc := shape hE hΓ hw (Defeq.uniqTy hE hΓ ht he) (normal_sort E Γ u)
      cases hc
      rfl
    cases T with
    | sort u => exact .isTrue u ht
    | _ => exact .isFalse fun ⟨u, hu⟩ => by cases hs u hu) r.result

def expectForall (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (d : Inferred E Γ e) :
    CheckM ω trial E Γ σ (DecidableExists fun p : Arrow ζ ℓ n =>
      E[Γ] ⊢ e : .forallE p.domain p.range) := do
  if let .isTrue (.arrow p) ht := d then return .isTrue p ht
  withHead hE hΓ (fun h => ⟨_, h⟩) (fun T ht hw => by
    have hs (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) (he : E[Γ] ⊢ e : .forallE A B) :
        ∃ d c, T = .forallE d c := by
      have ⟨_, ha⟩ := he.regular
      have ⟨_, hn⟩ := Normalisation.normalisation hE hΓ ha
      have ⟨_, _, _, _, _, _, h⟩ := forallE_inv hn
      have hc := shape hE hΓ hw (Defeq.uniqTy hE hΓ ht he) hn
      rw [h] at hc
      cases hc
      exact ⟨_, _, rfl⟩
    cases T with
    | forallE A B =>
      exact .isTrue ⟨A, .localType, .id, B⟩
        (by simpa [Arrow.range, Source.apply, Source.instantiate])
    | _ => exact .isFalse fun ⟨_, h⟩ => by have ⟨_, _, he⟩ := hs _ _ h; cases he) d

def inferProjection (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (idx : Nat)
    (r : Synthesis E Γ e) : CheckM ω trial E Γ σ (Inferred E Γ (.proj idx e)) :=
  withHead hE hΓ (fun ht => by
    have ⟨_, _, _, _, _, _, _, _, _, hm, _⟩ := Defeq.proj_typed hE hΓ ht
    exact ⟨_, hm⟩) (fun T ht hw =>
      (projectionType hE hΓ idx T ht hw).bind (fun h => ⟨_, h⟩) fun t h =>
        .isTrue (.term t) h) r.result

def checkInferred (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Inferred E Γ e → CheckConvM ω trial E ℓ (Decidable (E[Γ] ⊢ e : t))
  | .isFalse hn => pure (.isFalse fun he => hn ⟨.term t, he⟩)
  | .isTrue v he => do
    let d ← checkTypeEq hE hΓ v.type t he.regular ht
    return @decidable_of_decidable_of_iff (E[Γ] ⊢ v.type ≡ t typ) _ d
      ⟨fun h => h.conv he, Defeq.uniqTy hE hΓ he⟩

@[inline] def expectType (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) (r : CheckM ω trial E Γ σ (Synthesis E Γ e)) :
    CheckM ω trial E Γ σ (Decidable (E[Γ] ⊢ e : t)) := do
  let v ← r
  StateRefT'.lift (checkInferred hE hΓ t ht v.result)

set_option linter.longDeclaration false in
mutual

@[nospecialize] def inferSubst (hE : E ⊢ ok) {trial : Bool} {n m : @& Nat}
    {Γ : @& Ctx ζ ℓ 0 n} (τ : @& TypedSubst E Γ m) (e : @& Expr ζ ℓ m) :
    CheckM ω trial E Γ τ.subst (Synthesis E Γ (e.subst τ.subst)) :=
  Cache.memoize τ e fun inst => match e, inst.value e with
  | .var v, value => pure ⟨value.val, value.property, .isTrue (.term (τ.type v)) (τ.typed v)⟩
  | .sort l, value => pure ⟨value.val, value.property, .isTrue (.term (.sort (.succ l))) .sortDF⟩
  | .const η ls, value => Cache.inferred value <|
    let d := E.find η
    let ⟨r, hr⟩ := Result.instantiate (.constant d.pre ls) Fin.elim0 d.entry.constType (n := n)
    pure <| .isTrue r <| by
      rw [hr]
      change E[Γ] ⊢ .const η ls : Expr.subst Fin.elim0 (constType E η){ls}
      rw [Expr.subst_closed, constType_eq]
      have ⟨_, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
      exact .constDF htype
  | .ind η s ls ps as is, value => Cache.inferred value <| do
    let a := inst.indArgs ⟨η, ls, ps, as⟩
    have hB := (hE.entryWF η).block
    DecidableExists.ofDecidable (fun h => Defeq.ind_typed (a := a) hE τ.ok h)
      (fun ⟨hp, ha, hi⟩ => ⟨.term _, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩) <$>
    decideAndM (Fin.decideForallLtM fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAndM (Fin.decideForallM fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      Cache.withInputs τ (hB.inputTele i hp)
        (expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i)))) fun _ =>
    Fin.decideForallLtM fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))
  | .ctor η s c ls ps as fds posFds, value => Cache.inferred value <| do
    let a := inst.indArgs ⟨η, ls, ps, as⟩
    have hB := (hE.entryWF η).block
    DecidableExists.ofDecidable (fun h => Defeq.ctor_typed (a := a) hE τ.ok h)
      (fun ⟨hp, ha, hf, hr⟩ =>
        ⟨.term _, .ctor_congr (a₁ := a) (a₂ := a) hE (.id τ.ok) ⟨rfl, rfl, hp, ha⟩ hf hr⟩) <$>
    decideAndM (Fin.decideForallLtM fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    decideAndM (Fin.decideForallM fun i =>
      let τ' := τ.liftN (hB.inputTele i hp)
      Cache.withInputs τ (hB.inputTele i hp)
        (expectType hE τ'.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ' (as i)))) fun ha =>
    decideAndM (Fin.decideForallLtM fun f hlt =>
      expectType hE τ.ok _ ⟨_, ((hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp hlt).left⟩
        (inferSubst hE τ (fds f))) fun hf =>
    Fin.decideForallM fun f =>
      expectType hE τ.ok _ ((hB.ctors s c).positiveFieldExpr (a := a) hE τ.ok f hp ha hf)
        (inferSubst hE τ (posFds f))
  | .proj idx maj, value => Cache.inferred value <| do
    let r ← inferSubst hE τ maj
    inferProjection (e := r.expr) hE τ.ok idx r
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is maj, value => Cache.inferred value <| do
    let a := inst.indArgs ⟨η, ls, ps, as⟩
    let indices := fun i => inst.apply (is i)
    let xs := fun i =>
      let body := inst.liftN (_ + 1)
      Lifting.mk (a.inputs i) (vs i) (body.apply (preds i)) (body.apply (secs i))
    let b := BlockElim.mk u ms cs qs
    let F := Eliminator.ofLiftings η ls a.params xs (inst.block b)
    have hB := (hE.entryWF η).block
    DecidableExists.ofDecidable (fun h =>
      have ⟨hp, ha, hP, hh, hr, hm, hc, hq, hi, hx⟩ := Defeq.recr_typed (F := F) hE τ.ok h
      ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩)
      (fun ⟨hp, ha, hP, hh, ⟨hr, hm, hq, hc⟩, hi, hx⟩ =>
        ⟨.term (Inductive.motiveResult (F.motive s) indices (inst.apply maj)),
          .recr (F₁ := F) (F₂ := F) ⟨rfl, rfl, hp, ha⟩ rfl hP hh rfl hr hm hc hq hi hx⟩) <$>
    decideAndM (Fin.decideForallLtM fun p hlt =>
      expectType hE τ.ok _ (Inductive.paramType_isType hB p hlt) (inferSubst hE τ (ps p))) fun hp =>
    let ρ i := τ.liftN (hB.inputTele i hp)
    decideAndM (Fin.decideForallM fun i =>
      Cache.withInputs τ (hB.inputTele i hp)
        (expectType hE (ρ i).ok _ ⟨_, .sortDF⟩ (inferSubst hE (ρ i) (as i)))) fun ha =>
    let υ i := Cache.lift (ρ i) ⟨_, ha i⟩
    decideAndM (Fin.decideForallM fun i =>
      Cache.withInputs τ (hB.inputTele i hp) <| Cache.withTele (Δ := .snoc .nil (a.inputs i))
        (expectType hE (υ i).ok (.sort (vs i)) ⟨_, .sortDF⟩
          (inferSubst hE (υ i) (preds i)))) fun hP =>
    decideAndM (Fin.decideForallM fun i =>
      Cache.withInputs τ (hB.inputTele i hp) <| Cache.withTele (Δ := .snoc .nil (a.inputs i))
        (expectType hE (υ i).ok _ ⟨_, hP i⟩ (inferSubst hE (υ i) (secs i)))) fun _ =>
    decideAndM (checkBlock hE τ η ls a.params xs b ⟨hp, fun i => ⟨ha i, rfl, hP i⟩⟩) fun _ =>
    decideAndM (Fin.decideForallLtM fun i hlt =>
      expectType hE τ.ok _ (Inductive.indexType_isType (hB.indices s) i τ.ok hp hlt)
        (inferSubst hE τ (is i))) fun hi =>
    expectType hE τ.ok (a.ind s indices) ⟨_, .indDF (a₁ := a) (a₂ := a) rfl rfl hp ha hi⟩
      (inferSubst hE τ maj)
  | .quot _ _ α r, value => Cache.inferred value <|
    DecidableExists.ofDecidable (fun h => h.quot_formation_inv)
      (fun ⟨hα, hr⟩ => ⟨.term _, .quotDF hα hr⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)
  | .quotMk _ _ α r e, value => Cache.inferred value <|
    DecidableExists.ofDecidable (fun h => h.quotMk_typed)
      (fun ⟨hα, hr, he⟩ => ⟨.term _, .quotMkDF hα hr he⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun _ =>
    expectType hE τ.ok _ ⟨_, hα⟩ (inferSubst hE τ e)
  | .quotLift η _ _ α r β f h a, value => Cache.inferred value <|
    DecidableExists.ofDecidable (fun he => he.quotLift_typed (hE.eqBlock η))
      (fun ⟨hα, hr, hβ, hf, hh, ha⟩ => ⟨.term _, .quotLiftDF hα hr hβ hf hh ha⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ β)) fun hβ =>
    decideAndM (expectType hE τ.ok _ ⟨_, .forallEDF hα (hβ.wk _) (hβ.wk _)⟩
      (inferSubst hE τ f)) fun hf =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.compatType_congr (hE.eqBlock η) hα hr hβ hf⟩
      (inferSubst hE τ h)) fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ a)
  | .quotInd _ _ α r β f e, value => Cache.inferred value <|
    DecidableExists.ofDecidable (fun h => h.quotInd_typed)
      (fun ⟨hα, hr, hβ, hf, he⟩ => ⟨.term _, .quotIndDF hα hr hβ hf he
        (.appDF (.quotDF hα.left hr.left) .sortDF hβ he .sortDF)⟩) <$>
    decideAndM (expectType hE τ.ok _ ⟨_, .sortDF⟩ (inferSubst hE τ α)) fun hα =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.relType_congr hα⟩ (inferSubst hE τ r)) fun hr =>
    decideAndM (expectType hE τ.ok _ (by typing) (inferSubst hE τ β)) fun hβ =>
    decideAndM (expectType hE τ.ok _ ⟨_, Quot.minorType_congr hα hr hβ⟩ (inferSubst hE τ f))
      fun _ =>
    expectType hE τ.ok _ ⟨_, .quotDF hα hr⟩ (inferSubst hE τ e)
  | .app f a, value => do
    let rf ← inferSubst hE τ f
    match ← expectForall hE τ.ok rf.result with
    | .isFalse hn =>
      return ⟨value.val, value.property, .isFalse fun ⟨_, h⟩ => by
        have ⟨A, B, hf, _, _⟩ := h.app_inv
        exact hn ⟨⟨A, .localType, .id, B⟩, by
          simpa [Arrow.range, Source.apply, Source.instantiate] using hf⟩⟩
    | .isTrue p hf =>
      let A := p.domain
      let B := p.range
      have hinv : E[Γ] ⊢ A typ ∧ E[Γ.snoc A] ⊢ B typ :=
        have ⟨_, hpi⟩ := hf.regular
        hpi.forallE_inv
      let check : CheckM ω trial E Γ τ.subst
          (Synthesis E Γ (a.subst τ.subst) × Decidable (E[Γ] ⊢ a.subst τ.subst : A)) := do
        let ra ← inferSubst hE τ a
        let d ← StateRefT'.lift (checkInferred hE τ.ok A hinv.1 ra.result)
        pure (ra, d)
      let (ra, d) ← if m != n && (a matches .lam ..) && probeFuel .term 16384 a == 0 then
        Cache.localCache check
      else check
      let result : Inferred E Γ ((f.app a).subst τ.subst) := DecidableExists.ofDecidable
        (p := E[Γ] ⊢ a.subst τ.subst : A) (fun h =>
          have ⟨_, _, hf', ha, _⟩ := Defeq.app_inv h
          ((Defeq.uniqTy hE τ.ok hf' hf).forallE_inj hE τ.ok).1.conv ha)
        (fun ha => ⟨p.apply ra.value, by
          rw [Arrow.apply_type, ra.eq]
          exact hf.app ha⟩)
        d
      if m == n then return ⟨value.val, value.property, result⟩
      let value := Thunk.mk fun _ => rf.value.get.app ra.value.get
      return ⟨value, congr(Expr.app $(rf.eq) $(ra.eq)), result⟩
  | .lam A b, value => Cache.inferred value <| do
    let r ← inferSubst hE τ A
    DecidableExists.bindM (expectSort hE τ.ok r)
      (fun h => h.lam_inv.elim fun _ h => h.1) fun u hA => do
    let A' := r.expr
    DecidableExists.bindM (Cache.withTele (Δ := .snoc .nil A')
      (Synthesis.result <$> inferSubst hE (Cache.lift τ (A := A') ⟨u, hA⟩) b))
      (fun h => h.lam_inv.elim fun B h => ⟨.term B, h.2.1⟩) fun B hb => do
    return .isTrue (.term (.forallE A' B.type)) <| by
      have ⟨_, hB⟩ := hb.regular
      exact .lamDF hA hB hB hb hb
  | .forallE A B, value => Cache.inferred value <| do
    let r ← inferSubst hE τ A
    DecidableExists.bindM (expectSort hE τ.ok r)
      (fun h => h.forallE_ty_inv.imp fun _ h => h.elim fun _ h => h.1) fun u hA => do
    let A' := r.expr
    let τ' := Cache.lift τ (A := A') ⟨u, hA⟩
    DecidableExists.bindM (Cache.withTele (Δ := .snoc .nil A')
      (inferSubst hE τ' B >>= expectSort hE τ'.ok))
      (fun h => h.forallE_ty_inv.elim fun _ h => h.imp fun _ h => h.2.1) fun v hB =>
    pure (.isTrue (.term (.sort (.imax u v))) (.forallEDF hA hB hB))
  | .letE A v b, value => Cache.inferred value <| do
    let r ← inferSubst hE τ A
    DecidableExists.bindM (expectSort hE τ.ok r)
      (fun h => h.letE_inv.elim fun _ h => h.1) fun u hA => do
    let A' := r.expr
    let size := 16384 - probeFuel .term 16384 v
    let large := size == 16384
    let abstractValue := (u == .zero || large || (size > 512 && (b matches .letE ..))) &&
      probeFuel .term 16384 b == 0
    let check := do
      let rv ← inferSubst hE τ v
      let d ← expectType hE τ.ok A' ⟨u, hA⟩ (pure rv)
      pure (rv, d)
    let (rv, d) ← if abstractValue && large then Cache.localCache check else check
    match d with
    | .isFalse hn => return .isFalse fun ⟨_, h⟩ => have ⟨_, _, hv, _⟩ := h.letE_inv; hn hv
    | .isTrue hv =>
      if abstractValue then
        let ρ := Cache.lift τ (A := A') ⟨u, hA⟩
        if let some ⟨_, _, .isTrue B hb⟩ ← Cache.attempt u (inferSubst hE (trial := true) ρ b) then
          let ⟨σ, hs⟩ := Source.extend Subst.id rv.value
          let T := Source.localType.apply σ B.type
          have ht : E[Γ] ⊢ (b.subst τ.subst.lift).inst (v.subst τ.subst) : T := by
            change E[Γ] ⊢ _ : B.type.subst σ
            rw [hs, rv.eq]
            exact hb.substitution_congr (.extend .id hv.regular (by simpa using hv))
          return .isTrue (.term T) (ht.regular.elim fun _ hT => (Defeq.zeta hA hv hT ht).left)
        if h : trial then throw (PLift.up h)
      let τ' := τ.extend (A := A') (e := rv.value.get) (rv.eq.symm ▸ hv)
      let r ← Cache.withLet (inferSubst hE τ' b)
      have hb : Inferred E Γ ((b.subst τ.subst.lift).inst (v.subst τ.subst)) := by
        rw [Expr.inst_subst_lift]
        rw [← rv.eq]
        exact r.result
      return hb.bind
        (fun h => h.letE_inv.elim fun t h => ⟨.term t, h.2.2.1⟩) fun B hb =>
      .isTrue B <|
        have ⟨_, hB⟩ := hb.regular
        (Defeq.zeta hA hv hB hb).left

@[nospecialize] def checkChoice (hE : E ⊢ ok) {trial : Bool} {n p : Nat} {Γ :
    Ctx ζ ℓ 0 n} (τ : TypedSubst E Γ p)
    {α : IndArity} {fields} (F : Eliminator ζ ℓ n ⟨α, fields⟩) {m : Nat} (σ : Subst ζ ℓ m n)
    {Δ : Ctx ζ α.nlevels 0 m} {ps : Subst ζ α.nlevels α.nparams m} (hΔ : E[Δ] ⊢ ok)
    (hσ : E[Γ] ⊢ σ ⊣ Δ{F.args.levels})
    (he : Subst.comp ps{F.args.levels} σ = F.args.params)
    (hP : PredicatesWF E Γ F)
    (hm : ∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) {d : FieldSig α} :
    (fd : PosField ζ α.nlevels m d) → (q : FieldElim ζ ℓ p d) →
    E[Δ] ⊢[(E.get F.args.head).block; ps] fd pos →
    CheckM ω trial E Γ τ.subst (Decidable (E[Γ] ⊢
      [F; fd{F.args.levels}.subst σ] q.subst τ.subst ≡
      [F; fd{F.args.levels}.subst σ] q.subst τ.subst))
  | _, .skip => fun _ => pure (.isTrue .skip)
  | .leaf .., .leaf => fun _ => pure (.isTrue .leaf)
  | .input .., .input => fun _ => pure (.isTrue .input)
  | .pi t _ b, .pi q => fun hd => by
    have ht : E[Δ] ⊢ t typ := match hd with | .pi ht _ => ⟨_, ht⟩
    have hti : E[Δ{F.args.levels}] ⊢ t{F.args.levels} typ := by
      have ⟨u, h⟩ := ht
      exact ⟨u{F.args.levels}, h.instLevel F.args.levels⟩
    have ht' : E[Γ] ⊢ t{F.args.levels}.subst σ typ := hti.substitution hσ
    let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{F.args.levels}.subst σ)
    let d := checkChoice hE (trial := trial) (Cache.lift τ ht') (F.subst Subst.wk)
      σ.lift (hΔ.snoc ht) (SubstEq.lift hti hσ) (Inductive.params_lift he)
      (hP.wkN (Θ := Θ)) (Defeq.motives_wkN (Θ := Θ) hm) b q (match hd with | .pi _ hb => hb)
    exact do
      let r ← Cache.withTele (Δ := Θ) d
      return @decidable_of_decidable_of_iff _ _ r ⟨.pi, fun h => by cases h; assumption⟩
  | .nested (κ := κ) η ls qs args _, .nested ⟨u, ms, cs, rs⟩ es => fun hd => do
    let us := ls{F.args.levels}
    let params := Subst.comp qs{F.args.levels} σ
    let inputs := fun i => (args i){F.args.levels}.subst (σ.liftN (κ.arity i))
    let xs := fun i => (inputs i).interpret E (F.subst (Subst.wkN _))
      ((es i).subst (τ.subst.liftN _))
    let b := BlockElim.mk u ms cs rs
    have hB := (hE.entryWF η).block
    have hqs : ∀ p, E[Δ] ⊢ qs p : (E.get η).block.paramType ls qs p :=
      match hd with | .nested hqs _ _ _ => hqs
    have hp' : ∀ p, E[Γ] ⊢ params p : (E.get η).block.paramType us params p := by
      intro p
      have h := ((hqs p).instLevel F.args.levels).substitution hσ
      rw [Inductive.paramType_instL, Inductive.paramType_subst] at h
      exact h
    have hΔ' (i : Fin κ.nnestables) : E[Δ ++ (E.get η).block.inputTele ls qs i] ⊢ ok :=
      (hB.inputTele i hqs).appendCtxWF hΔ
    have hσ' i := hB.liftInput i hqs hσ
    let d ← decideAndM (Fin.decideForallM (k := κ.nnestables) fun i =>
      Cache.withInputs τ (hB.inputTele i hp') <| checkChoice hE (τ.liftN (hB.inputTele i hp'))
        (F.subst (Subst.wkN (κ.arity i))) (σ.liftN (κ.arity i))
        (hΔ' i) (hσ' i) (Inductive.params_lift he)
        hP.wkN (Defeq.motives_wkN hm)
        (args i) (es i) (match hd with | .nested _ ha _ _ => ha i)) fun he' =>
      have hargs' (i : Fin κ.nnestables) :
          PredicateEq E (Γ ++ (E.get η).block.inputTele us params i)
            ((E.get η).block.inputLevels i){us}
            (xs i) (xs i) := by
        match hd with
        | .nested _ hargs hlevels _ =>
          have ⟨hi, _⟩ := (hargs i).interpret (he' i)
            hE rfl (hΔ' i) ((hB.inputTele i hp').appendCtxWF τ.ok)
            (Inductive.params_lift he) (Inductive.params_lift he) rfl rfl
            hP.wkN.params hP.wkN.inputs rfl (Defeq.motives_wkN hm)
            (hσ' i)
          rw [hlevels i, Level.inst_inst] at hi
          exact hi
      checkBlock hE τ η us params xs b ⟨hp', hargs'⟩
    return @decidable_of_decidable_of_iff _ _ d
      ⟨fun ⟨he', hr, hm', hq, hc⟩ => .nested he' hr hm' hc hq, fun h => by
        cases h with
        | nested he' hr hm hc hq => exact ⟨he', hr, hm, hq, hc⟩⟩

@[nospecialize] def checkBlock (hE : E ⊢ ok) {trial : Bool} {n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    (τ : TypedSubst E Γ m)
    {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Subst ζ ℓ ι.nparams n) (xs : (i : Fin ι.nnestables) → Lifting ζ ℓ (n + ι.arity i)) :
    (b : BlockElim ζ ℓ m ι) →
    let F := Eliminator.ofLiftings η ls ps xs (b.subst τ.subst)
    PredicatesWF E Γ F →
    CheckM ω trial E Γ τ.subst (Decidable (
      (E.get F.args.head).block.RecAllowed E F.level ∧
      (∀ t, E[Γ] ⊢ F.motive t : F.motiveType t E) ∧
      (∀ t c j,
        E[Γ ++ ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels
          F.args.params] ⊢
        [F.subst (Subst.wkN _); F.args.posField E t c j] F.choices t c j ≡
        [F.subst (Subst.wkN _); F.args.posField E t c j] F.choices t c j) ∧
      ∀ t c, E[Γ] ⊢ F.minor t c : F.caseFnType E t c))
  | ⟨u, ms, cs, qs⟩ => fun hP => do
    let inst := (← get).inst
    let F := Eliminator.ofLiftings η ls ps xs (inst.block ⟨u, ms, cs, qs⟩)
    have hB := (hE.entryWF η).block
    decideAndM (pure inferInstance) fun _ =>
    decideAndM (Fin.decideForallM fun t =>
      expectType hE τ.ok _ (hB.motiveType τ.ok hP.params fun i => (hP.inputs i).type)
        (inferSubst hE τ (ms t))) fun hm =>
    decideAndM (Fin.decideForallM fun t => Fin.decideForallM fun c =>
      let C := (E.get η).block.ctors t c
      Fin.decideForallM fun j =>
        Cache.withInputs τ ((hB.ctors t c).ordinaryFieldTele hP.params) <|
          checkChoice hE (τ.liftN ((hB.ctors t c).ordinaryFieldTele hP.params))
            (F.subst (Subst.wkN _)) (F.args.params.liftN _) ((hB.ctors t c).ordinaryCtx hB)
            ((hB.ctors t c).boundOrdinarySubstWF hP.params)
            (by simp)
            hP.wkN (Defeq.motives_wkN hm)
            (C.positive j) (qs t c j) ((hB.ctors t c).positive j)) fun hq =>
    Fin.decideForallM fun t => Fin.decideForallM fun c =>
      expectType hE τ.ok (F.caseFnType E t c) (Eliminator.caseFnType_congr hE τ.ok t c
        rfl rfl hP.params hP.inputs rfl hm (hq t c)).left (inferSubst hE τ (cs t c))

end

def inferM (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    CheckM ω false E Γ Subst.id (Synthesis E Γ e) := by
  simpa [TypedSubst.id, TypedSubst.pack] using inferSubst (ω := ω) (trial := false) hE (.id hΓ) e

def infer (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    DecidableExists fun t => E[Γ] ⊢ e : t :=
  (Cache.run fun _ => inferM hE hΓ e).result.bind (fun h => ⟨.term _, h⟩) fun r h =>
    .isTrue r.type h

def checkIsTypeM (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    CheckM ω false E Γ Subst.id (DecidableExists fun u => E[Γ] ⊢ t : .sort u) :=
  inferM hE hΓ t >>= expectSort hE hΓ

def checkAgainstM (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    CheckM ω false E Γ Subst.id (Decidable (E[Γ] ⊢ e : t)) :=
  expectType hE hΓ t ht (inferM hE hΓ e)

def checkIsType (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) :
    DecidableExists fun u => E[Γ] ⊢ t : .sort u :=
  Cache.run fun _ => checkIsTypeM hE hΓ t

def checkAgainst (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    Decidable (E[Γ] ⊢ e : t) :=
  Cache.run fun _ => checkAgainstM hE hΓ e t ht

def checkValuePair (hE : E ⊢ ok) {n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    (τ : TypedSubst E Γ m) (e t : Expr ζ ℓ m) :
    CheckM ω false E Γ τ.subst (DecidableExists fun u =>
      E[Γ] ⊢ t.subst τ.subst : .sort u ∧ E[Γ] ⊢ e.subst τ.subst : t.subst τ.subst) := do
  let r ← inferSubst hE τ t
  DecidableExists.bindM (expectSort hE τ.ok r) (fun h => ⟨_, h.1⟩) fun u ht => do
    match ← expectType hE τ.ok r.expr ⟨u, ht⟩ (inferSubst hE τ e) with
    | .isFalse hn => return .isFalse fun ⟨_, h⟩ => hn h.2
    | .isTrue he => return .isTrue u ⟨ht, he⟩

def checkValueSubst (hE : E ⊢ ok) {n m : Nat} {Γ : Ctx ζ ℓ 0 n}
    (τ : TypedSubst E Γ m) : (e t : Expr ζ ℓ m) →
    CheckM ω false E Γ τ.subst (DecidableExists fun u =>
      E[Γ] ⊢ t.subst τ.subst : .sort u ∧ E[Γ] ⊢ e.subst τ.subst : t.subst τ.subst)
  | .lam A b, .forallE C B => do
    if let some ⟨h⟩ := same A C 513 then
      let r ← inferSubst hE τ A
      return ← DecidableExists.bindM (expectSort hE τ.ok r)
        (fun h => h.2.lam_inv.elim fun _ h => h.1) fun u hA =>
        let τ' := Cache.lift τ (A := r.expr) ⟨u, hA⟩
        DecidableExists.bindM (Cache.withTele (Δ := .snoc .nil r.expr)
          (checkValueSubst hE τ' b B)) (fun hh => by
            subst C
            have ⟨v, hB⟩ := hh.1.forallE_inv.2
            have ⟨_, _, hb, hty⟩ := hh.2.lam_inv
            exact ⟨v, hB, (hty.forallE_inj hE τ.ok).2.1.symm.conv hb⟩) fun v hv =>
          pure (.isTrue (.imax u v) (by
            subst C
            exact ⟨.forallEDF hA hv.1 hv.1, .lamDF hA hv.1 hv.1 hv.2 hv.2⟩))
    checkValuePair hE τ (.lam A b) (.forallE C B)
  | e, t => checkValuePair hE τ e t

def checkValue (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (e t : Expr ζ ℓ n)
    (hints : PArray Export.Hints := ∅) :
    DecidableExists fun u => E[Γ] ⊢ t : .sort u ∧ E[Γ] ⊢ e : t :=
  Cache.run (E := E) (Γ := Γ) (hints := hints) fun ω => by
    simpa [TypedSubst.id, TypedSubst.pack] using
      checkValueSubst (ω := ω) hE (.id hΓ) e t

def decideDefeq (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (e₁ e₂ t : Expr ζ ℓ n) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  Cache.run fun _ => do
    match ← checkIsTypeM hE hΓ t with
    | .isFalse hn => return .isFalse fun h => hn h.regular
    | .isTrue u ht =>
      match ← checkAgainstM hE hΓ e₁ t ⟨u, ht⟩ with
      | .isFalse hn => return .isFalse fun h => hn h.left
      | .isTrue h₁ =>
        match ← checkAgainstM hE hΓ e₂ t ⟨u, ht⟩ with
        | .isFalse hn => return .isFalse fun h => hn h.right
        | .isTrue h₂ => Cache.convert (isDefEq hE hΓ t e₁ e₂ h₁ h₂)

end Metalean.Checker.SafeFast
