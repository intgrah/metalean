/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Intrinsic.Conversion
public import Metalean.Checker.Export.Basic
public import Metalean.Checker.Shared.Cache
public import Metalean.Checker.Shared.Shape
public import Metalean.Checker.Shared.Normalise
public import Metalean.Checker.Shared.TypedSubst
public import Metalean.Control.Decidable

import Metalean.Meta.IfRfl
import Metalean.Strengthening.Basic

@[expose] public section

namespace Metalean.Checker.SafeFast

open Shared Normalisation Acceleration
open scoped Shared.Cache

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ω : Type}

abbrev Reduct (E : Env ζ) (x : Expr ζ ℓ n) := {y // Step E x y}

structure UnitLike (E : Env ζ) (A : Expr ζ ℓ n) : Prop where
  eq : ∀ x y, EqualAt E x y A

structure ProofTerm (E : Env ζ) (x : Expr ζ ℓ n) : Prop where
  prop : ∀ {Γ : Ctx ζ ℓ 0 n} {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ t : .prop

abbrev ExprTable (ζ : Sigs) (ℓ : Nat) (β : ∀ {n}, Expr ζ ℓ n → Type) :=
  Cache.Table (fun p : Σ n, Expr ζ ℓ n => β p.2)

abbrev Comparison (E : Env ζ) (x y : Expr ζ ℓ n) :=
  Nat × Option (PLift (Convertible E x y))

abbrev ComparisonEntry (E : Env ζ) (ℓ : Nat) :=
  Σ p : Σ n, Expr ζ ℓ n × Expr ζ ℓ n, Comparison E p.2.1 p.2.2

structure Expansion (E : Env ζ) (x : Expr ζ ℓ 0) where
  body : Thunk (Expr ζ ℓ 0)
  delta : ∀ {n}, E ⊢ x.wkClosed (n := n) ⤳ body.get.wkClosed

structure Memo (E : Env ζ) (ℓ : Nat) where
  hints : PArray Export.Hints := ∅
  dataTrial : Bool := false
  depth : Nat := 512
  definitions : Cache.Table (fun x : Expr ζ ℓ 0 => Expansion E x) := ∅
  steps : ExprTable ζ ℓ (Reduct E) := ∅
  core : ExprTable ζ ℓ (fun x => Option (Reduct E x)) := ∅
  cheapCore : ExprTable ζ ℓ (fun x => Option (Reduct E x)) := ∅
  heads : ExprTable ζ ℓ (Reduct E) := ∅
  constructors : ExprTable ζ ℓ (fun x => Option (Reduct E x)) := ∅
  types : ExprTable ζ ℓ (fun x => Option {A // Known E x A}) := ∅
  proofs : Cache.Table (fun x : Expr ζ ℓ 0 =>
    Option (PLift (∀ {m}, ProofTerm E (x.wkClosed (n := m))))) := ∅
  units : ExprTable ζ ℓ (fun A => Option (PLift (UnitLike E A))) := ∅
  equal : Std.HashMap UInt64 (ComparisonEntry E ℓ) := ∅

abbrev ConvM (ω : Type) (E : Env ζ) (ℓ : Nat) := StateRefT (Memo E ℓ) (ST ω)

variable [Shortcuts E]

def dataKey {n : Nat} (fuel : Nat) (x : @& Expr ζ ℓ n) : UInt64 :=
  match fuel, x with
  | k + 1, .ctor (ι := ι) _ s c _ _ _ fs rs =>
    let ar := ι.ctors s c
    let rest := k / (ar.nfields + ar.nposFields)
    let h := Fin.foldl ar.nfields (fun h i => mixHash h (dataKey rest (fs i))) (hash x)
    Fin.foldl ar.nposFields (fun h i => mixHash h (dataKey rest (rs i))) h
  | k + 1, .app f a => mixHash (dataKey (k / 2) f) (dataKey (k / 2) a)
  | k + 1, .proj i x => mixHash (hash i) (dataKey k x)
  | k + 1, .lam _ b => mixHash 12 (dataKey k b)
  | k + 1, .recr _ _ _ _ _ _ _ _ _ _ a => mixHash (hash x) (dataKey k a)
  | _, _ => hash x

@[specialize] def spineKey (key : Expr ζ ℓ n → UInt64) (seed : UInt64)
    (e : @& Expr ζ ℓ n) : UInt64 :=
  match e with
  | .app f a => mixHash (spineKey key seed f) (key a)
  | .proj i x => mixHash (hash i) (spineKey key seed x)
  | .recr _ _ _ _ _ _ _ _ _ _ x => mixHash (mixHash seed (hash e)) (key x)
  | x => mixHash seed (key x)

@[inline] def keyOf (x : Expr ζ ℓ n) := spineKey hash (hash n) x

def majorKey (x : Expr ζ ℓ n) := spineKey (dataKey 64) (hash n) x

def termArgument (a : @& Expr ζ ℓ n) : UInt64 :=
  if a matches .ctor .. then dataKey 32 a else hash a

@[inline] def hashArgs {k : Nat} {scope : Fin k → Nat} (seed : UInt64)
    (xs : ∀ i, Expr ζ ℓ (scope i)) : UInt64 :=
  Fin.foldl k (fun h i => mixHash h (spineKey termArgument 0 (xs i))) seed

def termKey (e : @& Expr ζ ℓ n) : UInt64 :=
  match e with
  | .ind _ _ _ ps as is => hashArgs (hashArgs (hashArgs (hash e) ps) as) is
  | .ctor _ _ _ _ ps as fs rs => hashArgs (hashArgs (hashArgs (hashArgs (hash e) ps) as) fs) rs
  | _ => spineKey termArgument 0 e

def compact : (x : @& Expr ζ ℓ n) → Bool
  | .app f a => compact f && compact a
  | .proj _ x => compact x
  | .const .. | .var .. | .sort .. => true
  | .ind (ι := ι) _ s .. =>
    ι.nparams == 0 && ι.nnestables == 0 && ι.nindices s == 0
  | .ctor (ι := ι) _ s c .. =>
    ι.nparams == 0 && ι.nnestables == 0 &&
      (ι.ctors s c).nfields == 0 && (ι.ctors s c).nposFields == 0
  | _ => false

@[inline] def probeArgs {k : Nat} (left : Nat) (f : Nat → Fin k → Nat) :=
  Fin.foldl k (fun rest i => if rest == 0 then 0 else f rest i) left

inductive Probe where
  | speculative
  | term

def probeFuel (mode : Probe) {n : Nat} (fuel : Nat) : (x : @& Expr ζ ℓ n) → Nat
  | .app f a =>
    if fuel == 0 then 0 else probeFuel mode (probeFuel mode (fuel - 1) f) a
  | .lam A b | .forallE A b =>
    if (mode matches .speculative) || fuel == 0 then 0
    else probeFuel mode (probeFuel mode (fuel - 1) A) b
  | .letE A a b =>
    if (mode matches .speculative) || fuel == 0 then 0
    else probeFuel mode (probeFuel mode (probeFuel mode (fuel - 1) A) a) b
  | .proj _ x => if fuel == 0 then 0 else probeFuel mode (fuel - 1) x
  | .ind _ _ _ ps as is =>
    let left := probeArgs (fuel - 1) fun r i => probeFuel mode r (ps i)
    let left := probeArgs left fun r i => probeFuel mode r (as i)
    probeArgs left fun r i => probeFuel mode r (is i)
  | .ctor _ _ _ _ ps as fs rs =>
    if mode matches .speculative then 0 else
      let left := probeArgs (fuel - 1) fun r i => probeFuel mode r (ps i)
      let left := probeArgs left fun r i => probeFuel mode r (as i)
      let left := probeArgs left fun r i => probeFuel mode r (fs i)
      probeArgs left fun r i => probeFuel mode r (rs i)
  | .var .. | .sort .. | .const .. => fuel - 1
  | _ => 0

def cacheable (x : Expr ζ ℓ n) := compact x || probeFuel .term 513 x != 0

@[inline] def lookupStep {β : (Σ n, Expr ζ ℓ n) → Type}
    (table : Cache.Table β) (key : UInt64) (x : Expr ζ ℓ n) : Option (β ⟨n, x⟩) := do
  let ⟨⟨m, a⟩, r⟩ ← table.get? key
  let ⟨rfl⟩ ← guardProof (n = m)
  let ⟨rfl⟩ ← same x a 513
  return r

omit [Shortcuts E] in
theorem readConvertible_iff {m : Nat} {a b : Expr ζ ℓ m} (hE : E ⊢ ok) (h : m ≤ n) :
    Convertible E (Slot.read h a) (Slot.read h b) ↔ Convertible E a b := by
  induction h with
  | refl => simp [Slot.read]
  | @step p hp ih =>
    rw [Slot.read_wkN hp a 1, Slot.read_wkN hp b 1, ← ih]
    constructor
    · intro he
      constructor
      intro Γ t₁ t₂ hΓ ha hb
      have hΔ := hΓ.snoc (A := .prop) ⟨_, .sortDF⟩
      exact Defeq.strengthen hE hΔ (he.eq hΔ (ha.wk _) (hb.wk _))
    · intro he
      constructor
      intro Γ t₁ t₂ hΓ ha hb
      cases hΓ with
      | @snoc _ _ A hΔ hA =>
        have hΓ := hΔ.snoc hA
        have ⟨_, ha'⟩ := Defeq.infer_wkN (Ξ := .snoc .nil A) hE hΔ hΓ ha
        have ⟨_, hb'⟩ := Defeq.infer_wkN (Ξ := .snoc .nil A) hE hΔ hΓ hb
        have he := (he.eq hΔ ha' hb').wk A
        exact (Defeq.uniqTy hE hΓ he.left ha).conv he

def comparisonBudget : UInt32 := 4097

def lookupPair (hE : E ⊢ ok) (fuel : Nat) (entry : Option (ComparisonEntry E ℓ))
    (x y : Expr ζ ℓ n) : Option (Comparison E x y) := do
  let ⟨⟨m, a, b⟩, depth, r⟩ ← entry
  if r.isNone then guard (m == n && depth ≥ fuel)
  if h : m ≤ n then
    let budget := if r.isNone then Cache.unlimited else comparisonBudget
    let ⟨ha⟩ ← Slot.sameRead h a x budget
    let ⟨hb⟩ ← Slot.sameRead h b y budget
    return (depth, r.map fun ⟨hr⟩ => ⟨ha ▸ hb ▸ (readConvertible_iff hE h).mpr hr⟩)
  else
    have hn := Nat.le_of_not_ge h
    let ⟨hx⟩ ← Slot.sameRead hn x a comparisonBudget
    let ⟨hy⟩ ← Slot.sameRead hn y b comparisonBudget
    return (depth, r.map fun ⟨hr⟩ => ⟨(readConvertible_iff hE hn).mp (hx.symm ▸ hy.symm ▸ hr)⟩)

def Comparison.symm {x y : Expr ζ ℓ n} (hE : E ⊢ ok) (r : Comparison E x y) :
    Comparison E y x :=
  (r.1, r.2.map fun ⟨h⟩ => ⟨h.symm hE⟩)

def definitionLevels : Expr ζ ℓ n → Option Nat
  | .app f _ => definitionLevels f
  | .const (kind := .def) (nlevels := k) .. => some k
  | _ => none

def expand (E : Env ζ) {k : Nat} (η : Head ζ (.const .def k)) (ls : Fin k → Level ℓ) :
    Expansion E (.const η ls) where
  body := ⟨fun _ =>
    let d := E.find η
    Source.apply (.constant d.pre ls) Subst.id d.entry.defValue⟩
  delta := by
    intro n
    simp only [Thunk.get, Expr.wkClosed_const, Source.apply, Source.instantiate, Expr.subst_id,
      ← Entry.defValue_map]
    exact .delta

def unfoldSpine (hE : E ⊢ ok) (args : List (Expr ζ ℓ n)) :
    (x : Expr ζ ℓ n) → ConvM ω E ℓ (Option (Reduct E (x.appList args)))
  | .app f a => unfoldSpine hE (a :: args) f
  | .const (kind := .def) η ls => do
    let key := hash η.position
    let x : Expr ζ ℓ 0 := .const η ls
    if let some ⟨a, r⟩ := (← get).definitions.get? key then
      if let some ⟨h⟩ := same a x then
        let r : Expansion E x := h ▸ r
        let ⟨y, hr⟩ := consume E (n := n) .localType Fin.elim0 r.body.get args
        return some ⟨y, by
          have hd := r.delta (n := n)
          simp only [x, Expr.wkClosed_const] at hd
          rw [Source.apply, Source.instantiate, Expr.subst_closed] at hr
          exact .red hE ((spineRed E args (.single hd)).trans hr)⟩
    modify fun s => { s with definitions := s.definitions.insert key ⟨x, expand E η ls⟩ }
    return (spineStep E args (.const η ls)).map fun ⟨y, r⟩ => ⟨y, .red hE r⟩
  | _ => pure none

abbrev TryM (ω : Type) (E : Env ζ) (ℓ : Nat) := OptionT (ConvM ω E ℓ)

abbrev Compute (ω : Type) (E : Env ζ) (ℓ n : Nat) :=
  Normalize (TryM ω E ℓ) E ℓ n

def reduceHead (hE : E ⊢ ok) (normalize : Compute ω E ℓ n) (x : Expr ζ ℓ n) :
    ConvM ω E ℓ (Option (Reduct E x)) := do
  let op := Shortcuts.reduce (E := E) normalize
  if let some k := definitionLevels x then
    if let some r ← (op x).run then return some r
    if k > 0 then return ← unfoldSpine hE [] x
  else if let some r ← (Shared.reduce hE op x).run then return some r
  return (headStep E x).map fun ⟨y, r⟩ => ⟨y, .red hE r⟩

def step? (hE : E ⊢ ok) (normalize : Compute ω E ℓ n) (x : Expr ζ ℓ n) :
    ConvM ω E ℓ (Option (Reduct E x)) := do
  if !compact x && ((definitionLevels x).isNone || probeFuel .speculative 128 x == 0) then
    return ← reduceHead hE normalize x
  let key := keyOf x
  if let some r := lookupStep (← get).steps key x then return some r
  let some r ← reduceHead hE normalize x | return none
  modify fun s => { s with steps := s.steps.insert key ⟨⟨n, x⟩, r⟩ }
  return some r

omit [Shortcuts E] in
theorem stepSpine (hE : E ⊢ ok) (args : List (Expr ζ ℓ n)) {x y : Expr ζ ℓ n}
    (h : Step E x y) : Step E (x.appList args) (y.appList args) := by
  induction args generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (h.frame hE (.app a))

open scoped Shared.Redex in
def singletonStep (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ)) : Compute ω E ℓ n
  | .recr (ι := ι) η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x =>
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    Redex.select (SingletonCase E η (s := s)) (fun c hs => do
      let ⟨hz⟩ ← guardProof ((E.get η).block.level{ls} = .zero)
      let fs : Subst ζ ℓ (ι.ctors s c).nfields n := hs.fields.elim
      let rs : Subst ζ ℓ (ι.ctors s c).nposFields n := hs.positive.elim
      let ⟨he⟩ ← cmp (F.args.ind s is) (F.args.ind s (F.targetIndices E s c fs))
      return ⟨F.iotaRhs E s c fs rs, by
        constructor
        intro Γ t hΓ ht
        have ⟨hp, ha, _, _, _, _, _, _, hi, hx⟩ := Defeq.recr_typed (F := F) hE hΓ ht
        have hc := Defeq.ctor_congr (a₁ := F.args) (a₂ := F.args) (s := s) (c := c)
          (fds₁ := fs) (fds₂ := fs) (posFds₁ := rs) (posFds₂ := rs)
          hE (.id hΓ) ⟨rfl, rfl, hp, ha⟩ hs.fields.elim hs.positive.elim
        have hd := Defeq.indDF (a₁ := F.args) (a₂ := F.args) (s := s) (is₁ := is) (is₂ := is)
          rfl rfl hp ha hi
        have h := he.eq hΓ hd hc.regular.choose_spec
        exact Normalisation.iota (F := F) hE hΓ ht
          (.proofIrrel (by simpa [F, hz, Expr.prop] using hd) hx (.defeqDF h.symm hc))⟩) failure
  | _ => failure

def projection : Expr ζ ℓ n → Bool
  | .app f _ => projection f
  | .proj .. => true
  | _ => false

inductive Spine (ζ : Sigs) (ℓ n : Nat) where
  | done
  | app (a : Thunk (Expr ζ ℓ n)) (rest : Spine ζ ℓ n)
  | proj (i : Nat) (rest : Spine ζ ℓ n)

def Spine.plug (x : Expr ζ ℓ n) : Spine ζ ℓ n → Expr ζ ℓ n
  | .done => x
  | .app a rest => rest.plug (.app x a.get)
  | .proj i rest => rest.plug (.proj i x)

omit [Shortcuts E] in
theorem Spine.red (sp : Spine ζ ℓ n) {x y : Expr ζ ℓ n} (h : E ⊢ x ⤳* y) :
    E ⊢ sp.plug x ⤳* sp.plug y := by
  induction sp generalizing x y with
  | done => exact h
  | app a _ ih => exact ih (WHRedS.frame (.app a.get) h)
  | proj i _ ih => exact ih (WHRedS.frame (.proj i) h)

def enterBody {ζ₀ : Sigs} {ℓ₀ m : Nat} (E : Env ζ)
    (s : Source ζ ℓ ζ₀ ℓ₀) (σ : Subst ζ ℓ m n) :
    Nat → (e : Expr ζ₀ ℓ₀ m) → (sp : Spine ζ ℓ n) → {y // E ⊢ sp.plug (s.apply σ e) ⤳* y}
  | 0, _, _ => ⟨_, .refl⟩
  | k + 1, .app f a, sp =>
    let ⟨y, h⟩ := enterBody E s σ k f (.app ⟨fun _ => s.apply σ a⟩ sp)
    ⟨y, by cases s <;> exact h⟩
  | k + 1, .proj i x, sp =>
    let ⟨y, h⟩ := enterBody E s σ k x (.proj i sp)
    ⟨y, by cases s <;> exact h⟩
  | k + 1, .lam _ b, .app a sp =>
    let ⟨τ, ht⟩ := Source.extend σ a
    let ⟨y, h⟩ := enterBody E s τ k b sp
    ⟨y, by
      rw [ht, Source.apply, ← Expr.inst_subst_lift] at h
      cases s <;> exact (sp.red (.single .beta)).trans h⟩
  | k + 1, .letE _ a b, sp =>
    let ⟨τ, ht⟩ := Source.extend σ ⟨fun _ => s.apply σ a⟩
    let ⟨y, h⟩ := enterBody E s τ k b sp
    ⟨y, by
      rw [ht, Source.apply, ← Expr.inst_subst_lift] at h
      cases s <;> exact (sp.red (.single .zeta)).trans h⟩
  | k + 1, .ctor (ι := ι) _ t c _ _ _ fs rs, .proj i sp =>
    match h : (ι.ctors t c).field? i with
    | some f =>
      let ⟨y, hy⟩ := enterBody E s σ k (Sum.elim fs rs f) sp
      ⟨y, by
        obtain rfl := CtorSig.index_of_field? h
        cases f <;> cases s <;> exact (sp.red (.single .proj)).trans hy⟩
    | none => ⟨_, .refl⟩
  | k + 1, .const (kind := .def) (nlevels := l) η us, sp =>
    if l == 0 then ⟨_, .refl⟩ else
      let d := E.find (s.head η)
      let ⟨ls, hl⟩ := s.levelArgs us
      let ⟨y, h⟩ := enterBody E (.constant d.pre ls) Fin.elim0 k d.entry.defValue sp
      ⟨y, by
        simp only [Source.apply, Source.instantiate, Expr.subst_closed,
          ← Entry.defValue_map, hl] at h
        cases s <;> exact (sp.red (.single .delta)).trans h⟩
  | _, _, _ => ⟨_, .refl⟩
termination_by structural k _ _ => k

def projectionBody {n : Nat} : Expr ζ ℓ n → Bool
  | .lam _ b => projectionBody b
  | .proj _ (.var _) => true
  | _ => false

def enterSpine (E : Env ζ) (sp : Spine ζ ℓ n) (x : Expr ζ ℓ n)
    (onlyProjection := false) : Option {y // E ⊢ sp.plug x ⤳* y} :=
  match x with
  | .app f a => enterSpine E (.app (Thunk.pure a) sp) f onlyProjection
  | .proj i x => enterSpine E (.proj i sp) x onlyProjection
  | .const (kind := .def) (nlevels := l) η ls => do
    guard (l != 0)
    let d := E.find η
    guard (!onlyProjection || projectionBody d.entry.defValue)
    let ⟨y, h⟩ := enterBody E (.constant d.pre ls) Fin.elim0 128 d.entry.defValue sp
    return ⟨y, by
      simp only [Source.apply, Source.instantiate, Expr.subst_closed, ← Entry.defValue_map] at h
      exact (sp.red (.single .delta)).trans h⟩
  | _ => none

inductive Demand where
  | cheap
  | full
  | operand

def majorForm (x : Expr ζ ℓ n) : Bool :=
  x matches .ctor .. | .quotMk .. | .lam ..

def reduceCore (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (force : Demand → Compute ω E ℓ n) (cheap : Bool) (args : List (Expr ζ ℓ n)) :
    (x : Expr ζ ℓ n) → TryM ω E ℓ (Reduct E (x.appList args))
  | .app f a => reduceCore hE cmp force cheap (a :: args) f
  | .proj i x => do
    let ⟨y, h⟩ ← force (if cheap then .cheap else .full) x
    let ⟨z, r⟩ ← (projStep E i y).getM
    let hp := stepSpine hE args (h.frame hE (.proj i))
    let hz := hp.trans (.red hE (spineRed E args (.single r)))
    match he : z with
    | .lam A b =>
      let some ⟨w, hw⟩ := betaStep E A b args | return ⟨_, hz⟩
      return ⟨w, hz.trans (.red hE (he ▸ hw))⟩
    | _ => return ⟨_, hz⟩
  | .quotLift η u v A r B f g x => do
    let ⟨y, h⟩ ← force .full x
    let ⟨_, hz⟩ ← (quotIotaStep E η u v A r B f g y).getM
    let hp := stepSpine hE args (h.frame hE (.quotLift η u v A r B f g))
    return ⟨_, hp.trans (.red hE (spineRed E args (.single hz)))⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x => do
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    let e := F.apply s is x
    if let some ⟨_, h⟩ ← OptionT.lift (singletonStep hE cmp e).run then
      return ⟨_, stepSpine hE args h⟩
    if let some ⟨y, h⟩ ← OptionT.lift (force .full x).run then
      let ⟨z, r⟩ ← (iotaStep E F s is args y (exactProofParams := false)).getM
      return ⟨z, (stepSpine hE args (h.frame hE (.recr F s is))).trans (.red hE r)⟩
    let ⟨_, h⟩ ← (Shared.reduce hE (fun _ => none) e).getM
    return ⟨_, stepSpine hE args h⟩
  | x => do
    guard (x matches .lam .. | .letE ..)
    let ⟨y, h⟩ ← (spineStep E args x).getM
    return ⟨y, .red hE h⟩

def forceMajor (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Nat → Bool → Demand → Compute ω E ℓ n
  | 0 => fun _ _ _ => failure
  | k + 1 => fun cache demand x => do
    if majorForm x then return ⟨x, .refl⟩
    let cheap := demand matches .cheap
    let delta := (definitionLevels x).isSome
    guard (!cheap || !delta)
    let key := if cache && cacheable x then some (majorKey x) else none
    if let some k := key then
      if let some r := lookupStep (← get).constructors k x then return ← r.getM
    let compute : TryM ω E ℓ (Reduct E x) := do
      let ⟨y, h⟩ ←
        match if cheap || (compact x && !projection x) then none else enterSpine E .done x with
        | some ⟨y, h⟩ => pure (⟨y, .red hE h⟩ : Reduct E x)
        | none =>
          if delta then OptionT.mk (step? hE (forceMajor hE cmp k true .operand) x)
          else reduceCore hE cmp (forceMajor hE cmp k true) cheap [] x
      let levels := definitionLevels y
      if (demand matches .operand) && levels == some 0 then return ⟨y, h⟩
      let ⟨z, r⟩ ← forceMajor hE cmp k (levels.isSome && compact y) demand y
      return (⟨z, h.trans r⟩ : Reduct E x)
    let r : Option (Reduct E x) ← OptionT.lift compute.run
    if let some k := key then
      let store : Bool := match demand with
        | .full => true
        | .cheap => r.isSome && compact x
        | .operand => r.any fun (a : Reduct E x) => majorForm a.val
      if store then
        modify fun s => { s with constructors := s.constructors.insert k ⟨⟨n, x⟩, r⟩ }
    r.getM

def operand (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ)) : Compute ω E ℓ n :=
  forceMajor hE cmp 512 true .operand

def coreRedex : Expr ζ ℓ n → Bool
  | .app f _ => coreRedex f
  | .lam .. | .letE .. | .proj .. | .recr .. | .quotLift .. => true
  | _ => false

def coreStep (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (x : Expr ζ ℓ n) (cheap : Bool := true) : ConvM ω E ℓ (Option (Reduct E x)) :=
  go 512 true x
where
  go : Nat → Bool → (x : Expr ζ ℓ n) → ConvM ω E ℓ (Option (Reduct E x))
    | 0 => fun _ _ => pure none
    | k + 1 => fun cache x => do
      if !coreRedex x || (x matches .lam ..) then return none
      let key := keyOf x
      let memo ← get
      if let some r := lookupStep (if cheap then memo.cheapCore else memo.core) key x then return r
      let step ← (reduceCore hE cmp (forceMajor hE cmp 512 true) cheap [] x).run
      let result : Option (Reduct E x) ← match step with
        | none => pure none
        | some ⟨y, h⟩ => do
          match ← go k (x matches .proj ..) y with
          | none => pure (some ⟨y, h⟩)
          | some ⟨z, r⟩ => pure (some ⟨z, h.trans r⟩)
      if cache && (if cheap then compact x else cacheable x) then
        modify fun s =>
          if cheap then { s with cheapCore := s.cheapCore.insert key ⟨⟨n, x⟩, result⟩ }
          else { s with core := s.core.insert key ⟨⟨n, x⟩, result⟩ }
      return result

def localType (hE : E ⊢ ok) {n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    (x : Expr ζ ℓ n) → Option {A // ∀ {t}, E[Γ] ⊢ ok → E[Γ] ⊢ x : t → E[Γ] ⊢ x : A}
  | .var i => some ⟨Γ.get i, fun hΓ _ => hΓ.var i⟩
  | .app f a => do
    let ⟨.forallE A B, h⟩ ← localType hE Γ f | none
    return ⟨Source.localType.apply (Subst.id.extend a) B, by
      intro t hΓ ht
      have ⟨_, _, hf, ha, _⟩ := ht.app_inv
      have he := h hΓ hf
      exact he.app (((Defeq.uniqTy hE hΓ hf he).forallE_inj hE hΓ).1.conv ha)⟩
  | .forallE A B => do
    let ⟨T, h⟩ ← localType hE (Γ.snoc A) B
    let ⟨rfl⟩ ← guardProof (T = .prop)
    return ⟨.prop, by
      intro t hΓ ht
      have ⟨u, _, ha, hb, _⟩ := ht.forallE_ty_inv
      have hp := h (hΓ.snoc ⟨u, ha⟩) hb
      simpa [Expr.prop, Level.imax_zero] using Defeq.forallEDF ha hp hp⟩
  | x => do
    let ⟨A, h⟩ ← knownType hE x
    return ⟨A, h.typed⟩

def proofType (hE : E ⊢ ok) {n : Nat} : (x : Expr ζ ℓ n) → TryM ω E ℓ (PLift (ProofTerm E x))
  | .lam _ b => do
    let ⟨h⟩ ← proofType hE b
    return ⟨⟨by
      intro Γ t hΓ ht
      have ⟨_, ha, hb, he⟩ := ht.lam_inv
      have hp := h.prop (hΓ.snoc ha) hb
      exact (he.symm.sortEq hE hΓ (by
        simpa [Expr.prop, Level.imax_zero] using Defeq.forallEDF ha.choose_spec hp hp)).right⟩⟩
  | .const η ls => do
    let x : Expr ζ ℓ 0 := .const η ls
    let key := hash η.position
    if let some ⟨y, r⟩ := (← get).proofs.get? key then
      if let some ⟨h⟩ := same y x then
        let ⟨hp⟩ ← r.getM
        return ⟨by simpa [h, x] using hp (m := n)⟩
    let r : Option (PLift (∀ {m}, ProofTerm E (x.wkClosed (n := m)))) := do
      let d := E.find η
      let ⟨T, h⟩ ← localType hE .nil (Source.apply (.constant d.pre ls) Subst.id d.entry.constType)
      let ⟨rfl⟩ ← guardProof (T = .prop)
      return ⟨by
        intro m
        rw [show x.wkClosed (n := m) = .const η ls by simp [x]]
        constructor
        intro Γ t hΓ ht
        have he : Source.apply (.constant d.pre ls) Subst.id d.entry.constType =
            (E.get η).constType{ls} := by
          rw [Source.apply, Expr.subst_id, ← constType_eq]
          rfl
        rw [he] at h
        have ⟨_, hc⟩ := (hE.entryWF η).type
        have hp : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .prop := by
          simpa! [Expr.prop] using (h .nil (hc.instLevel ls)).wkClosed (Γ := Γ)
        exact (ht.const_inv.symm.sortEq hE hΓ hp).right⟩
    modify fun s => { s with proofs := s.proofs.insert key ⟨x, r⟩ }
    let ⟨hp⟩ ← r.getM
    return ⟨by simpa [x] using hp (m := n)⟩
  | .ctor η s c ls ps as fs rs => do
    guard ((E.get η).block.level{ls} == .zero)
    let x := Expr.ctor η s c ls ps as fs rs
    let ⟨A, hk⟩ ← (knownType hE x).getM
    let ⟨hp⟩ ← (isProp hE A).getM
    return ⟨⟨by
      intro Γ t hΓ ht
      have hx := hk.typed hΓ ht
      have ha := hp.typed hΓ hx.regular.choose_spec
      exact ((Defeq.uniqTy hE hΓ hx ht).sortEq hE hΓ ha).right⟩⟩
  | .app f a => do
    let ⟨h⟩ ← proofType hE f
    return ⟨⟨by
      intro Γ t hΓ ht
      have ⟨_, _, hf, ha, he⟩ := ht.app_inv
      have ⟨u, v, _, hb, hs⟩ := (h.prop hΓ hf).forallE_ty_inv
      have hv := (Level.imax_eq_zero_iff u v).mp (hs.symm.sort_inj hE hΓ)
      subst v
      exact (he.symm.sortEq hE hΓ
        (hb.substitution (SubstEq.extend (by simpa using ha) (SubstWF.id hΓ)))).right⟩⟩
  | _ => failure

omit [Shortcuts E] in
theorem appCongr {f g a b : Expr ζ ℓ n} (hE : E ⊢ ok) (ha : ∀ A, EqualAt E a b A)
    (hf : Convertible E f g) : Convertible E (.app f a) (.app g b) := by
  constructor
  intro Γ t₁ t₂ hΓ h₁ h₂
  have ⟨_, _, hf₁, ha₁, ht⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := h₂.app_inv
  have he := hf.eq hΓ hf₁ hf₂
  have hd := ((Defeq.uniqTy hE hΓ hf₂ he.right).forallE_inj hE hΓ).1
  exact ht.symm.conv (he.app ((ha _).eq hΓ ha₁ (hd.conv ha₂)))

omit [Shortcuts E] in
theorem ProofTerm.irrel {a : Expr ζ ℓ n} (h : ProofTerm E a) (b A : Expr ζ ℓ n) :
    EqualAt E a b A :=
  ⟨fun hΓ ha hb => .proofIrrel (h.prop hΓ ha) ha hb⟩

def compareProofTerms (hE : E ⊢ ok) (a b : Expr ζ ℓ n) :
    TryM ω E ℓ (PLift (∀ A, EqualAt E a b A)) := do
  if let some ⟨h⟩ ← OptionT.lift (proofType hE a).run then return ⟨h.irrel b⟩
  let ⟨h⟩ ← proofType hE b
  return ⟨fun A => ⟨fun hΓ ha hb => ((h.irrel a A).eq hΓ hb ha).symm⟩⟩

def compareCongruent (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) :=
  congruentWith hE cmp fun a b T =>
    compareAt hE cmp a b T <|> ((fun ⟨h⟩ => ⟨h _⟩) <$> compareProofTerms hE a b)

def compareLambda (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) {n : Nat} (b : Expr ζ ℓ n) :
    (a : Expr ζ ℓ n) → TryM ω E ℓ (PLift (∀ A, EqualAt E a b A))
  | .lam A body => do
    let ⟨h⟩ ← compareLambda cmp (b.applyBound 1) body
    return ⟨fun _ => ⟨by
      intro Γ hΓ ha hb
      have ⟨_, ⟨_, hA⟩, hbody, hpi⟩ := ha.lam_inv
      have hfun := hpi.conv hb
      have ⟨_, hB⟩ := hbody.regular
      have hΔ := hΓ.snoc ⟨_, hA⟩
      have he := (h _).eq hΔ hbody (Ctx.pi_applyBound (Δ := .snoc .nil A) hΔ hfun)
      have heta := Defeq.eta hA hB (hA.wk A) (by simpa [Expr.wk] using hfun.wk A) hfun
      exact hpi.symm.conv ((Defeq.lamDF hA hB hB he he).trans heta)⟩⟩
  | a => do
    let ⟨h⟩ ← cmp a b
    return ⟨fun _ => ⟨h.eq⟩⟩

def inferKnown (hE : E ⊢ ok) (x : Expr ζ ℓ n) : TryM ω E ℓ {A // Known E x A} := do
  let key := keyOf x
  if let some r := lookupStep (← get).types key x then return ← r.getM
  let r := knownType hE x
  modify fun s => { s with types := s.types.insert key ⟨⟨n, x⟩, r⟩ }
  r.getM

def unitLike (hE : E ⊢ ok) (A : Expr ζ ℓ n) : Option (PLift (UnitLike E A)) := do
  if let some ⟨hp⟩ := isProp hE A then
    return ⟨⟨fun _ _ => ⟨fun hΓ hx hy =>
      .proofIrrel (hp.typed hΓ hx.regular.choose_spec) hx hy⟩⟩⟩
  let x : Expr ζ ℓ (n + 1) := .var (Fin.last n)
  let y : Expr ζ ℓ (n + 2) := .var (Fin.last (n + 1))
  let ⟨h⟩ ← compareEta hE (fun _ _ => none) x.wk y 8 A.wk.wk
  return ⟨⟨fun a b => ⟨by
    intro Γ hΓ ha hb
    have hΔ := hΓ.snoc ha.regular
    have hΘ := hΔ.snoc (IsType.wk A ha.regular)
    have he := h.eq hΘ ((CtxWF.varLast hΔ).wk A.wk) (CtxWF.varLast hΘ)
    have hσ : E[Γ] ⊢ (Subst.id.extend a).extend b ⊣ (Γ.snoc A).snoc A.wk :=
      SubstEq.extend (by simpa [Expr.wk_subst_extend] using hb)
        (SubstEq.extend (by simpa using ha) (SubstWF.id hΓ))
    simpa [x, y, Expr.wk_subst_extend] using he.substitution hσ⟩⟩⟩

def checkUnit (hE : E ⊢ ok) (A : Expr ζ ℓ n) : TryM ω E ℓ (PLift (UnitLike E A)) := do
  let key := keyOf A
  if let some r := lookupStep (← get).units key A then return ← r.getM
  let r := unitLike hE A
  modify fun s => { s with units := s.units.insert key ⟨⟨n, A⟩, r⟩ }
  r.getM

def compareEtaArg (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (f g a b : Expr ζ ℓ n) (r : Reduct E a) :
    TryM ω E ℓ (PLift (Convertible E f g → Convertible E (.app f a) (.app g b))) := do
  if r.val matches .lam .. then
    if let some ⟨h⟩ ← OptionT.lift (compareLambda cmp b r.val).run then
      return ⟨fun hf => (appCongr hE h hf).step (Step.app .refl r.property)⟩
    let ⟨A, hk⟩ ← inferKnown hE b
    let ⟨h⟩ ← compareEta hE cmp b a 8 A
    return ⟨fun hf => ((hf.symm hE).appArg hE hk h).symm hE⟩
  let ⟨A, hk⟩ ← (knownType hE r.val).getM
  let ⟨ha⟩ ← compareEta hE cmp r.val b 8 A
  return ⟨fun hf => (hf.appArg hE hk ha).step (Step.app .refl r.property)⟩

def lambdaArity {n : Nat} : Expr ζ ℓ n → Nat
  | .lam _ b => lambdaArity b + 1
  | _ => 0

def compareDirect (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (f g a b : Expr ζ ℓ n) :
    TryM ω E ℓ (PLift (Convertible E f g → Convertible E (.app f a) (.app g b))) := do
  if a matches .const .. | .sort .. | .var .. then
    if let some ⟨h⟩ := same a b then return ⟨fun hf => hf.app (h ▸ Convertible.refl)⟩
  if let some ⟨h⟩ ← OptionT.lift (compareProofTerms hE a b).run then
    return ⟨appCongr hE h⟩
  let ⟨ha⟩ ← cmp a b
  return ⟨fun hf => hf.app ha⟩

def compareArg (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (f g a b : Expr ζ ℓ n) :
    TryM ω E ℓ (PLift (Convertible E f g → Convertible E (.app f a) (.app g b))) := do
  if let some h ← OptionT.lift (compareDirect hE cmp f g a b).run then return h
  if let some ⟨.forallE A _, hk⟩ ← OptionT.lift (inferKnown hE f).run then
    if let some ⟨h⟩ ← OptionT.lift (checkUnit hE A).run then
      return ⟨fun hf => hf.appAt hE hk (h.eq a b)⟩
  let head := forceMajor hE (n := n) cmp 512 true .full
  match ← OptionT.lift (head a).run, ← OptionT.lift (head b).run with
  | some r, some s =>
    let i := lambdaArity r.val
    let j := lambdaArity s.val
    guard (i != j && i != 0 && j != 0)
    if i > j then return ← compareEtaArg hE cmp f g a b r
    let ⟨h⟩ ← compareEtaArg hE cmp g f b a s
    return ⟨fun hf => (h (hf.symm hE)).symm hE⟩
  | some r, none => compareEtaArg hE cmp f g a b r
  | none, some r =>
    let ⟨h⟩ ← compareEtaArg hE cmp g f b a r
    return ⟨fun hf => (h (hf.symm hE)).symm hE⟩
  | _, _ => failure

def compareSpine (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (lastFirst : Bool) :
    Compare E ℓ n (TryM ω E ℓ)
  | .app f a, .app g b => do
    if lastFirst then
      let ⟨ha⟩ ← compareArg hE cmp f g a b
      let ⟨hf⟩ ← compareSpine hE cmp true f g
      return ⟨ha hf⟩
    let ⟨hf⟩ ← compareSpine hE cmp false f g
    if let some ⟨ha⟩ ← OptionT.lift (compareArg hE cmp f g a b).run then return ⟨ha hf⟩
    compareArgument hE cmp hf a b <|>
      ((fun ⟨h⟩ => ⟨h.symm hE⟩) <$> compareArgument hE cmp (hf.symm hE) b a)
  | f, g => do
    if let some ⟨h⟩ := same f g then return ⟨h ▸ Convertible.refl⟩
    guard (!lastFirst)
    cmp f g

def compareSame : Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  let ⟨h⟩ ← (same x y).getM
  return ⟨h ▸ Convertible.refl⟩

def compareProofSpine (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ)
  | .app f a, .app g b => do
    let ⟨ha⟩ ← compareDirect hE cmp f g a b
    let ⟨hf⟩ ← compareProofSpine hE cmp f g
    return ⟨ha hf⟩
  | x, y => if x matches .lam .. then cmp x y <|> compareSame x y else compareSame x y

omit [Shortcuts E] in
theorem ofSteps (hE : E ⊢ ok) {x y u v : Expr ζ ℓ n}
    (hu : Step E x u) (hv : Step E y v) (h : Convertible E u v) : Convertible E x y :=
  ((h.symm hE).step hv).symm hE |>.step hu

def projectFunction (E : Env ζ) (x : Expr ζ ℓ n) : Option {z // E ⊢ x ⤳* z} := do
  let ⟨.proj i t, hr⟩ ← enterSpine E .done x (onlyProjection := true) | none
  if let some ⟨y, hy⟩ := projStep E i t then return ⟨y, hr.trans (.single hy)⟩
  return ⟨.proj i t, hr⟩

def compareMatching (hE : E ⊢ ok) : Nat → ∀ {m}, Compare E ℓ m (TryM ω E ℓ)
  | 0 => compareSame
  | k + 1 => fun x y => do
    if let some ⟨h⟩ := same x y 129 then return ⟨h ▸ Convertible.refl⟩
    if x matches .app .. then
      if let some ⟨u, hu⟩ := projectFunction E x then
        if let some ⟨v, hv⟩ := projectFunction E y then
          if let some ⟨h⟩ ← OptionT.lift (compareMatching hE k u v).run then
            return ⟨ofSteps hE (.red hE hu) (.red hE hv) h⟩
      return ← compareProofSpine hE (compareMatching hE k) x y
    if x matches .ind .. | .ctor .. | .lam .. | .forallE .. | .proj .. then
      return ← compareCongruent hE (compareMatching hE k) x y
    failure

def abbrevHint {n : Nat} : Nat → Expr ζ ℓ n → Export.Hints
  | k + 1, .lam _ b => abbrevHint k b
  | 0, .lam .. => .regular 0
  | _, _ => .abbrev

def hintOf (E : Env ζ) (hints : PArray Export.Hints) (arity : Nat) : Expr ζ ℓ n →
    Option Export.Hints
  | .app f _ => hintOf E hints (arity + 1) f
  | .const (kind := .def) η _ =>
    let h := hints[η.position]?.getD (.regular 0)
    if h == .abbrev then some (abbrevHint arity (E.find η).entry.defValue) else some h
  | _ => none

inductive Delta (E : Env ζ) (x y : Expr ζ ℓ n) where
  | equal (h : Convertible E x y)
  | stuck (a : Reduct E x) (b : Reduct E y)

def unfoldCore (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (x : Expr ζ ℓ n) : TryM ω E ℓ (Reduct E x) := do
  let ⟨y, h⟩ ← if x matches .const .. then OptionT.mk (unfoldSpine hE [] x)
    else OptionT.mk (step? hE (operand hE cmp) x)
  let some ⟨z, r⟩ ← OptionT.lift (coreStep hE cmp y) | return ⟨y, h⟩
  return ⟨z, h.trans r⟩

def compareReceiver (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if (x matches .ctor ..) && (y matches .ctor ..) then
    let ⟨h⟩ ← (same x y 129).getM
    return ⟨h ▸ Convertible.refl⟩
  cmp x y

def alignedApplication : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .app (.app _ f) a, .app (.app _ g) b =>
    sameDefinition f g && termKey a == termKey b
  | _, _ => false

def lazyDelta (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (projected : Bool) (x y : Expr ζ ℓ n) :
    Nat → Bool → Reduct E x → Reduct E y → TryM ω E ℓ (Delta E x y)
  | 0 => fun _ _ _ => failure
  | k + 1 => fun changed ⟨u, hu⟩ ⟨v, hv⟩ => do
    if changed && termKey u == termKey v then
      if let some ⟨h⟩ ← OptionT.lift (compareMatching hE k u v).run then
        return .equal (ofSteps hE hu hv h)
    if let some result ← OptionT.lift
        (Shortcuts.compare (E := E) (operand hE cmp) u v).run then
      match result with
      | .equal h => return .equal (ofSteps hE hu hv h)
      | .distinct _ => failure
    let next (a : Reduct E u) (b : Reduct E v) :=
      lazyDelta hE cmp projected x y k true ⟨a.val, hu.trans a.property⟩ ⟨b.val,
        hv.trans b.property⟩
    let memo ← get
    let hints := memo.hints
    match hintOf E hints 0 u, hintOf E hints 0 v with
    | some h₁, some h₂ =>
      match h₁.compare h₂ with
      | .lt => next (← unfoldCore hE cmp u) ⟨v, .refl⟩
      | .gt => next ⟨u, .refl⟩ (← unfoldCore hE cmp v)
      | .eq =>
        let congruence := match h₁ with
          | .regular _ => true
          | .abbrev => projected
          | .opaque => !memo.dataTrial && alignedApplication u v
        if congruence && (u matches .app ..) && sameDefinition u v then
          let arg : ∀ {m}, Compare E ℓ m (TryM ω E ℓ) :=
            fun {_} => if projected then compareReceiver cmp else cmp
          if let some ⟨h⟩ ← OptionT.lift (compareSpine hE arg true u v).run then
            return .equal (ofSteps hE hu hv h)
          if (← get).dataTrial then failure
        if (u matches .const ..) || (v matches .const ..) then
          if (Shortcuts.refute (E := E) u v).isSome then failure
        next (← unfoldCore hE cmp u) (← unfoldCore hE cmp v)
    | some _, none =>
      if projection v then
        if let some b ← OptionT.lift (coreStep hE cmp v false) then return ← next ⟨u, .refl⟩ b
      next (← unfoldCore hE cmp u) ⟨v, .refl⟩
    | none, some _ =>
      if projection u then
        if let some a ← OptionT.lift (coreStep hE cmp u false) then return ← next a ⟨v, .refl⟩
      next ⟨u, .refl⟩ (← unfoldCore hE cmp v)
    | none, none => return .stuck ⟨u, hu⟩ ⟨v, hv⟩

def compareProjPair (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ)
  | .proj i x, .proj j y => do
    let ⟨rfl⟩ ← guardProof (i = j)
    match ← lazyDelta hE cmp true x y 512 false ⟨x, .refl⟩ ⟨y, .refl⟩ with
    | .equal h => return ⟨h.proj hE i⟩
    | .stuck ⟨u, hu⟩ ⟨v, hv⟩ =>
      have ha := hu.frame hE (.proj i)
      have hb := hv.frame hE (.proj i)
      if let some ⟨a, ra⟩ := projStep E i u then
        if let some ⟨b, rb⟩ := projStep E i v then
          let ⟨h⟩ ← cmp a b
          return ⟨ofSteps hE (ha.trans (.red hE (.single ra))) (hb.trans (.red hE (.single rb))) h⟩
      let ⟨h⟩ ← cmp u v
      return ⟨(ofSteps hE hu hv h).proj hE i⟩
  | _, _ => failure

def compareReducts (hE : E ⊢ ok) (cmp : Compare E ℓ n (TryM ω E ℓ)) {x y : Expr ζ ℓ n}
    (a : Reduct E x) (b : Reduct E y) : TryM ω E ℓ (PLift (Convertible E x y)) := do
  let ⟨h⟩ ← cmp a.val b.val
  return ⟨ofSteps hE a.property b.property h⟩

@[nospecialize] def compareStuck (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if let some h ← OptionT.lift (compareProjPair hE cmp x y).run then return h
  let a ← if projection x then OptionT.lift (coreStep hE cmp x false) else pure none
  let b ← if projection y then OptionT.lift (coreStep hE cmp y false) else pure none
  if a.isSome || b.isSome then
    return ← compareReducts hE cmp (a.getD ⟨x, .refl⟩) (b.getD ⟨y, .refl⟩)
  if (x matches .app ..) && (y matches .app ..) then return ← compareSpine hE cmp false x y
  if (x matches .proj ..) || (y matches .proj ..) then failure
  compareCongruent hE cmp x y

def compareStep (hE : E ⊢ ok) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  let a ← OptionT.lift (coreStep hE cmp x)
  let b ← OptionT.lift (coreStep hE cmp y)
  match ← lazyDelta hE cmp false x y 512 (a.isSome || b.isSome)
      (a.getD ⟨x, .refl⟩) (b.getD ⟨y, .refl⟩) with
  | .equal h => return ⟨h⟩
  | .stuck u v => compareReducts hE (compareStuck hE cmp) u v

def comparisonKey (t : Expr ζ ℓ n) : UInt64 :=
  if definitionLevels t == some 0 then spineKey (dataKey 1024) 0 t else termKey t

@[nospecialize] def compareHeads (hE : E ⊢ ok) : Nat → ∀ {m}, Compare E ℓ m (TryM ω E ℓ)
  | 0 => fun _ _ => failure
  | k + 1 => fun x y => do
    let k₁ := comparisonKey x
    let k₂ := comparisonKey y
    if k₁ == k₂ then
      if let some h ← OptionT.lift (compareMatching hE k x y).run then return h
    let reverse := decide (k₂ < k₁)
    let key := if reverse then mixHash k₂ k₁ else mixHash k₁ k₂
    let entry := (← get).equal.get? key
    let cached := if reverse then (lookupPair hE k entry y x).map (Comparison.symm hE)
      else lookupPair hE k entry x y <|> (do
        guard (k₁ == k₂)
        return Comparison.symm hE (← lookupPair hE k entry y x))
    if let some (_, r) := cached then return ← r.getM
    let step := if (x matches .forallE ..) && (y matches .forallE ..) ||
        (x matches .lam ..) && (y matches .lam ..) then
        congruent hE (compareHeads hE k) x y
      else compareStep hE (compareHeads hE k) x y
    let r ← OptionT.lift step.run
    let result : ComparisonEntry E ℓ := if reverse then
        ⟨⟨_, y, x⟩, Comparison.symm hE (x := x) (y := y) (k, r)⟩
      else ⟨⟨_, x, y⟩, k, r⟩
    modify fun s => { s with equal := s.equal.insert key result }
    r.getM

def compareTerms (hE : E ⊢ ok) (x y : Expr ζ ℓ n) :
    ConvM ω E ℓ (Option (PLift (Convertible E x y))) :=
  (compareHeads hE 512 x y).run

def typeFormer (t : Expr ζ ℓ n) : Bool :=
  t matches .forallE .. | .sort .. | .ind .. | .quot ..

def reduceType (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (k : Nat) (t : Expr ζ ℓ n)
    (ht : E[Γ] ⊢ t typ) : ConvM ω E ℓ {T // E[Γ] ⊢ t ≡ T typ} := do
  if typeFormer t then return ⟨t, ht.typeEq⟩
  let key := keyOf t
  let result ← match lookupStep (← get).heads key t with
    | some r => pure r
    | none => do
      let r ← go k t
      if typeFormer r.val then
        modify fun s => { s with heads := s.heads.insert key ⟨⟨n, t⟩, r⟩ }
      pure r
  return ⟨result.val, ht.elim fun _ h => .ofDefEq (result.property.eq hΓ h)⟩
where
  go : Nat → (x : Expr ζ ℓ n) → ConvM ω E ℓ (Reduct E x)
    | 0 => fun _ => pure ⟨_, .refl⟩
    | j + 1 => fun x => do
      let cmp := compareHeads (ω := ω) (m := n) (ℓ := ℓ) hE 512
      let some ⟨y, h⟩ ← step? hE (operand hE cmp) x
        | return ⟨x, .refl⟩
      if typeFormer y then return ⟨y, h⟩
      let ⟨z, r⟩ ← go j y
      return ⟨z, h.trans r⟩

def typeHead (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (k : Nat) (t : Expr ζ ℓ n)
    (ht : E[Γ] ⊢ t typ) : ConvM ω E ℓ {T // E[Γ] ⊢ t ≡ T typ ∧ E[Γ] ⊢ T whnf} := do
  let ⟨T, h⟩ ← reduceType hE hΓ k t ht
  return finish T h
where
  finish : (T : Expr ζ ℓ n) → E[Γ] ⊢ t ≡ T typ →
      {U // E[Γ] ⊢ t ≡ U typ ∧ E[Γ] ⊢ U whnf}
    | .forallE .. => fun h => ⟨_, h, .pi⟩
    | .sort .. => fun h => ⟨_, h, .sort⟩
    | .ind .. => fun h => ⟨_, h, .ind⟩
    | .quot .. => fun h => ⟨_, h, .quot⟩
    | T => fun h =>
      let ⟨U, hr⟩ := whnfType hE hΓ T h.right
      ⟨U, hr.elim fun _ r => ⟨h.trans (.ofDefEq r.defeq), r.reduct.2⟩⟩

def isDefEq (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (t x y : Expr ζ ℓ n)
    (hx : E[Γ] ⊢ x : t) (hy : E[Γ] ⊢ y : t) : ConvM ω E ℓ (Decidable (E[Γ] ⊢ x ≡ y : t)) := do
  if let some ⟨h⟩ := Shortcuts.refute (E := E) x y then return .isFalse (h hΓ)
  if let some ⟨h⟩ ← compareTerms hE x y then return .isTrue (h.eq hΓ hx hy)
  let r₁ := normalise hE hΓ x t hx
  let r₂ := normalise hE hΓ y t hy
  return decidable_of_iff (r₁.val = r₂.val) (r₁.property.defeq_iff hE hΓ r₂.property).symm

abbrev CheckConvM (ω : Type) (trial : Bool) (E : Env ζ) (ℓ : Nat) :=
  ExceptT (PLift (trial = true)) (ConvM ω E ℓ)

abbrev TypedCompare (ω : Type) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :=
  (x y : Expr ζ ℓ n) → (A : Unit → Expr ζ ℓ n) → E[Γ] ⊢ x : A () → E[Γ] ⊢ y : A () →
    TryM ω E ℓ (PLift (E[Γ] ⊢ x ≡ y : A ()))

@[nospecialize] def compareIndArgs (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (cmp : TypedCompare ω E Γ)
    {ι : IndSig} (a : IndArgs ζ ℓ n ι) (ps : Subst ζ ℓ ι.nparams n)
    (as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i))
    (h₁ : E[Γ] ⊢ a ≡ a args)
    (h₂ : E[Γ] ⊢ { a with params := ps, inputs := as } ≡
      { a with params := ps, inputs := as } args) :
    TryM ω E ℓ (PLift (E[Γ] ⊢ a ≡ { a with params := ps, inputs := as } args)) := do
  have hB := (hE.entryWF a.head).block
  let ⟨hp⟩ ← Fin.sequenceLtM fun p hlt =>
    cmp (a.params p) (ps p) (fun _ => (E.get a.head).block.paramType a.levels a.params p)
      (h₁.params p) ((Inductive.paramType_congrLt hB p h₁.params hlt).symm.conv (h₂.params p))
  let ⟨ha⟩ ← Fin.sequenceM fun i => compareHeads hE 512 (a.inputs i) (as i)
  return ⟨⟨rfl, rfl, hp, fun i => by
    have h := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
    exact (ha i).eq ((hB.inputTele i h₁.params).appendCtxWF hΓ) (h₁.inputs i)
      (by simpa using (h₂.inputs i).substitution h.1)⟩⟩

@[nospecialize] def compareFields (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (cmp : TypedCompare ω E Γ) :
    TypedCompare ω E Γ
  | .ctor η s c ls ps as fs rs, .ctor θ t d us qs bs gs ss => fun _ hx hy => do
    let ⟨rfl⟩ ← (sameHead η θ).getM
    let ⟨rfl⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨rfl⟩ ← guardProof (c = d)
    let ⟨rfl⟩ ← (sameLevels ls us).getM
    let a₁ := IndArgs.mk η ls ps as
    let a₂ := IndArgs.mk η ls qs bs
    have ⟨hp₁, ha₁, hf₁, hr₁⟩ := Defeq.ctor_typed (a := a₁) hE hΓ hx
    have ⟨hp₂, ha₂, hf₂, hr₂⟩ := Defeq.ctor_typed (a := a₂) hE hΓ hy
    have hB := (hE.entryWF η).block
    have hC := hB.ctors s c
    let ⟨ha⟩ ← compareIndArgs hE hΓ cmp a₁ qs bs ⟨rfl, rfl, hp₁, ha₁⟩ ⟨rfl, rfl, hp₂, ha₂⟩
    let ⟨hf⟩ ← Fin.sequenceLtM fun i hlt =>
      cmp (fs i) (gs i) (fun _ => ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
        (hf₁ i) (.defeqDF (hC.ordinaryFieldExpr_congr hB.params i ha.params hlt).symm (hf₂ i))
    let ⟨hr⟩ ← Fin.sequenceM fun i =>
      cmp (rs i) (ss i) (fun _ => ((E.get η).block.ctors s c).positiveFieldExpr a₁ fs i)
        (hr₁ i) (.defeqDF (hC.positiveFieldExpr_congr hE (.id hΓ) i ha hf).symm (hr₂ i))
    have he := Defeq.ctor_congr (s := s) (c := c) (fds₁ := fs) (fds₂ := gs)
      (posFds₁ := rs) (posFds₂ := ss) hE (.id hΓ) ha hf hr
    return ⟨(Defeq.uniqTy hE hΓ he.left hx).conv he⟩
  | _, _ => fun _ _ _ => failure

def compareTyped (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (fuel : Nat) :
    TypedCompare ω E Γ := fun x y A hx hy => do
  if let some ⟨h⟩ := same x y then return ⟨h ▸ hx⟩
  let t := A ()
  if let some ⟨T, ht⟩ := localType hE Γ t then
    if h : T = .prop then
      return ⟨.proofIrrel (h ▸ ht hΓ hx.regular.choose_spec) hx hy⟩
  if let some ⟨h⟩ ← OptionT.lift (compareTerms hE x y) then return ⟨h.eq hΓ hx hy⟩
  if let k + 1 := fuel then
    if let some h ← OptionT.lift (compareFields hE hΓ (compareTyped hE hΓ k) x y A hx hy).run then
      return h
  let ⟨h⟩ ← (compareProof hE x y t).getM <|> compareEta hE (compareHeads hE 512) x y fuel t
  return ⟨h.eq hΓ hx hy⟩

@[nospecialize] def compareRigid (hE : E ⊢ ok) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    Nat → (x y : Expr ζ ℓ n) → E[Γ] ⊢ x typ → E[Γ] ⊢ y typ →
    TryM ω E ℓ (PLift (E[Γ] ⊢ x ≡ y typ))
  | 0, _, _ => fun _ _ => failure
  | k + 1, .forallE A B, .forallE C D => fun hx hy => do
    have ⟨ha, hb⟩ := hx.choose_spec.forallE_inv
    have ⟨hc, hd⟩ := hy.choose_spec.forallE_inv
    let ⟨h⟩ ← compareRigid hE hΓ k A C ha hc
    let ⟨r⟩ ← compareRigid hE (hΓ.snoc ha) k B D hb (h.symm.snocConvTy hd.typeEq).left
    return ⟨h.forallE_congr r⟩
  | k + 1, .ind η s ls ps as is, .ind θ t us qs bs js => fun hx hy => do
    let ⟨rfl⟩ ← (sameHead η θ).getM
    let ⟨rfl⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨rfl⟩ ← (sameLevels ls us).getM
    let a₁ := IndArgs.mk η ls ps as
    let a₂ := IndArgs.mk η ls qs bs
    have ⟨hp₁, ha₁, hi₁⟩ := Defeq.ind_typed (a := a₁) hE hΓ hx.choose_spec
    have ⟨hp₂, ha₂, hi₂⟩ := Defeq.ind_typed (a := a₂) hE hΓ hy.choose_spec
    have hB := (hE.entryWF η).block
    let ⟨ha⟩ ← compareIndArgs hE hΓ (compareTyped hE hΓ k) a₁ qs bs
      ⟨rfl, rfl, hp₁, ha₁⟩ ⟨rfl, rfl, hp₂, ha₂⟩
    let ⟨hi⟩ ← Fin.sequenceLtM fun i hlt =>
      compareTyped hE hΓ k (is i) (js i) (fun _ => (E.get η).block.indexType ls s ps is i)
        (hi₁ i) ((Inductive.indexType_congrLt hB i ha.params hi₁ hlt).symm.conv (hi₂ i))
    return ⟨.ofDefEq (.indDF (a₁ := a₁) (a₂ := a₂) (s := s) (is₁ := is) (is₂ := js)
      rfl rfl ha.params ha.inputs hi)⟩
  | k + 1, x, y => fun hx hy => do
    if let some ⟨h⟩ ← OptionT.lift (compareTerms hE x y) then
      return ⟨.ofDefEq (h.eq hΓ hx.choose_spec hy.choose_spec)⟩
    guard (!(typeFormer x && typeFormer y))
    let ⟨A, ha⟩ ← OptionT.lift (reduceType hE hΓ 32 x hx)
    let ⟨B, hb⟩ ← OptionT.lift (reduceType hE hΓ 32 y hy)
    guard (typeFormer A && typeFormer B)
    let ⟨h⟩ ← compareRigid hE hΓ k A B ha.right hb.right
    return ⟨ha.trans (h.trans hb.symm)⟩

def checkTypeEq {trial : Bool} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) :
    (x y : Expr ζ ℓ n) → E[Γ] ⊢ x typ → E[Γ] ⊢ y typ →
    CheckConvM ω trial E ℓ (Decidable (E[Γ] ⊢ x ≡ y typ))
  | .sort u, .sort v => fun _ _ =>
    letI := levelEq u v
    pure (decidable_of_iff (u = v)
      ⟨fun h => h ▸ TypeEq.ofDefEq .sortDF, TypeEq.sort_inj hE hΓ⟩)
  | x, y => fun hx hy => do
    if let some ⟨h⟩ := same x y 129 then return .isTrue (h ▸ hx.typeEq)
    let depth := (← get).depth
    if let some ⟨h⟩ ← ExceptT.lift (compareHeads hE depth x y).run then
      return .isTrue (hx.elim fun _ h₁ => hy.elim fun _ h₂ => .ofDefEq (h.eq hΓ h₁ h₂))
    if h : trial then throw (PLift.up h)
    if let some ⟨h⟩ := refuteInd hE hΓ x y then return .isFalse h
    if let some ⟨h⟩ ← ExceptT.lift (compareRigid hE hΓ 512 x y hx hy).run then
      return .isTrue h
    let ⟨((x₁, _), _), h₁, _⟩ := normaliseType hE hΓ x hx
    let ⟨((x₂, _), _), h₂, _⟩ := normaliseType hE hΓ y hy
    return decidable_of_iff (x₁ = x₂) (h₁.typeEq_iff hE hΓ h₂).symm

end Metalean.Checker.SafeFast
