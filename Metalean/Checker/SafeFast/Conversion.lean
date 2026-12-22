/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.SafeFast.Equality
public import Metalean.Checker.Export.Basic
public import Metalean.Checker.Shared.Cache
public import Metalean.Checker.Shared.Shape
public import Metalean.Checker.Shared.Normalise
public import Metalean.Control.Decidable

import Metalean.Meta.IfRfl
import Metalean.Strengthening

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

structure Expansion (E : Env ζ) (x : Expr ζ ℓ 0) where
  body : Thunk (Expr ζ ℓ 0)
  delta : ∀ {n}, E ⊢ x.wkClosed (n := n) ⤳ body.get.wkClosed

structure Memo (E : Env ζ) (ℓ : Nat) where
  hints : PArray Export.Hints := ∅
  dataTrial : Bool := false
  depth : Nat := 512
  retries : Nat := 8
  definitions : Cache.Table (fun x : Expr ζ ℓ 0 => Expansion E x) := ∅
  steps : ExprTable ζ ℓ (Reduct E) := ∅
  heads : ExprTable ζ ℓ (Reduct E) := ∅
  constructors : ExprTable ζ ℓ (fun x => Option (Reduct E x)) := ∅
  types : ExprTable ζ ℓ (fun x => Option {A // Known E x A}) := ∅
  proofs : ExprTable ζ ℓ (fun x => Option (PLift (ProofTerm E x))) := ∅
  units : ExprTable ζ ℓ (fun A => Option (PLift (UnitLike E A))) := ∅
  equal : Cache.Table (fun p : Σ n, Expr ζ ℓ n × Expr ζ ℓ n =>
    Comparison E p.2.1 p.2.2) := ∅

abbrev ConvM (ω : Type) (E : Env ζ) (ℓ : Nat) := StateRefT (Memo E ℓ) (ST ω)

variable [Shortcuts E]

def spineKey (seed : UInt64) : Expr ζ ℓ n → UInt64
  | .app f a => mixHash (spineKey seed f) (hash a)
  | .proj i x => mixHash (hash i) (spineKey seed x)
  | x => mixHash seed (hash x)

@[inline] def keyOf (x : Expr ζ ℓ n) := spineKey (hash n) x

@[inline] def hashArgs {k : Nat} {scope : Fin k → Nat} (seed : UInt64)
    (xs : ∀ i, Expr ζ ℓ (scope i)) : UInt64 :=
  Fin.foldl k (fun h i => mixHash h (spineKey 0 (xs i))) seed

def termKey : Expr ζ ℓ n → UInt64
  | e@(.ind _ _ _ ps as is) => hashArgs (hashArgs (hashArgs (hash e) ps) as) is
  | e@(.ctor _ _ _ _ ps as fs rs) => hashArgs (hashArgs (hashArgs (hashArgs (hash e) ps) as) fs) rs
  | e => spineKey 0 e

def compact : Expr ζ ℓ n → Bool
  | .app f a => compact f && compact a
  | .proj _ x => compact x
  | .const .. | .var .. | .sort .. => true
  | .ind (ι := ι) _ s .. =>
    ι.nparams == 0 && ι.nnestables == 0 && ι.nindices s == 0
  | .ctor (ι := ι) _ s c .. =>
    ι.nparams == 0 && ι.nnestables == 0 &&
      (ι.ctors s c).nfields == 0 && (ι.ctors s c).nposFields == 0
  | _ => false

def probeArgs {k : Nat} (left : Nat) (f : Nat → Fin k → Nat) :=
  Fin.foldl k (fun rest i => if rest == 0 then 0 else f rest i) left

def probeFuel (speculative : Bool) {n : Nat} (fuel : Nat) : Expr ζ ℓ n → Nat
  | .app f a =>
    if fuel == 0 then 0 else probeFuel speculative (probeFuel speculative (fuel - 1) f) a
  | .lam A b | .forallE A b =>
    if speculative || fuel == 0 then 0 else probeFuel false (probeFuel false (fuel - 1) A) b
  | .letE A a b =>
    if speculative || fuel == 0 then 0
    else probeFuel false (probeFuel false (probeFuel false (fuel - 1) A) a) b
  | .proj _ x => if fuel == 0 then 0 else probeFuel speculative (fuel - 1) x
  | .ind _ _ _ ps as is =>
    let left := probeArgs (fuel - 1) fun r i => probeFuel speculative r (ps i)
    let left := probeArgs left fun r i => probeFuel speculative r (as i)
    probeArgs left fun r i => probeFuel speculative r (is i)
  | .ctor _ _ _ _ ps as fs rs =>
    if speculative then 0 else
      let left := probeArgs (fuel - 1) fun r i => probeFuel false r (ps i)
      let left := probeArgs left fun r i => probeFuel false r (as i)
      let left := probeArgs left fun r i => probeFuel false r (fs i)
      probeArgs left fun r i => probeFuel false r (rs i)
  | .var .. | .sort .. | .const .. => fuel - 1
  | _ => 0

@[inline] def lookupStep {β : (Σ n, Expr ζ ℓ n) → Type}
    (table : Cache.Table β) (key : UInt64) (x : Expr ζ ℓ n) : Option (β ⟨n, x⟩) := do
  let ⟨⟨m, a⟩, r⟩ ← table.get? key
  let ⟨rfl⟩ ← guardProof (n = m)
  let ⟨rfl⟩ ← same x a
  return r

omit [Shortcuts E] in
theorem readConvertible {m : Nat} {a b : Expr ζ ℓ m} (hE : EnvWF E) (h : m ≤ n)
    (hab : Convertible E a b) : Convertible E (Slot.read h a) (Slot.read h b) := by
  induction h with
  | refl => simpa [Slot.read] using hab
  | @step p hp ih =>
    rw [Slot.read_wkN hp a 1, Slot.read_wkN hp b 1]
    constructor
    intro Γ t₁ t₂ hΓ ha hb
    cases hΓ with
    | @snoc _ _ A hΔ hA =>
      have hΓ := hΔ.snoc hA
      have ⟨_, ha'⟩ := Defeq.infer_wkN (Ξ := .snoc .nil A) hE hΔ hΓ ha
      have ⟨_, hb'⟩ := Defeq.infer_wkN (Ξ := .snoc .nil A) hE hΔ hΓ hb
      have he := (ih.eq hΔ ha' hb').wk A
      exact (Defeq.uniqTy hE hΓ he.left ha).conv he

def lookupPair (hE : EnvWF E) (entry : Option (Σ p : Σ n, Expr ζ ℓ n × Expr ζ ℓ n,
    Comparison E p.2.1 p.2.2)) (x y : Expr ζ ℓ n) : Option (Comparison E x y) := do
  let ⟨⟨m, a, b⟩, depth, r⟩ ← entry
  let ⟨h⟩ ← guardProof (m ≤ n)
  if r.isNone then guard (m == n)
  let ⟨ha⟩ ← Cache.sameRead h a x
  let ⟨hb⟩ ← Cache.sameRead h b y
  return (depth, r.map fun ⟨hr⟩ => ⟨ha ▸ hb ▸ readConvertible hE h hr⟩)

def Comparison.symm {x y : Expr ζ ℓ n} (hE : EnvWF E) (r : Comparison E x y) :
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

def unfoldSpine (hE : EnvWF E) (args : List (Expr ζ ℓ n)) :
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

def reduceHead (hE : EnvWF E) (normalize : Compute ω E ℓ n) (x : Expr ζ ℓ n) :
    ConvM ω E ℓ (Option (Reduct E x)) := do
  let op := Shortcuts.reduce (E := E) normalize
  if let some k := definitionLevels x then
    if let some r ← (op x).run then return some r
    if k > 0 then return ← unfoldSpine hE [] x
  else if let some r ← (Shared.reduce hE op x).run then return some r
  return (headStep E x).map fun ⟨y, r⟩ => ⟨y, .red hE r⟩

def step? (hE : EnvWF E) (normalize : Compute ω E ℓ n) (x : Expr ζ ℓ n) :
    ConvM ω E ℓ (Option (Reduct E x)) := do
  if !compact x && ((definitionLevels x).isNone || probeFuel true 128 x == 0) then
    return ← reduceHead hE normalize x
  let key := keyOf x
  if let some r := lookupStep (← get).steps key x then return some r
  let some r ← reduceHead hE normalize x | return none
  modify fun s => { s with steps := s.steps.insert key ⟨⟨n, x⟩, r⟩ }
  return some r

omit [Shortcuts E] in
theorem stepSpine (hE : EnvWF E) (args : List (Expr ζ ℓ n)) {x y : Expr ζ ℓ n}
    (h : Step E x y) : Step E (x.appList args) (y.appList args) := by
  induction args generalizing x y with
  | nil => exact h
  | cons a _ ih => exact ih (h.frame hE (.app a))

open scoped Shared.Redex in
def singletonStep (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ)) : Compute ω E ℓ n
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

def reduceCore (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (force : Bool → Compute ω E ℓ n) (cheap : Bool) (args : List (Expr ζ ℓ n)) :
    (x : Expr ζ ℓ n) → TryM ω E ℓ (Reduct E (x.appList args))
  | .app f a => reduceCore hE cmp force cheap (a :: args) f
  | .proj i x => do
    let ⟨y, h⟩ ← force cheap x
    let ⟨z, r⟩ ← (projStep E i y).getM
    let hp := stepSpine hE args (h.frame hE (.proj i))
    let hz := hp.trans (.red hE (spineRed E args (.single r)))
    match he : z with
    | .lam A b =>
      let some ⟨w, hw⟩ := betaStep E A b args | return ⟨_, hz⟩
      return ⟨w, hz.trans (.red hE (he ▸ hw))⟩
    | _ => return ⟨_, hz⟩
  | .quotLift η u v A r B f g x => do
    let ⟨y, h⟩ ← force false x
    let ⟨_, hz⟩ ← (quotIotaStep E η u v A r B f g y).getM
    let hp := stepSpine hE args (h.frame hE (.quotLift η u v A r B f g))
    return ⟨_, hp.trans (.red hE (spineRed E args (.single hz)))⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x => do
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    let e := F.apply s is x
    if let some ⟨_, h⟩ ← OptionT.lift (singletonStep hE cmp e).run then
      return ⟨_, stepSpine hE args h⟩
    if let some ⟨y, h⟩ ← OptionT.lift (force false x).run then
      let ⟨z, r⟩ ← (iotaStep E F s is args y).getM
      return ⟨z, (stepSpine hE args (h.frame hE (.recr F s is))).trans (.red hE r)⟩
    let ⟨_, h⟩ ← (Shared.reduce hE (fun _ => none) e).getM
    return ⟨_, stepSpine hE args h⟩
  | x => do
    guard (x matches .lam .. | .letE ..)
    let ⟨y, h⟩ ← (spineStep E args x).getM
    return ⟨y, .red hE h⟩

def operandStep (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (force : Bool → Compute ω E ℓ n) : Compute ω E ℓ n := fun x => do
  if let some k := definitionLevels x then
    if k > 0 then return ← OptionT.mk (unfoldSpine hE [] x)
    let ⟨y, h⟩ ← (headStep E x).getM
    return ⟨y, .red hE h⟩
  reduceCore hE cmp force false [] x

def cacheMajor : Expr ζ ℓ n → Bool
  | .recr _ _ _ ps as _ ds es ⟨_, ms, cs, _⟩ is x =>
    let left := probeFuel false 128 x
    let left := probeArgs left fun r i => probeFuel false r (ps i)
    let left := probeArgs left fun r i => probeFuel false r (as i)
    let left := probeArgs left fun r i => probeFuel false r (ds i)
    let left := probeArgs left fun r i => probeFuel false r (es i)
    let left := probeArgs left fun r i => probeFuel false r (is i)
    let left := probeArgs left fun r i => probeFuel false r (ms i)
    probeArgs left (fun r i => probeArgs r fun t j => probeFuel false t (cs i j)) != 0
  | x => compact x || probeFuel false 128 x != 0

def forceMajor (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Nat → Bool → Bool → Compute ω E ℓ n
  | 0 => fun _ _ _ => failure
  | k + 1 => fun cache cheap x => do
    if x matches .ctor .. | .quotMk .. then return ⟨x, .refl⟩
    let cache := cache && !cheap && cacheMajor x
    let key := keyOf x
    if cache then
      if let some r := lookupStep (← get).constructors key x then return ← r.getM
    let compute : TryM ω E ℓ (Reduct E x) := do
      let ⟨y, h⟩ ← if (definitionLevels x).isSome then do
          guard (!cheap)
          OptionT.mk (step? hE (operandStep hE cmp (forceMajor hE cmp k true)) x)
        else reduceCore hE cmp (forceMajor hE cmp k true) cheap [] x
      let ⟨z, r⟩ ← forceMajor hE cmp k false cheap y
      return (⟨z, h.trans r⟩ : Reduct E x)
    let r ← OptionT.lift compute.run
    if cache then
      modify fun s => { s with constructors := s.constructors.insert key ⟨⟨n, x⟩, r⟩ }
    r.getM

def coreRedex : Expr ζ ℓ n → Bool
  | .app f _ => coreRedex f
  | .lam .. | .letE .. | .proj .. | .recr .. | .quotLift .. => true
  | _ => false

def coreStep (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (x : Expr ζ ℓ n) (cheap : Bool := true) : ConvM ω E ℓ (Option (Reduct E x)) :=
  go 512 x
where
  go : Nat → (x : Expr ζ ℓ n) → ConvM ω E ℓ (Option (Reduct E x))
    | 0 => fun _ => pure none
    | k + 1 => fun x => do
      if !coreRedex x then return none
      let some ⟨y, h⟩ ← (reduceCore hE cmp (forceMajor hE cmp 512 true) cheap [] x).run
        | return none
      let some ⟨z, r⟩ ← go k y | return some ⟨y, h⟩
      return some ⟨z, h.trans r⟩

def localType (hE : EnvWF E) {n : Nat} (Γ : Ctx ζ ℓ 0 n) :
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

def proofType (hE : EnvWF E) : (x : Expr ζ ℓ n) → TryM ω E ℓ (PLift (ProofTerm E x))
  | .const η ls => do
    let x : Expr ζ ℓ n := .const η ls
    let key := hash η.position
    if let some r := lookupStep (← get).proofs key x then return ← r.getM
    let r : Option (PLift (ProofTerm E x)) := do
      let ⟨T, h⟩ ← localType hE .nil (constType E η){ls}
      let ⟨rfl⟩ ← guardProof (T = .prop)
      return ⟨⟨by
        intro Γ t hΓ ht
        rw [constType_eq] at h
        have ⟨_, hc⟩ := (hE.entryWF η).type
        have hp : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .prop := by
          simpa! [Expr.prop] using (h .nil (hc.instLevel ls)).wkClosed (Γ := Γ)
        exact (ht.const_inv.symm.sortEq hE hΓ hp).right⟩⟩
    modify fun s => { s with proofs := s.proofs.insert key ⟨⟨n, x⟩, r⟩ }
    r.getM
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
      exact (he.symm.sortEq hE hΓ (hb.inst_congr ha)).right⟩⟩
  | _ => failure

omit [Shortcuts E] in
theorem appCongr {f g a b : Expr ζ ℓ n} (hE : EnvWF E) (ha : ∀ A, EqualAt E a b A)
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

def inferKnown (hE : EnvWF E) (x : Expr ζ ℓ n) : TryM ω E ℓ {A // Known E x A} := do
  let key := keyOf x
  if let some r := lookupStep (← get).types key x then return ← r.getM
  let r := knownType hE x
  modify fun s => { s with types := s.types.insert key ⟨⟨n, x⟩, r⟩ }
  r.getM

def unitLike (hE : EnvWF E) (A : Expr ζ ℓ n) : Option (PLift (UnitLike E A)) := do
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
    have he' := he.inst_congr (hb.wk A)
    rw [Expr.inst_wk, Expr.inst_wk] at he'
    have hy : y.inst b.wk = b.wk := by simp [y, Expr.inst]
    rw [hy] at he'
    have hx : x.inst a = a := by simp [x, Expr.inst]
    simpa [hx] using he'.inst_congr ha⟩⟩⟩

def checkUnit (hE : EnvWF E) (A : Expr ζ ℓ n) : TryM ω E ℓ (PLift (UnitLike E A)) := do
  let key := keyOf A
  if let some r := lookupStep (← get).units key A then return ← r.getM
  let r := unitLike hE A
  modify fun s => { s with units := s.units.insert key ⟨⟨n, A⟩, r⟩ }
  r.getM

def etaHead (memo : Memo E ℓ) (x : Expr ζ ℓ n) : Option (Reduct E x) := do
  if x matches .ctor .. | .lam .. then return ⟨x, .refl⟩
  let key := keyOf x
  let r ← lookupStep memo.heads key x <|> (lookupStep memo.constructors key x).join
  guard (r.val matches .ctor .. | .lam ..)
  return r

def compareEtaArg (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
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

def compareDirect (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (f g a b : Expr ζ ℓ n) :
    TryM ω E ℓ (PLift (Convertible E f g → Convertible E (.app f a) (.app g b))) := do
  if let some ⟨h⟩ ← OptionT.lift (proofType hE a).run then
    return ⟨appCongr hE (h.irrel b)⟩
  if let some ⟨h⟩ ← OptionT.lift (proofType hE b).run then
    return ⟨fun hf => (appCongr hE (h.irrel a) (hf.symm hE)).symm hE⟩
  let ⟨ha⟩ ← cmp a b
  return ⟨fun hf => hf.app ha⟩

def compareArg (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (f g a b : Expr ζ ℓ n) :
    TryM ω E ℓ (PLift (Convertible E f g → Convertible E (.app f a) (.app g b))) := do
  if let some h ← OptionT.lift (compareDirect hE cmp f g a b).run then return h
  if let some ⟨.forallE A _, hk⟩ ← OptionT.lift (inferKnown hE f).run then
    if let some ⟨h⟩ ← OptionT.lift (checkUnit hE A).run then
      return ⟨fun hf => hf.appAt hE hk (h.eq a b)⟩
  let memo ← get
  match etaHead memo a, etaHead memo b with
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

def compareSpine (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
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

def compareProofSpine (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ)
  | .app f a, .app g b => do
    let ⟨ha⟩ ← compareDirect hE cmp f g a b
    let ⟨hf⟩ ← compareProofSpine hE cmp f g
    return ⟨ha hf⟩
  | x, y => compareSame x y

def compareMatching (hE : EnvWF E) : Nat → ∀ {m}, Compare E ℓ m (TryM ω E ℓ)
  | 0 => compareSame
  | k + 1 => fun x y => do
    if let .app _ a := x then
      if probeFuel false 1024 a != 0 then return ← compareSame x y
      return ← compareProofSpine hE (compareMatching hE k) x y
    if (x matches .ind .. | .ctor .. | .lam .. | .forallE .. | .proj ..) &&
        probeFuel false 1024 x == 0 then
      return ← congruent hE (compareMatching hE k) x y
    compareSame x y

def abbrevHint {n : Nat} : Nat → Expr ζ ℓ n → Export.Hints
  | k + 1, .lam _ b => abbrevHint k b
  | _ + 1, .proj .. => .opaque
  | 0, .lam .. => .regular 0
  | _, _ => .abbrev

def hintOf (E : Env ζ) (hints : PArray Export.Hints) (arity : Nat) : Expr ζ ℓ n → Option Export.Hints
  | .app f _ => hintOf E hints (arity + 1) f
  | .const (kind := .def) η _ =>
    let h := hints[η.position]?.getD (.regular 0)
    if h == .abbrev then some (abbrevHint arity (E.find η).entry.defValue) else some h
  | _ => none

omit [Shortcuts E] in
theorem ofSteps (hE : EnvWF E) {x y u v : Expr ζ ℓ n}
    (hu : Step E x u) (hv : Step E y v) (h : Convertible E u v) : Convertible E x y :=
  ((h.symm hE).step hv).symm hE |>.step hu

inductive Delta (E : Env ζ) (x y : Expr ζ ℓ n) where
  | equal (h : Convertible E x y)
  | stuck (a : Reduct E x) (b : Reduct E y)

def unfoldCore (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (x : Expr ζ ℓ n) : TryM ω E ℓ (Reduct E x) := do
  let step := operandStep hE cmp (forceMajor hE cmp 512 true)
  let ⟨y, h⟩ ← if x matches .const .. then step x else OptionT.mk (step? hE step x)
  let some ⟨z, r⟩ ← OptionT.lift (coreStep hE cmp y) | return ⟨y, h⟩
  return ⟨z, h.trans r⟩

def compareReceiver (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if (x matches .ctor ..) && (y matches .ctor ..) then
    let ⟨h⟩ ← (same x y).getM
    return ⟨h ▸ Convertible.refl⟩
  cmp x y

def alignedApplication : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .app (.app _ f) a, .app (.app _ g) b =>
    sameDefinition f g && termKey a == termKey b
  | _, _ => false

def lazyDelta (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (projected : Bool) (x y : Expr ζ ℓ n) :
    Nat → Bool → Reduct E x → Reduct E y → TryM ω E ℓ (Delta E x y)
  | 0 => fun _ _ _ => failure
  | k + 1 => fun changed ⟨u, hu⟩ ⟨v, hv⟩ => do
    if changed && termKey u == termKey v then
      if let some ⟨h⟩ ← OptionT.lift (compareMatching hE k u v).run then
        return .equal (ofSteps hE hu hv h)
    if let some result ← OptionT.lift
        (Shortcuts.compare (E := E) (operandStep hE cmp (forceMajor hE cmp 512 true)) u v).run then
      match result with
      | .equal h => return .equal (ofSteps hE hu hv h)
      | .distinct _ => failure
    let next (a : Reduct E u) (b : Reduct E v) :=
      lazyDelta hE cmp projected x y k true ⟨a.val, hu.trans a.property⟩ ⟨b.val, hv.trans b.property⟩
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
          if memo.dataTrial then failure
        if definitionLevels u == some 0 && (Shortcuts.refute (E := E) u v).isSome then failure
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

def compareProjPair (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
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

def rememberHead (x : Expr ζ ℓ n) (r : Reduct E x) : ConvM ω E ℓ Unit := do
  if x matches .lam .. | .ctor .. then return
  let some ⟨y, h⟩ := etaHead (← get) r.val | return
  let result : Reduct E x := ⟨y, r.property.trans h⟩
  if y matches .lam .. then
    modify fun s => { s with heads := s.heads.insert (keyOf x) ⟨⟨n, x⟩, result⟩ }
  else
    modify fun s => { s with constructors := s.constructors.insert (keyOf x) ⟨⟨n, x⟩, some result⟩ }

def compareReducts (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ)) {x y : Expr ζ ℓ n}
    (a : Reduct E x) (b : Reduct E y) : TryM ω E ℓ (PLift (Convertible E x y)) := do
  if let some ⟨h⟩ ← OptionT.lift (cmp a.val b.val).run then
    return ⟨ofSteps hE a.property b.property h⟩
  if (a.val matches .ctor ..) && (b.val matches .ctor ..) then failure
  OptionT.lift (rememberHead x a)
  OptionT.lift (rememberHead y b)
  failure

def compareStuck (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if let some h ← OptionT.lift (compareProjPair hE cmp x y).run then return h
  let a ← if projection x then OptionT.lift (coreStep hE cmp x false) else pure none
  let b ← if projection y then OptionT.lift (coreStep hE cmp y false) else pure none
  if a.isSome || b.isSome then
    return ← compareReducts hE cmp (a.getD ⟨x, .refl⟩) (b.getD ⟨y, .refl⟩)
  if (x matches .app ..) && (y matches .app ..) then return ← compareSpine hE cmp false x y
  if (x matches .proj ..) || (y matches .proj ..) then failure
  congruent hE cmp x y

def compareStep (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if (x matches .forallE ..) && (y matches .forallE ..) ||
      (x matches .lam ..) && (y matches .lam ..) then
    return ← congruent hE cmp x y
  let a ← OptionT.lift (coreStep hE cmp x)
  let b ← OptionT.lift (coreStep hE cmp y)
  match ← lazyDelta hE cmp false x y 512 (a.isSome || b.isSome)
      (a.getD ⟨x, .refl⟩) (b.getD ⟨y, .refl⟩) with
  | .equal h => return ⟨h⟩
  | .stuck u v => compareReducts hE (compareStuck hE cmp) u v

def compareHeads (hE : EnvWF E) : Nat → ∀ {m}, Compare E ℓ m (TryM ω E ℓ)
  | 0 => fun _ _ => failure
  | k + 1 => fun x y => do
    let k₁ := termKey x
    let k₂ := termKey y
    if k₁ == k₂ then
      if let some h ← OptionT.lift (compareMatching hE k x y).run then return h
    let reverse := decide (k₂ < k₁)
    let key := if reverse then mixHash k₂ k₁ else mixHash k₁ k₂
    let entry := (← get).equal.get? key
    let cached := if reverse then (lookupPair hE entry y x).map (Comparison.symm hE)
      else lookupPair hE entry x y <|> (do
        guard (k₁ == k₂)
        return Comparison.symm hE (← lookupPair hE entry y x))
    if let some (depth, r) := cached then
      if r.isSome || depth ≥ k then return ← r.getM
    let r ← OptionT.lift (compareStep hE (compareHeads hE k) x y).run
    modify fun s => { s with
      equal := s.equal.insert key (if reverse then
        ⟨⟨_, y, x⟩, Comparison.symm hE (x := x) (y := y) (k, r)⟩
        else ⟨⟨_, x, y⟩, k, r⟩) }
    r.getM

def compareTerms (hE : EnvWF E) (x y : Expr ζ ℓ n) :
    ConvM ω E ℓ (Option (PLift (Convertible E x y))) :=
  (compareHeads hE 512 x y).run

def typeFormer (t : Expr ζ ℓ n) : Bool :=
  t matches .forallE .. | .sort .. | .ind .. | .quot ..

def reduceType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (k : Nat) (t : Expr ζ ℓ n)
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
      let some ⟨y, h⟩ ← step? hE (operandStep hE cmp (forceMajor hE cmp 512 true)) x
        | return ⟨x, .refl⟩
      if typeFormer y then return ⟨y, h⟩
      let ⟨z, r⟩ ← go j y
      return ⟨z, h.trans r⟩

def typeHead (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (k : Nat) (t : Expr ζ ℓ n)
    (ht : E[Γ] ⊢ t typ) : ConvM ω E ℓ {T // (E[Γ] ⊢ t ≡ T typ) ∧ E[Γ] ⊢ T whnf} := do
  let ⟨T, h⟩ ← reduceType hE hΓ k t ht
  return finish T h
where
  finish : (T : Expr ζ ℓ n) → E[Γ] ⊢ t ≡ T typ →
      {U // (E[Γ] ⊢ t ≡ U typ) ∧ E[Γ] ⊢ U whnf}
    | .forallE .. => fun h => ⟨_, h, .pi⟩
    | .sort .. => fun h => ⟨_, h, .sort⟩
    | .ind .. => fun h => ⟨_, h, .ind⟩
    | .quot .. => fun h => ⟨_, h, .quot⟩
    | T => fun h =>
      let ⟨U, hr⟩ := whnfType hE hΓ T h.right
      ⟨U, hr.elim fun _ r => ⟨h.trans (.ofDefEq r.defeq), r.reduct.2⟩⟩

def isDefEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t x y : Expr ζ ℓ n)
    (hx : E[Γ] ⊢ x : t) (hy : E[Γ] ⊢ y : t) : ConvM ω E ℓ (Decidable (E[Γ] ⊢ x ≡ y : t)) := do
  if let some ⟨h⟩ := Shortcuts.refute (E := E) x y then return .isFalse (h hΓ)
  if let some ⟨h⟩ ← compareTerms hE x y then return .isTrue (h.eq hΓ hx hy)
  let r₁ := normalise hE hΓ x t hx
  let r₂ := normalise hE hΓ y t hy
  return decidable_of_iff (r₁.val = r₂.val)
    ⟨fun h => r₁.property.defeq hE hΓ (h.symm ▸ r₂.property),
      fun h => r₁.property.eq_of_defeq hE hΓ h r₂.property⟩

abbrev CheckConvM (ω : Type) (trial : Bool) (E : Env ζ) (ℓ : Nat) :=
  ExceptT (PLift (trial = true)) (ConvM ω E ℓ)

abbrev TypedCompare (ω : Type) (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) :=
  (x y : Expr ζ ℓ n) → (A : Unit → Expr ζ ℓ n) → E[Γ] ⊢ x : A () → E[Γ] ⊢ y : A () →
    TryM ω E ℓ (PLift (E[Γ] ⊢ x ≡ y : A ()))

def compareIndArgs (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (cmp : TypedCompare ω E Γ)
    {ι : IndSig} (a : IndArgs ζ ℓ n ι) (ps : Subst ζ ℓ ι.nparams n)
    (as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i))
    (h₁ : IndArgsEq E Γ a a)
    (h₂ : IndArgsEq E Γ { a with params := ps, inputs := as } { a with params := ps, inputs := as }) :
    TryM ω E ℓ (PLift (IndArgsEq E Γ a { a with params := ps, inputs := as })) := do
  have hB := (hE.entryWF a.head).block
  let ⟨hp⟩ ← Fin.sequenceLtM fun p hlt =>
    cmp (a.params p) (ps p) (fun _ => (E.get a.head).block.paramType a.levels a.params p)
      (h₁.params p) ((Inductive.paramType_congrLt hB p h₁.params hlt).symm.conv (h₂.params p))
  let ⟨ha⟩ ← Fin.sequenceM fun i => compareHeads hE 512 (a.inputs i) (as i)
  return ⟨⟨rfl, rfl, hp, fun i => by
    have h := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
    exact (ha i).eq ((hB.inputTele i h₁.params).appendCtxWF hΓ) (h₁.inputs i)
      (by simpa using (h₂.inputs i).substitution h.1)⟩⟩

def compareFields (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (cmp : TypedCompare ω E Γ) :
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

def compareTyped (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (fuel : Nat) :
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

def compareRigid (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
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

def checkTypeEq {trial : Bool} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (x y : Expr ζ ℓ n) → E[Γ] ⊢ x typ → E[Γ] ⊢ y typ →
    CheckConvM ω trial E ℓ (Decidable (E[Γ] ⊢ x ≡ y typ))
  | .sort u, .sort v => fun _ _ =>
    pure (decidable_of_iff (u = v)
      ⟨fun h => h ▸ TypeEq.ofDefEq .sortDF, TypeEq.sort_inj hE hΓ⟩)
  | x, y => fun hx hy => do
    let depth := (← get).depth
    if let some ⟨h⟩ ← ExceptT.lift (compareHeads hE depth x y).run then
      return .isTrue (hx.elim fun _ h₁ => hy.elim fun _ h₂ => .ofDefEq (h.eq hΓ h₁ h₂))
    if h : trial then throw (PLift.up h)
    if let some ⟨h⟩ := refuteInd hE hΓ x y then return .isFalse h
    if let some ⟨h⟩ ← ExceptT.lift (compareRigid hE hΓ 512 x y hx hy).run then
      return .isTrue h
    let ⟨((x₁, _), _), h₁, _⟩ := normaliseType hE hΓ x hx
    let ⟨((x₂, _), _), h₂, _⟩ := normaliseType hE hΓ y hy
    return decidable_of_iff (x₁ = x₂)
      ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
        fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩

end Metalean.Checker.SafeFast
