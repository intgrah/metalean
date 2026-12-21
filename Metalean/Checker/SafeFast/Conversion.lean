/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.SafeFast.Equality
public import Metalean.Checker.Shared.Cache
public import Metalean.Checker.Shared.Shape
public import Metalean.Checker.Shared.Normalise
public import Metalean.Control.Decidable

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.SafeFast

open Shared Normalisation Acceleration
open scoped Shared.Cache

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ω : Type}

abbrev Reduct (E : Env ζ) (x : Expr ζ ℓ n) := {y // Step E x y}

structure Memo (E : Env ζ) (ℓ : Nat) where
  steps : Cache.Table (fun p : Σ n, Expr ζ ℓ n => Reduct E p.2) := ∅
  constructors : Cache.Table (fun p : Σ n, Expr ζ ℓ n => Option (Reduct E p.2)) := ∅
  equal : Cache.Table (fun p : Σ n, Expr ζ ℓ n × Expr ζ ℓ n =>
    Nat × Option (PLift (Convertible E p.2.1 p.2.2))) := ∅

abbrev ConvM (ω : Type) (E : Env ζ) (ℓ : Nat) := StateRefT (Memo E ℓ) (ST ω)

variable [Shortcuts E]

def keyOf : Expr ζ ℓ n → UInt64
  | .app f a => mixHash (keyOf f) (hash a)
  | .proj i x => mixHash (hash i) (keyOf x)
  | x => mixHash (hash n) (hash x)

def compact : Expr ζ ℓ n → Bool
  | .app f a => compact f && compact a
  | .proj _ x => compact x
  | .const .. | .var .. | .sort .. => true
  | .ind (ι := ι) _ s .. =>
    ι.nparams == 0 && ι.nnestables == 0 && ι.nindices s == 0
  | .ctor (ι := ι) _ s c .. =>
    ι.nparams == 0 && ι.nnestables == 0 &&
      (ι.ctors s c).nfields == 0 && (ι.ctors s c).nrecFields == 0
  | _ => false

@[inline] def lookupStep {β : (Σ n, Expr ζ ℓ n) → Type}
    (table : Cache.Table β) (key : UInt64) (x : Expr ζ ℓ n) : Option (β ⟨n, x⟩) := do
  let ⟨⟨m, a⟩, r⟩ ← table.get? key
  let ⟨rfl⟩ ← guardProof (n = m)
  let ⟨rfl⟩ ← same x a
  return r

@[inline] def lookupPair {β : (Σ n, Expr ζ ℓ n × Expr ζ ℓ n) → Type}
    (table : Cache.Table β) (key : UInt64) (x y : Expr ζ ℓ n) : Option (β ⟨n, x, y⟩) := do
  let ⟨⟨m, a, b⟩, r⟩ ← table.get? key
  let ⟨rfl⟩ ← guardProof (n = m)
  let ⟨rfl⟩ ← same x a
  let ⟨rfl⟩ ← same y b
  return r

def step? (hE : EnvWF E) (x : Expr ζ ℓ n) : ConvM ω E ℓ (Option (Reduct E x)) := do
  if !compact x then return tryStep hE x
  let key := keyOf x
  if let some r := lookupStep (← get).steps key x then return some r
  let some r := tryStep hE x | return none
  modify fun s => { s with steps := s.steps.insert key ⟨⟨n, x⟩, r⟩ }
  return some r

abbrev TryM (ω : Type) (E : Env ζ) (ℓ : Nat) := OptionT (ConvM ω E ℓ)

abbrev Compute (ω : Type) (E : Env ζ) (ℓ n : Nat) :=
  (x : Expr ζ ℓ n) → TryM ω E ℓ (Reduct E x)

def expose (hE : EnvWF E) (force : Compute ω E ℓ n) : Compute ω E ℓ n
  | .app f a => do
    let ⟨_, h⟩ ← expose hE force f
    return ⟨_, h.frame hE (.app a)⟩
  | .proj i x => do
    guard (!(x matches .ctor ..))
    let ⟨_, h⟩ ← force x
    return ⟨_, h.frame hE (.proj i)⟩
  | .recr η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x => do
    guard (!(x matches .ctor ..))
    let ⟨_, h⟩ ← force x
    let F : Eliminator ζ ℓ n _ := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    return ⟨_, h.frame hE (.recr F s is)⟩
  | _ => failure

def closedCall : Expr ζ ℓ n → Bool
  | .app f a => closedCall f && closedCall a
  | e@(.const ..) | e@(.ind ..) | e@(.ctor ..) => compact e
  | _ => false

def quotElim : Expr ζ ℓ n → Bool
  | .app f _ => quotElim f
  | .quotLift .. | .quotInd .. => true
  | _ => false

def definitionCall : Expr ζ ℓ n → Bool
  | .app f _ => definitionCall f
  | .const (kind := .def) .. => true
  | _ => false

def reduceTowardCtor (hE : EnvWF E) : Compute ω E ℓ n := fun x =>
  (reduceUntil hE (fun c => c matches .ctor ..) 16384 x).getM

def seekCtor (hE : EnvWF E) (force : Compute ω E ℓ n) (x : Expr ζ ℓ n) :
    Nat → Reduct E x → TryM ω E ℓ (Reduct E x)
  | 0 => fun ⟨y, h⟩ => do
    let ⟨z, r⟩ ← reduceTowardCtor hE y
    return ⟨z, h.trans r⟩
  | k + 1 => fun ⟨y, h⟩ => do
    let ⟨z, r⟩ ← expose hE force y <|> (tryStep hE y).getM
    let next : Reduct E x := ⟨z, h.trans r⟩
    if z matches .ctor .. then return next
    seekCtor hE force x k next

def toCtor (hE : EnvWF E) : Nat → Compute ω E ℓ n
  | 0 => reduceTowardCtor hE
  | k + 1 => fun x => do
    let key := keyOf x
    let cache := x matches .app .. | .const ..
    if cache then
      if let some r := lookupStep (← get).constructors key x then return ← r.getM
    let force : Compute ω E ℓ n := fun a => do
      guard (definitionCall a)
      toCtor hE k a
    let r ← OptionT.lift (seekCtor hE force x 32 ⟨x, .refl⟩).run
    if cache then
      modify fun s => { s with constructors := s.constructors.insert key ⟨⟨n, x⟩, r⟩ }
    r.getM

open scoped Shared.Redex in
def singletonStep (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ)) : Compute ω E ℓ n
  | .app f a => do
    let ⟨_, h⟩ ← singletonStep hE cmp f
    return ⟨_, h.frame hE (.app a)⟩
  | .proj i a => do
    let ⟨_, h⟩ ← singletonStep hE cmp a
    return ⟨_, h.frame hE (.proj i)⟩
  | .recr (ι := ι) η s ls ps as vs preds secs ⟨u, ms, cs, qs⟩ is x =>
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, secs, u, ms, cs, qs⟩
    Redex.select (SingletonCase E η (s := s)) (fun c hs => do
      let ⟨hz⟩ ← guardProof ((E.get η).block.level{ls} = .zero)
      let fs : Subst ζ ℓ (ι.ctors s c).nfields n := hs.fields.elim
      let rs : Subst ζ ℓ (ι.ctors s c).nrecFields n := hs.recursive.elim
      let ⟨he⟩ ← cmp (F.args.ind s is) (F.args.ind s (F.targetIndices E s c fs))
      return ⟨F.iotaRhs E s c fs rs, by
        constructor
        intro Γ t hΓ ht
        have ⟨hp, ha, _, _, _, _, _, _, hi, hx⟩ := Defeq.recr_typed (F := F) hE hΓ ht
        have hc := Defeq.ctor_congr (a₁ := F.args) (a₂ := F.args) (s := s) (c := c)
          (fds₁ := fs) (fds₂ := fs) (recFds₁ := rs) (recFds₂ := rs)
          hE (.id hΓ) ⟨rfl, rfl, hp, ha⟩ hs.fields.elim hs.recursive.elim
        have hd := Defeq.indDF (a₁ := F.args) (a₂ := F.args) (s := s) (is₁ := is) (is₂ := is)
          rfl rfl hp ha hi
        have h := he.eq hΓ hd hc.regular.choose_spec
        exact Normalisation.iota (F := F) hE hΓ ht
          (.proofIrrel (by simpa [F, hz, Expr.prop] using hd) hx (.defeqDF h.symm hc))⟩) failure <|> do
      let ⟨_, h⟩ ← singletonStep hE cmp x
      return ⟨_, h.frame hE (.recr F s is)⟩
  | _ => failure

def advance (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ))
    (x y : Expr ζ ℓ n) : ConvM ω E ℓ (Option (Reduct E x)) := do
  if (priorityOf x).1 == 4 then
    if let some r ← (singletonStep hE cmp x).run then return some r
  if y matches .quotMk .. then
    if x matches .quotMk .. then return none
    return reduceUntil hE (fun c => c matches .quotMk ..) 256 x
  if y matches .ctor .. then
    if x matches .ctor .. then return none
    if let some r ← (toCtor hE 8 x).run then return some r
  if quotElim x then
    return reduceUntil hE (!quotElim ·) 256 x
  if (priorityOf x).1 == 4 then
    if let some r ← (expose hE (fun a => do guard (closedCall a); toCtor hE 8 a) x).run then
      return some r
    return reduceUntil hE (fun c => (priorityOf c).1 != 4 || sameDefinition c y) 256 x
  step? hE x

def compareSpine (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ)
  | .app f a, .app g b => do
    let ⟨hf⟩ ← compareSpine hE cmp f g
    if let some ⟨ha⟩ ← OptionT.lift (cmp a b).run then return ⟨hf.app ha⟩
    let some ⟨.forallE A _, hk⟩ := knownType hE f | failure
    let ⟨ha⟩ ← (compareProof hE a b A).getM <|> compareEta hE cmp a b 8 A
    return ⟨hf.appAt hE hk ha⟩
  | f, g => do
    if let some ⟨h⟩ := same f g then return ⟨h ▸ Convertible.refl⟩
    congruent hE cmp f g

def projectionBody {m : Nat} (arity : Nat) : Expr ζ ℓ m → Bool
  | .lam _ b => arity > 0 && projectionBody (arity - 1) b
  | .proj .. => arity > 0
  | _ => false

def appliedProjection (E : Env ζ) (arity : Nat) : Expr ζ ℓ n → Bool
  | .app f _ => appliedProjection E (arity + 1) f
  | .const (kind := .def) η _ => projectionBody arity (E.find η).2.1.defValue
  | _ => false

def matchesReceiver (hE : EnvWF E) (a : Expr ζ ℓ n) : Expr ζ ℓ n → Bool
  | .app (.app _ b) _ =>
    let eq := fun c => keyOf a == keyOf c && (sameDefinition a c || (same a c).isSome)
    eq b || (reduceUntil hE eq 3 b).any fun r => eq r.val
  | _ => false

def alignProjection (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ)
  | .app (.app f a) u, .app (.app g b) v => do
    guard (b matches .app _ (.ctor ..))
    let x := (f.app a).app u
    let y := (g.app b).app v
    let stop := fun z => sameDefinition x z && matchesReceiver hE a z
    let ⟨z, hz⟩ ← (reduceUntil hE stop 128 y).getM
    guard (stop z)
    let ⟨h⟩ ← compareSpine hE cmp z x
    return ⟨(h.step hz).symm hE⟩
  | _, _ => failure

def compareReceiver (cmp : Compare E ℓ n (TryM ω E ℓ)) : Compare E ℓ n (TryM ω E ℓ)
  | .app p x, .app q y => do
    guard (sameDefinition x y && !appliedProjection E 0 x)
    let ⟨h⟩ ← cmp x y
    let ⟨hf⟩ ← cmp p q
    return ⟨hf.app h⟩
  | _, _ => failure

def commonInput (E : Env ζ) : Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | .app _ (.app _ x), .app _ (.app _ y) =>
    sameDefinition x y && !appliedProjection E 0 x && (keyOf x != keyOf y || (same x y).isNone)
  | _, _ => false

def compareProjection (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (probe delta : Compare E ℓ n (TryM ω E ℓ)) : Compare E ℓ n (TryM ω E ℓ)
  | .app f a, .app g b => do
    let congr := fun _ : Unit => do
      let ⟨ha⟩ ← probe a b
      let ⟨hf⟩ ← compareReceiver cmp f g <|> (do guard (appliedProjection E 0 f); probe f g)
      return PLift.up (hf.app ha)
    let x := f.app a
    let y := g.app b
    if keyOf a == keyOf b then
      if commonInput E f g then return ← congr () <|> delta x y
      return ← delta x y <|> congr ()
    alignProjection hE cmp x y <|>
      ((fun ⟨h⟩ => ⟨h.symm hE⟩) <$> alignProjection hE cmp y x) <|>
      congr () <|> delta x y
  | x, y => delta x y

def compareDelta (hE : EnvWF E) (cmp : Compare E ℓ n (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if let some h := Shortcuts.compare (E := E) x y then return h
  if (Shortcuts.refute (E := E) x y).isSome then failure
  let ⟨x', r₁⟩ ← OptionT.mk (step? hE x)
  let ⟨y', r₂⟩ ← OptionT.mk (step? hE y)
  let ⟨h⟩ ← cmp x' y'
  return ⟨((h.symm hE).step r₂).symm hE |>.step r₁⟩

def compareStep (hE : EnvWF E) (cmp : ∀ {m}, Compare E ℓ m (TryM ω E ℓ))
    (probe : Compare E ℓ n (TryM ω E ℓ)) :
    Compare E ℓ n (TryM ω E ℓ) := fun x y => do
  if (priorityOf x).1 < 4 && sameDefinition x y then
    let delta := compareDelta hE cmp
    if appliedProjection E 0 x then return ← compareProjection hE cmp probe delta x y
    return ← compareSpine hE cmp x y <|> delta x y
  if let some r := Shortcuts.compare (E := E) x y then return r
  if (x matches .proj ..) && sameDefinition x y then
    if let some r ← OptionT.lift (congruent hE cmp x y).run then return r
  let right := unfoldRight E x y
  if right then
    if let some ⟨y', r⟩ ← OptionT.lift (advance hE cmp y x) then
      let ⟨h⟩ ← cmp x y'
      return ⟨((h.symm hE).step r).symm hE⟩
  if let some ⟨x', r⟩ ← OptionT.lift (advance hE cmp x y) then
    let ⟨h⟩ ← cmp x' y
    return ⟨h.step r⟩
  if !right then
    if let some ⟨y', r⟩ ← OptionT.lift (advance hE cmp y x) then
      let ⟨h⟩ ← cmp x y'
      return ⟨((h.symm hE).step r).symm hE⟩
  congruent hE cmp x y

def compareHeads (hE : EnvWF E) : Nat → ∀ {m}, Compare E ℓ m (TryM ω E ℓ)
  | 0 => fun _ _ => failure
  | k + 1 => fun x y => do
    let k₁ := keyOf x
    let k₂ := keyOf y
    if k₁ == k₂ then
      if let some ⟨h⟩ := same x y then return ⟨h ▸ Convertible.refl⟩
    let step := fun _ : Unit => compareStep hE (compareHeads hE k)
      (fun a b => if _h : 4 ≤ k then compareHeads hE 4 a b else failure) x y
    if quotElim x || quotElim y then
      return ← step ()
    let key := mixHash k₁ k₂
    let p : Σ n, Expr ζ ℓ n × Expr ζ ℓ n := ⟨_, x, y⟩
    if let some (depth, r) := lookupPair (← get).equal key x y then
      if let some h := r then return h
      if depth ≥ k then failure
    let r ← OptionT.lift (step ()).run
    modify fun s => { s with equal := s.equal.insert key ⟨p, k, r⟩ }
    r.getM
termination_by k => k
decreasing_by all_goals omega

def reduceType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    Nat → (t : Expr ζ ℓ n) → E[Γ] ⊢ t typ → ConvM ω E ℓ {T // E[Γ] ⊢ t ≡ T typ}
  | 0 => fun t ht => pure ⟨t, ht.typeEq⟩
  | k + 1 => fun t ht => do
    if t matches .forallE .. | .sort .. | .ind .. | .quot .. then return ⟨t, ht.typeEq⟩
    let some ⟨t', r⟩ ← step? hE t | return ⟨t, ht.typeEq⟩
    have he : E[Γ] ⊢ t ≡ t' typ := ht.elim fun _ h => .ofDefEq (r.eq hΓ h)
    let ⟨T, hr⟩ ← reduceType hE hΓ k t' he.right
    return ⟨T, he.trans hr⟩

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
  if let some ⟨h⟩ ← (compareHeads hE 512 x y).run then return .isTrue (h.eq hΓ hx hy)
  let r₁ := normalise hE hΓ x t hx
  let r₂ := normalise hE hΓ y t hy
  return decidable_of_iff (r₁.val = r₂.val)
    ⟨fun h => r₁.property.defeq hE hΓ (h.symm ▸ r₂.property),
      fun h => r₁.property.eq_of_defeq hE hΓ h r₂.property⟩

def checkTypeEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (x y : Expr ζ ℓ n)
    (hx : E[Γ] ⊢ x typ) (hy : E[Γ] ⊢ y typ) : ConvM ω E ℓ (Decidable (E[Γ] ⊢ x ≡ y typ)) := do
  if let some ⟨h⟩ := same x y then return .isTrue (h ▸ hx.typeEq)
  let ⟨a, h₁⟩ ← reduceType hE hΓ 32 x hx
  let ⟨b, h₂⟩ ← reduceType hE hΓ 32 y hy
  let d ← go hΓ (a, b) h₁.right h₂.right
  return @decidable_of_decidable_of_iff (E[Γ] ⊢ a ≡ b typ) _ d
    ⟨fun h => h₁.trans (h.trans h₂.symm), fun h => h₁.symm.trans (h.trans h₂)⟩
where
  go {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
      (ts : Expr ζ ℓ n × Expr ζ ℓ n) → E[Γ] ⊢ ts.1 typ → E[Γ] ⊢ ts.2 typ →
      ConvM ω E ℓ (Decidable (E[Γ] ⊢ ts.1 ≡ ts.2 typ))
    | (.forallE A₁ B₁, .forallE A₂ B₂) => fun ht₁ ht₂ => do
      have ⟨ha₁, hb₁⟩ := ht₁.elim fun _ h => h.forallE_inv
      have ⟨ha₂, hb₂⟩ := ht₂.elim fun _ h => h.forallE_inv
      let d ← decideAndM (go hΓ (A₁, A₂) ha₁ ha₂) fun ha =>
        go (hΓ.snoc ha₁) (B₁, B₂) hb₁ (ha.symm.snocConvTy hb₂.typeEq).left
      return @decidable_of_decidable_of_iff ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) _ d
        ⟨fun ⟨ha, hb⟩ => .forallE_congr ha hb, fun h =>
          have ⟨ha, hb, _⟩ := TypeEq.forallE_inj hE hΓ h
          ⟨ha, hb⟩⟩
    | (t₁, t₂) => fun ht₁ ht₂ => do
      if let some ⟨h⟩ ← (compareHeads hE 512 t₁ t₂).run then
        return .isTrue (ht₁.elim fun _ h₁ => ht₂.elim fun _ h₂ => .ofDefEq (h.eq hΓ h₁ h₂))
      if let some ⟨h⟩ := refuteInd hE hΓ t₁ t₂ then return .isFalse h
      let ⟨((x₁, _), _), h₁, _⟩ := normaliseType hE hΓ t₁ ht₁
      let ⟨((x₂, _), _), h₂, _⟩ := normaliseType hE hΓ t₂ ht₂
      return decidable_of_iff (x₁ = x₂)
        ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
          fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩
  termination_by ts => sizeOf ts.1

end Metalean.Checker.SafeFast
