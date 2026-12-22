/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Intrinsic.Conversion
public import Metalean.Checker.Shared.TypedSubst
public import Metalean.Control.Fin
public import Metalean.Control.Guard

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.SafeFast

open Shared

variable {ζ : Sigs} {ℓ n : Nat}

@[specialize] def allSame {k : Nat} {p : Fin k → Prop} (cmp : ∀ i, Option (PLift (p i)))
    (j : Nat) (h : ∀ i : Fin k, i.val < j → p i) : Option (PLift (∀ i, p i)) := do
  if hj : j < k then
    let ⟨he⟩ ← cmp ⟨j, hj⟩
    allSame cmp (j + 1) fun i hi =>
      if hi' : i.val = j then (Fin.ext hi' : i = ⟨j, hj⟩) ▸ he else h i (by omega)
  else return ⟨fun i => h i (by omega)⟩
termination_by k - j

@[inline] def sameArgs {k : Nat} {α : Fin k → Type} {f g : ∀ i, α i}
    (cmp : ∀ i, Option (PLift (f i = g i))) : Option (PLift (f = g)) := do
  if h : k = 0 then return ⟨by subst k; exact Subsingleton.elim _ _⟩
  if h : k = 1 then
    have hi : 0 < k := by omega
    let ⟨he⟩ ← cmp ⟨0, hi⟩
    return ⟨by subst k; exact funext (Fin.forall_fin_one.mpr he)⟩
  let ⟨he⟩ ← allSame cmp 0 fun _ h => absurd h (Nat.not_lt_zero _)
  return ⟨funext he⟩

@[inline] def levelEq {ℓ : @& Nat} (u v : Level ℓ) : Decidable (u = v) :=
  Quotient.recOnSubsingleton₂ u v fun a b =>
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b (fun _ => inferInstance) with
    | .isTrue h => isTrue (congrArg Quotient.mk' h)
    | .isFalse _ => decidable_of_iff (a ≈ b) ⟨Quotient.sound, Quotient.exact⟩

@[inline] def sameLevels {k : Nat} (ls us : @& (Fin k → Level ℓ)) : Option (PLift (ls = us)) :=
  sameArgs fun i => do
    let .isTrue h := levelEq (ls i) (us i) | none
    return ⟨h⟩

@[inline] def sameConst {k₁ k₂ : ConstKind} {l₁ l₂ : Nat}
    (η : Head ζ (.const k₁ l₁)) (ls : Fin l₁ → Level ℓ)
    (θ : Head ζ (.const k₂ l₂)) (us : Fin l₂ → Level ℓ) :
    Option (PLift (Expr.const (n := n) η ls = .const θ us)) := do
  let ⟨h⟩ ← guardProof (η.position = θ.position)
  by
    obtain ⟨rfl, rfl⟩ := Sig.const.inj (η.valid.unique (h.symm ▸ θ.valid))
    have he : η = θ := (Head.mk.injEq ..).mpr h
    exact (sameLevels ls us).map fun ⟨hl⟩ => ⟨by rw [he, hl]⟩

@[inline] def sameSort (u v : Level ℓ) :
    Option (PLift (Expr.sort (ζ := ζ) (n := n) u = .sort v)) := do
  let .isTrue h := levelEq u v | none
  return ⟨congrArg Expr.sort h⟩

def same {ζ : @& Sigs} {ℓ n : @& Nat} : (x y : @& Expr ζ ℓ n) → Option (PLift (x = y))
  | .var i, .var j => do
    let ⟨h⟩ ← guardProof (i = j)
    return ⟨congrArg Expr.var h⟩
  | .sort u, .sort v => sameSort u v
  | .const η ls, .const θ us => sameConst η ls θ us
  | .ind η s ls ps as is, .ind θ t us qs bs js => do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨hi⟩ ← sameArgs fun i => same (is i) (js i)
    let ⟨hp⟩ ← sameArgs fun i => same (ps i) (qs i)
    let ⟨ha⟩ ← sameArgs fun i => same (as i) (bs i)
    return ⟨by rw [h, hl, hp, ha, hi]⟩
  | .ctor η s c ls ps as fs rs, .ctor θ t d us qs bs gs ss => do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨rfl⟩ ← guardProof (c = d)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨hf⟩ ← sameArgs fun i => same (fs i) (gs i)
    let ⟨hr⟩ ← sameArgs fun i => same (rs i) (ss i)
    let ⟨hp⟩ ← sameArgs fun i => same (ps i) (qs i)
    let ⟨ha⟩ ← sameArgs fun i => same (as i) (bs i)
    return ⟨by rw [h, hl, hp, ha, hf, hr]⟩
  | .recr η s ls ps as vs ds es ⟨u, ms, cs, qs⟩ is x,
    .recr θ t ls' ps' as' vs' ds' es' ⟨v, ms', cs', qs'⟩ js y => do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨hx⟩ ← same x y
    let ⟨hl⟩ ← sameLevels ls ls'
    let ⟨hv⟩ ← sameLevels vs vs'
    let .isTrue hu := levelEq u v | none
    let ⟨hi⟩ ← sameArgs fun i => same (is i) (js i)
    let ⟨hp⟩ ← sameArgs fun i => same (ps i) (ps' i)
    let ⟨ha⟩ ← sameArgs fun i => same (as i) (as' i)
    let ⟨hd⟩ ← sameArgs fun i => same (ds i) (ds' i)
    let ⟨he⟩ ← sameArgs fun i => same (es i) (es' i)
    let ⟨hm⟩ ← sameArgs fun i => same (ms i) (ms' i)
    let ⟨hc⟩ ← sameArgs fun i => sameArgs fun j => same (cs i j) (cs' i j)
    let ⟨hq⟩ ← guardProof (qs = qs')
    return ⟨by rw [h, hx, hl, hv, hu, hi, hp, ha, hd, he, hm, hc, hq]⟩
  | .letE A a b, .letE B c d => do
    let ⟨ht⟩ ← same A B
    let ⟨ha⟩ ← same a c
    let ⟨hb⟩ ← same b d
    return ⟨congr(Expr.letE $ht $ha $hb)⟩
  | .app f a, .app g b => do
    let ⟨ha⟩ ← same a b
    let ⟨hf⟩ ← same f g
    return ⟨congr(Expr.app $hf $ha)⟩
  | .lam A b, .lam C d => do
    let ⟨ha⟩ ← same A C
    let ⟨hb⟩ ← same b d
    return ⟨congr(Expr.lam $ha $hb)⟩
  | .forallE A B, .forallE C D => do
    let ⟨ha⟩ ← same A C
    let ⟨hb⟩ ← same B D
    return ⟨congr(Expr.forallE $ha $hb)⟩
  | .proj i a, .proj j b => do
    let ⟨rfl⟩ ← guardProof (i = j)
    let ⟨h⟩ ← same a b
    return ⟨congrArg (Expr.proj i) h⟩
  | .quot .., .quot ..
  | .quotMk .., .quotMk ..
  | .quotLift .., .quotLift ..
  | .quotInd .., .quotInd .. => guardProof _
  | _, _ => none

namespace Cache

def sameRenamed {ζ : @& Sigs} {ℓ p m : @& Nat} (ρ : @& Ren p m) :
    (a : @& Expr ζ ℓ p) → (b : @& Expr ζ ℓ m) → Option (PLift (a.rename ρ = b))
  | .app f a, .app g b => do
    let ⟨ha⟩ ← sameRenamed ρ a b
    let ⟨hf⟩ ← sameRenamed ρ f g
    return ⟨congr(Expr.app $hf $ha)⟩
  | .var i, .var j => do
    let ⟨h⟩ ← guardProof (ρ i = j)
    return ⟨congrArg Expr.var h⟩
  | .const η ls, .const θ us => sameConst η ls θ us
  | .sort u, .sort v => sameSort u v
  | .proj i a, .proj j b => do
    let ⟨rfl⟩ ← guardProof (i = j)
    let ⟨h⟩ ← sameRenamed ρ a b
    return ⟨congrArg (Expr.proj i) h⟩
  | .lam A b, .lam C d => do
    let ⟨ha⟩ ← sameRenamed ρ A C
    let ⟨hb⟩ ← sameRenamed ρ.lift b d
    return ⟨congr(Expr.lam $ha $hb)⟩
  | .forallE A B, .forallE C D => do
    let ⟨ha⟩ ← sameRenamed ρ A C
    let ⟨hb⟩ ← sameRenamed ρ.lift B D
    return ⟨congr(Expr.forallE $ha $hb)⟩
  | .letE A a b, .letE C c d => do
    let ⟨ht⟩ ← sameRenamed ρ A C
    let ⟨ha⟩ ← sameRenamed ρ a c
    let ⟨hb⟩ ← sameRenamed ρ.lift b d
    return ⟨congr(Expr.letE $ht $ha $hb)⟩
  | .ind η s ls ps as is, .ind θ t us qs bs js => do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨hi⟩ ← sameArgs fun i => sameRenamed ρ (is i) (js i)
    let ⟨hp⟩ ← sameArgs fun i => sameRenamed ρ (ps i) (qs i)
    let ⟨ha⟩ ← sameArgs fun i => sameRenamed (ρ.liftN _) (as i) (bs i)
    return ⟨by rw [Expr.rename, h, hl, hp, ha, hi]⟩
  | a, b => do
    guard (a.ctorIdx == b.ctorIdx)
    let ⟨a', h⟩ := Source.rename ρ a
    let ⟨he⟩ ← same a' b
    return ⟨h.symm.trans he⟩

def sameRead {m : Nat} (h : m ≤ n) (a : Expr ζ ℓ m) (b : Expr ζ ℓ n) :
    Option (PLift (Slot.read h a = b)) := do
  if he : m = n then
    let ⟨hab⟩ ← same (he ▸ a) b
    return ⟨by rw [Slot.read, dite_eq_left he]; exact hab⟩
  let ⟨hab⟩ ← sameRenamed (Fin.castLE h) a b
  return ⟨(Slot.read_eq _ _).trans hab⟩

end Cache

end Metalean.Checker.SafeFast
