/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Expr
public import Metalean.Syntax.Lookup
public import Metalean.Control.Fin
public import Metalean.Control.Guard

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.SafeFast

variable {ζ : Sigs} {ℓ n : Nat} {ι κ : IndSig}

def sameHead (η : Head ζ (.inductive ι)) (θ : Head ζ (.inductive κ)) :
    Option (PLift (ι = κ)) := do
  let ⟨h⟩ ← guardProof (η.position = θ.position)
  return ⟨Sig.inductive.inj (η.valid.unique (h.symm ▸ θ.valid))⟩

@[inline] def sameArgs {k : Nat} {α : Fin k → Type} {f g : ∀ i, α i}
    (cmp : ∀ i, Option (PLift (f i = g i))) : Option (PLift (f = g)) := do
  if h : k = 0 then return ⟨by subst k; exact Subsingleton.elim _ _⟩
  let ⟨he⟩ ← Fin.sequenceM cmp
  return ⟨funext he⟩

def levelEq (u v : Level ℓ) : Decidable (u = v) :=
  Quotient.recOnSubsingleton₂ u v fun a b =>
    if h : a = b then isTrue (congrArg Quotient.mk' h)
    else decidable_of_iff (a ≈ b) ⟨Quotient.sound, Quotient.exact⟩

def sameLevels {k : Nat} (ls us : Fin k → Level ℓ) : Option (PLift (ls = us)) :=
  sameArgs fun i => do
    let .isTrue h := levelEq (ls i) (us i) | none
    return ⟨h⟩

def sameConst {k₁ k₂ : ConstKind} {l₁ l₂ : Nat} (η : Head ζ (.const k₁ l₁))
    (θ : Head ζ (.const k₂ l₂)) : Option (PLift (k₁ = k₂ ∧ l₁ = l₂)) := do
  let ⟨h⟩ ← guardProof (η.position = θ.position)
  return ⟨Sig.const.inj (η.valid.unique (h.symm ▸ θ.valid))⟩

def same {n : Nat} : (x y : Expr ζ ℓ n) → Option (PLift (x = y))
  | .var i, .var j => do
    let ⟨h⟩ ← guardProof (i = j)
    return ⟨congrArg Expr.var h⟩
  | .sort u, .sort v => do
    let .isTrue h := levelEq u v | none
    return ⟨congrArg Expr.sort h⟩
  | .const η ls, .const θ us => do
    let ⟨⟨rfl, rfl⟩⟩ ← sameConst η θ
    let ⟨he⟩ ← guardProof (η = θ)
    let ⟨hl⟩ ← sameLevels ls us
    return ⟨by rw [he, hl]⟩
  | .ind η s ls ps as is, .ind θ t us qs bs js => do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨hp⟩ ← sameArgs fun i => same (ps i) (qs i)
    let ⟨ha⟩ ← sameArgs fun i => same (as i) (bs i)
    let ⟨hi⟩ ← sameArgs fun i => same (is i) (js i)
    return ⟨by rw [h, hl, hp, ha, hi]⟩
  | .ctor η s c ls ps as fs rs, .ctor θ t d us qs bs gs ss => do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨rfl⟩ ← guardProof (c = d)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨hp⟩ ← sameArgs fun i => same (ps i) (qs i)
    let ⟨ha⟩ ← sameArgs fun i => same (as i) (bs i)
    let ⟨hf⟩ ← sameArgs fun i => same (fs i) (gs i)
    let ⟨hr⟩ ← sameArgs fun i => same (rs i) (ss i)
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
    let ⟨hf⟩ ← same f g
    let ⟨ha⟩ ← same a b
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
  | x, y => guardProof (x = y)

end Metalean.Checker.SafeFast
