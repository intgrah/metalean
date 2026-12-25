/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Control.Fin
public import Metalean.Control.Guard
public import Metalean.Syntax.Lookup
public import Metalean.Syntax.Substitution.Basic

import Metalean.Meta.IfRfl

@[expose] public section

namespace Metalean.Checker.Shared

variable {ζ : Sigs} {ℓ n : Nat}

@[inline] def sameHead {ι κ : IndSig} (η : Head ζ (.inductive ι)) (θ : Head ζ (.inductive κ)) :
    Option (PLift (ι = κ)) := do
  let ⟨h⟩ ← guardProof (η.position = θ.position)
  return ⟨Sig.inductive.inj (η.valid.unique (h.symm ▸ θ.valid))⟩

abbrev Remaining (p : Prop) := Subtype fun _ : UInt32 => p

abbrev Checked (p : Prop) := { k : UInt32 // k ≠ 0 → p }

@[inline] def pack {p : Prop} : Option (Remaining p) → Checked p
  | none => ⟨0, fun h => False.elim (h rfl)⟩
  | some ⟨k, h⟩ => ⟨k, fun _ => h⟩

@[inline] def unpack {p : Prop} (r : Checked p) : Option (Remaining p) :=
  if h : r.val = 0 then none else some ⟨r.val, r.property h⟩

def Cache.unlimited : UInt32 := ~~~0

@[specialize] def allSame {k : Nat} {p : Fin k → Prop} (cmp : ∀ i, UInt32 →
    Option (Remaining (p i)))
    (fuel : UInt32) (j : Nat) (h : ∀ i : Fin k, i.val < j → p i) :
    Checked (∀ i, p i) :=
  if hj : j < k then
    match cmp ⟨j, hj⟩ fuel with
    | none => pack none
    | some ⟨left, he⟩ =>
      allSame cmp left (j + 1) fun i hi =>
        if hi' : i.val = j then (Fin.ext hi' : i = ⟨j, hj⟩) ▸ he else h i (by omega)
  else ⟨fuel, fun _ i => h i (by omega)⟩
termination_by k - j

@[inline] def sameArgs {k : Nat} {α : Fin k → Type} {f g : ∀ i, α i} (fuel : UInt32)
    (cmp : ∀ i, UInt32 → Option (Remaining (f i = g i))) : Option (Remaining (f = g)) := do
  if h : k = 0 then return ⟨fuel, by subst k; exact Subsingleton.elim _ _⟩
  if h : k = 1 then
    have hi : 0 < k := by omega
    let ⟨left, he⟩ ← cmp ⟨0, hi⟩ fuel
    return ⟨left, by subst k; exact funext (Fin.forall_fin_one.mpr he)⟩
  let ⟨left, he⟩ ← unpack (allSame cmp fuel 0 fun _ h => absurd h (Nat.not_lt_zero _))
  return ⟨left, funext he⟩

@[inline] def levelEq {ℓ : @& Nat} (u v : Level ℓ) : Decidable (u = v) :=
  Quotient.recOnSubsingleton₂ u v fun a b =>
    match withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b (fun _ => inferInstance) with
    | .isTrue h => isTrue (congrArg Quotient.mk' h)
    | .isFalse _ => decidable_of_iff (a ≈ b) ⟨Quotient.sound, Quotient.exact⟩

@[inline] def sameLevels {k : Nat} (ls us : @& (Fin k → Level ℓ)) : Option (PLift (ls = us)) := do
  let ⟨_, he⟩ ← sameArgs Cache.unlimited (f := ls) (g := us) fun i fuel => do
    let .isTrue h := levelEq (ls i) (us i) | none
    return ⟨fuel, h⟩
  return ⟨he⟩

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

namespace Cache

structure Cut (p m : Nat) where
  index : Nat
  bound : index ≤ p
  le : p ≤ m

namespace Cut

variable {p m : Nat}

@[inline] def ren (ρ : Cut p m) : Ren p m := fun i =>
  if i.val < ρ.index then i.castLE ρ.le else ⟨i.val + (m - p), by have := ρ.le; omega⟩

@[inline] def liftN (ρ : Cut p m) (k : Nat) : Cut (p + k) (m + k) :=
  ⟨ρ.index, Nat.le_trans ρ.bound (Nat.le_add_right _ _), Nat.add_le_add_right ρ.le k⟩

@[inline] def lift (ρ : Cut p m) := ρ.liftN 1

@[simp] theorem ren_lift (ρ : Cut p m) : ρ.lift.ren = ρ.ren.lift := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Ren.lift_last]
    have := ρ.bound
    have := ρ.le
    apply Fin.ext
    simp [ren, lift, liftN, Nat.not_lt_of_ge ρ.bound]
    omega
  | cast i =>
    rw [Ren.lift_castSucc]
    apply Fin.ext
    simp [ren, lift, liftN]
    split <;> rfl

@[simp] theorem ren_liftN (ρ : Cut p m) (k : Nat) : (ρ.liftN k).ren = ρ.ren.liftN k := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ρ.liftN k).ren_lift.trans (congrArg Ren.lift ih)

theorem ren_initial (h : p ≤ m) : (Cut.mk p le_rfl h).ren = Fin.castLE h := by
  funext i
  simp [ren]

end Cut

@[inline] def guardRemaining (k : UInt32) (p : Prop) [Decidable p] : Option (Remaining p) :=
  if h : p then some ⟨k, h⟩ else none

@[inline] def spend (k : UInt32) : UInt32 :=
  if k == unlimited then k else k - 1

def sameRenamed {ζ : @& Sigs} {ℓ p m : @& Nat} (ρ : @& Cut p m) :
    UInt32 → (a : @& Expr ζ ℓ p) → (b : @& Expr ζ ℓ m) → Checked (a.rename ρ.ren = b)
  | 0, _, _ | 1, _, _ => pack none
  | k, .app f a, .app g b => pack do
    let ⟨k, ha⟩ ← unpack (sameRenamed ρ (spend k) a b)
    let ⟨k, hf⟩ ← unpack (sameRenamed ρ k f g)
    return ⟨k, congr(Expr.app $hf $ha)⟩
  | k, .var i, .var j => pack do
    let ⟨h⟩ ← guardProof (ρ.ren i = j)
    return ⟨spend k, congrArg Expr.var h⟩
  | k, .const η ls, .const θ us => pack do
    let ⟨h⟩ ← sameConst (n := m) η ls θ us
    return ⟨spend k, h⟩
  | k, .sort u, .sort v => pack do
    let ⟨h⟩ ← sameSort (ζ := ζ) (n := m) u v
    return ⟨spend k, h⟩
  | k, .proj i a, .proj j b => pack do
    let ⟨rfl⟩ ← guardProof (i = j)
    let ⟨k, h⟩ ← unpack (sameRenamed ρ (spend k) a b)
    return ⟨k, congrArg (Expr.proj i) h⟩
  | k, .lam A b, .lam C d => pack do
    let ⟨k, ha⟩ ← unpack (sameRenamed ρ (spend k) A C)
    let ⟨k, hb⟩ ← unpack (sameRenamed ρ.lift k b d)
    return ⟨k, by rw [Cut.ren_lift] at hb; exact congr(Expr.lam $ha $hb)⟩
  | k, .forallE A B, .forallE C D => pack do
    let ⟨k, ha⟩ ← unpack (sameRenamed ρ (spend k) A C)
    let ⟨k, hb⟩ ← unpack (sameRenamed ρ.lift k B D)
    return ⟨k, by rw [Cut.ren_lift] at hb; exact congr(Expr.forallE $ha $hb)⟩
  | k, .letE A a b, .letE C c d => pack do
    let ⟨k, ht⟩ ← unpack (sameRenamed ρ (spend k) A C)
    let ⟨k, ha⟩ ← unpack (sameRenamed ρ k a c)
    let ⟨k, hb⟩ ← unpack (sameRenamed ρ.lift k b d)
    return ⟨k, by rw [Cut.ren_lift] at hb; exact congr(Expr.letE $ht $ha $hb)⟩
  | k, .ind η s ls ps as is, .ind θ t us qs bs js => pack do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨k, hi⟩ ← sameArgs (spend k) fun i k => unpack (sameRenamed ρ k (is i) (js i))
    let ⟨k, hp⟩ ← sameArgs k fun i k => unpack (sameRenamed ρ k (ps i) (qs i))
    let ⟨k, ha⟩ ← sameArgs k fun i k => unpack (sameRenamed (ρ.liftN _) k (as i) (bs i))
    return ⟨k, by
      simp only [Cut.ren_liftN] at ha
      rw [Expr.rename, h, hl, hp, ha, hi]⟩
  | k, .ctor η s c ls ps as fs rs, .ctor θ t d us qs bs gs ss => pack do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨rfl⟩ ← guardProof (c = d)
    let ⟨hl⟩ ← sameLevels ls us
    let ⟨k, hf⟩ ← sameArgs (spend k) fun i k => unpack (sameRenamed ρ k (fs i) (gs i))
    let ⟨k, hr⟩ ← sameArgs k fun i k => unpack (sameRenamed ρ k (rs i) (ss i))
    let ⟨k, hp⟩ ← sameArgs k fun i k => unpack (sameRenamed ρ k (ps i) (qs i))
    let ⟨k, ha⟩ ← sameArgs k fun i k => unpack (sameRenamed (ρ.liftN _) k (as i) (bs i))
    return ⟨k, by
      simp only [Cut.ren_liftN] at ha
      rw [Expr.rename, h, hl, hp, ha, hf, hr]⟩
  | k, .recr η s ls ps as vs ds es ⟨u, ms, cs, qs⟩ is x,
      .recr θ t ls' ps' as' vs' ds' es' ⟨v, ms', cs', qs'⟩ js y => pack do
    let ⟨rfl⟩ ← sameHead η θ
    let ⟨h⟩ ← guardProof (η = θ)
    let ⟨rfl⟩ ← guardProof (s = t)
    let ⟨k, hx⟩ ← unpack (sameRenamed ρ (spend k) x y)
    let ⟨hl⟩ ← sameLevels ls ls'
    let ⟨hv⟩ ← sameLevels vs vs'
    let .isTrue hu := levelEq u v | none
    let ⟨k, hi⟩ ← sameArgs k fun i k => unpack (sameRenamed ρ k (is i) (js i))
    let ⟨k, hp⟩ ← sameArgs k fun i k => unpack (sameRenamed ρ k (ps i) (ps' i))
    let ⟨k, ha⟩ ← sameArgs k fun i k => unpack (sameRenamed (ρ.liftN _) k (as i) (as' i))
    let ⟨k, hd⟩ ← sameArgs k fun i k => unpack (sameRenamed (ρ.liftN _).lift k (ds i) (ds' i))
    let ⟨k, he⟩ ← sameArgs k fun i k => unpack (sameRenamed (ρ.liftN _).lift k (es i) (es' i))
    let ⟨k, hm⟩ ← sameArgs k fun i k => unpack (sameRenamed ρ k (ms i) (ms' i))
    let ⟨k, hc⟩ ← sameArgs k fun i k => sameArgs k fun j k =>
      unpack (sameRenamed ρ k (cs i j) (cs' i j))
    let ⟨hq⟩ ← guardProof ((fun i j f => (qs i j f).rename (ρ.ren.liftN _)) = qs')
    return ⟨k, by
      simp only [Cut.ren_lift, Cut.ren_liftN] at ha hd he
      rw [Expr.rename, BlockElim.rename, h, hx, hl, hv, hu, hi, hp, ha, hd, he, hm, hc, hq]⟩
  | k, .quot .., .quot ..
  | k, .quotMk .., .quotMk ..
  | k, .quotLift .., .quotLift ..
  | k, .quotInd .., .quotInd .. => pack (guardRemaining (spend k) _)
  | _, _, _ => pack none

end Cache

@[inline] def same {ζ : @& Sigs} {ℓ n : @& Nat} (x y : @& Expr ζ ℓ n)
    (fuel : UInt32 := Cache.unlimited) : Option (PLift (x = y)) := do
  let ⟨_, h⟩ ← unpack (Cache.sameRenamed ⟨n, le_rfl, le_rfl⟩ fuel x y)
  return ⟨by rw [Cache.Cut.ren_initial] at h; exact x.rename_id.symm.trans h⟩

end Metalean.Checker.Shared
