/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

open Relation

variable {ζ : Sigs}

inductive Frame (ζ : Sigs) (ℓ n : Nat) where
  | app (a : Expr ζ ℓ n)
  | proj (idx : Nat)
  | recr {ι : IndSig} (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n)
  | quotLift (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ) (α r β f h : Expr ζ ℓ n)
  | quotInd (η : Head ζ .init_quot) (l : Level ℓ) (α r β f : Expr ζ ℓ n)

def Frame.plug {ℓ n : Nat} (e : Expr ζ ℓ n) : Frame ζ ℓ n → Expr ζ ℓ n
  | .app a => .app e a
  | .proj idx => .proj idx e
  | .recr F s is => F.apply s is e
  | .quotLift η l₁ l₂ α r β f h => .quotLift η l₁ l₂ α r β f h e
  | .quotInd η l α r β f => .quotInd η l α r β f e

set_option hygiene false in
notation:65 (name := WHRed.notation) E " ⊢ " e₁ " ⤳ " e₂:lead => WHRed E e₁ e₂

/-- `E ⊢ a ⤳ b` means that `a` reduces to `b` in one weak-head step. -/
judgement WHRed (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E ⊢ e₁ ⤳ e₂
  ──────────────────── frame {n} {e₁ e₂ : Expr ζ ℓ n} (K : Frame ζ ℓ n)
  E ⊢ K.plug e₁ ⤳ K.plug e₂

  ──────────────────── beta {n} {t a : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
  E ⊢ .app (.lam t e') a ⤳ e'.inst a

  ──────────────────── zeta {n} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
  E ⊢ .letE t v e' ⤳ e'.inst v

  ──────────────────── delta {n nlevels : Nat} {η : Head ζ (.const .def nlevels)} {ls}
  E ⊢ .const η (n := n) ls ⤳ (E.get η).defValue{ls}.wkClosed

  ──────────────────── proj {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {f : (ι.ctors s c).Field}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {as fs xs}
  E ⊢ .proj f.index (.ctor η s c ls ps as fs xs) ⤳ Sum.elim fs xs f

  ──────────────────── iota {n : Nat} {ι : IndSig}
    {F : Eliminator ζ ℓ n ι}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {posFds : Fin (ι.ctors s c).nposFields → Expr ζ ℓ n}
  E ⊢ F.apply s is (.ctor F.args.head s c ls ps as fds posFds) ⤳
    F.iotaRhs E s c fds posFds

  ──────────────────── quotIota {n : Nat} {η : Head ζ .init_quot}
    {l₁ l₁' l₂ : Level ℓ} {α α' r r' β f h a : Expr ζ ℓ n}
  E ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁' α' r' a) ⤳ f.app a

  ──────────────────── quotIndIota {n : Nat} {η : Head ζ .init_quot}
    {l l' : Level ℓ} {α α' r r' β f a : Expr ζ ℓ n}
  E ⊢ .quotInd η l α r β f (.quotMk η l' α' r' a) ⤳ f.app a

attribute [inherit_doc WHRed] WHRed.notation

/-- `E ⊢ a ⤳* b` means that `a` reduces to `b` in zero or more weak-head steps. -/
def WHRedS (E : Env ζ) {ℓ n : Nat} : Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  ReflTransGen (E ⊢ · ⤳ ·)

@[inherit_doc] notation:65 E " ⊢ " e₁ " ⤳* " e₂:lead => WHRedS E e₁ e₂

theorem WHRedS.frame {E : Env ζ} {ℓ n : Nat} {e₁ e₂ : Expr ζ ℓ n} (K : Frame ζ ℓ n) :
    E ⊢ e₁ ⤳* e₂ →
    E ⊢ K.plug e₁ ⤳* K.plug e₂ :=
  fun h => h.lift K.plug fun _ _ => .frame K

end Metalean
