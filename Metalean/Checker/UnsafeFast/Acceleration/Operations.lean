/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rewrite
public import Metalean.Checker.Acceleration.Signature
public import Metalean.Checker.UnsafeFast.Spec

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable {ζ : Sigs}

judgement FEq (E : Env ζ) (a b t : FExpr) : Prop where
  FExpr.Denotes E 0 a ea
  FExpr.Denotes E 0 b eb
  FExpr.Denotes E 0 t et
  E[.nil] ⊢ ea ≡ eb : et
  ──────────────────── intro {ea eb et : Expr ζ 0 0}
  FEq E a b t

theorem FEq.at {E : Env ζ} {a b t : FExpr} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) :
    FEq E a b t →
    ∃ ea eb et : Expr ζ ℓ n,
      FExpr.Denotes E 0 a ea ∧ FExpr.Denotes E 0 b eb ∧
      FExpr.Denotes E 0 t et ∧ E[Γ] ⊢ ea ≡ eb : et := by
  intro ⟨ha, hb, ht, d⟩
  exact ⟨_, _, _, (ha.levelFree ℓ).wkClosed n, (hb.levelFree ℓ).wkClosed n,
    (ht.levelFree ℓ).wkClosed n, (d.instLevel fun p => (p.elim0 : Level ℓ)).wkClosed⟩

abbrev LiteralInput :=
  (F : FEnv) → (ℓ : Nat) → (G : FCtx) → (e : FExpr) → Option { r : FExpr // RedSpec F ℓ G e r }

class Literal (α : Type) where
  sig : IndSig
  type (pos : Nat) : FExpr
  encode (pos : Nat) (x : α) : FExpr
  decode (pos : Nat) (e : FExpr) : Option { x : α // e = encode pos x }
  canonical (pos : Nat) : LiteralInput := fun _ _ _ e =>
    if (decode pos e).isSome then some ⟨e, RedSpec.refl _⟩ else none

variable {α β : Type}

open Acceleration (Signature)

instance [c : Literal α] : Signature Literal α := .result c

instance [c : Literal α] [s : Signature Literal β] : Signature Literal (α → β) := .arg c s

abbrev encoding : Acceleration.Encoding Literal Nat FExpr where
  encode c := c.encode
  decode c := c.decode

abbrev Result (E : Env ζ) (c : Literal α) (p : Nat) (e v : FExpr) : Prop :=
  FEq E e v (c.type p)

inductive Valid (F : FEnv) : {α : Type} → (s : Signature Literal α) → s.Layout Nat → Prop where
  | result {α : Type} {c : Literal α} {p : Nat} :
    (∃ I, F[p]? = some (.inductive c.sig I)) →
    Valid F (.result c) p
  | arg {α β : Type} {c : Literal α} {s : Signature Literal β} {p : Nat} {ps : s.Layout Nat} :
    (∃ I, F[p]? = some (.inductive c.sig I)) →
    Valid F s ps →
    Valid F (.arg c s) (p, ps)

variable (F : FEnv)

structure OpSpec [s : Signature Literal α] (f : α) (ps : s.Layout Nat) (pos : Nat) : Prop where
  valid : Valid F s ps
  opDef : ∃ t v, F[pos]? = some (.def 0 t v)
  eq : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E →
    s.Simulates encoding FExpr.app (Result E) ps (.const pos #[]) f

structure Op [s : Signature Literal α] (f : α) where
  layout : s.Layout Nat
  pos : Nat
  spec : OpSpec F f layout pos

abbrev Reduction (ℓ : Nat) (G : FCtx) :=
  Acceleration.RewriteM (OptionT (CheckM F ℓ)) (RedSpec F ℓ G)

abbrev Action :=
  ∀ (ℓ : Nat) (G : FCtx), Acceleration.RewriteM (CheckM F ℓ) (RedSpec F ℓ G) → Reduction F ℓ G

abbrev Accel := Acceleration.Rules Nat (ι := fun _ => FEntry) (fun E => E.push) Action F

variable {F} {ℓ : Nat}

theorem RedSpec.ofFEq {G : FCtx} {x y : FExpr}
    (h : ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄, FEnv.Denotes F E → EnvWF E → ∃ t, FEq E x y t) :
    RedSpec F ℓ G x y := by
  intro ζ E n Γ e t hS hd he
  have ⟨_, eq⟩ := h hS.env hS.wf
  have ⟨_, _, _, ha, hb, _, d⟩ := eq.at Γ
  obtain rfl := ha.unique hd
  exact ⟨_, hb, Defeq.retype hS.wf hS.ctxWF d he⟩

end Metalean.Checker.UnsafeFast
