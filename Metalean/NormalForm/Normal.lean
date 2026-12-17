/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

judgement Scrutinee {n : Nat} (Γ : Ctx ζ ℓ 0 n) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Form E ℓ n .normal)
    (is : Fin (ι.nindices s) → Form E ℓ n .normal) : Form E ℓ n .normal → Prop where

  (E.get η).block.level{ls} ≠ .zero
  ∀ c, ¬(E.get η).block.IsStructure s c
  ──────────────────── neutral {a}
  Scrutinee Γ η s ls ps is (.ne a)

  (E.get η).block.level{ls} = .zero
  ∀ c fs rs, ¬E[Γ] ⊢ .ctor η s c ls (fun p => (ps p).denote Γ) fs rs :
    .ind η s ls (fun p => (ps p).denote Γ) (fun i => (is i).denote Γ)
  ──────────────────── proof
  Scrutinee Γ η s ls ps is (.proof (.ind η s ls ps is))

inductive Rigid {n : Nat} : Form E ℓ n .normal → Prop where
  | ne {z : _} : Rigid (.ne z)
  | quot {η u α r : _} : Rigid (.quot η u α r)
  | ind {ι} {η : Head ζ (.inductive ι)} {s ls ps is} :
    (∀ c, ¬(E.get η).block.IsStructure s c) →
    Rigid (.ind η s ls ps is)

set_option hygiene false in
scoped notation:65 env "[" Γ "]" " ⊢ " x:66 " nf" => Normal (E := env) Γ x

judgement Normal {E : Env ζ} {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {k : Kind} → Form E ℓ n k → Prop where

  E[Γ] ⊢ p nf
  E[Γ] ⊢ p.denote Γ : .prop
  ∃ a, E[Γ] ⊢ a : p.denote Γ
  ──────────────────── proof {n} {Γ : Ctx ζ ℓ 0 n} {p}
  E[Γ] ⊢ .proof p nf

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {u}
  E[Γ] ⊢ .sort u nf

  E[Γ] ⊢ a nf
  E[Γ.snoc (a.denote Γ)] ⊢ b nf
  ──────────────────── forallE {n} {Γ : Ctx ζ ℓ 0 n} {a b}
  E[Γ] ⊢ .forallE a b nf

  E[Γ] ⊢ a nf
  E[Γ.snoc (a.denote Γ)] ⊢ b nf
  u ≠ Level.zero
  E[Γ] ⊢ A : .sort u
  E[Γ] ⊢ (Form.lam a b).denote Γ : A
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {a b A u}
  E[Γ] ⊢ .lam a b nf

  ∀ p, E[Γ] ⊢ ps p nf
  ∀ i, E[Γ] ⊢ is i nf
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls ps is}
  E[Γ] ⊢ .ind η s ls ps is nf

  (E.get η).block.level{ls} ≠ .zero
  ∀ p, E[Γ] ⊢ ps p nf
  ∀ f, E[Γ] ⊢ fs f nf
  ∀ r, E[Γ] ⊢ rs r nf
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps fs rs}
  E[Γ] ⊢ .ctor η s c ls ps fs rs nf

  E[Γ] ⊢ α nf
  E[Γ] ⊢ r nf
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η u α r}
  E[Γ] ⊢ .quot η u α r nf

  u ≠ .zero
  E[Γ] ⊢ α nf
  E[Γ] ⊢ r nf
  E[Γ] ⊢ a nf
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η u α r a}
  E[Γ] ⊢ .quotMk η u α r a nf

  E[Γ] ⊢ a nf
  E[Γ] ⊢ d nf
  Rigid d ∨ ∃ v, d = .sort v
  u ≠ Level.zero
  E[Γ] ⊢ d.denote Γ : .sort u
  E[Γ] ⊢ a.denote Γ : d.denote Γ
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a d u}
  E[Γ] ⊢ .ne a nf

  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  E[Γ] ⊢ .var i nf

  ──────────────────── const {n} {Γ : Ctx ζ ℓ 0 n} {k kind} {η : Head ζ (.const kind k)} {ls h}
  E[Γ] ⊢ .const η ls h nf

  E[Γ] ⊢ f nf
  E[Γ] ⊢ a nf
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a}
  E[Γ] ⊢ .app f a nf

  ∀ p, E[Γ] ⊢ ps p nf
  E[Γ] ⊢ a nf
  (E.get η).block.level{ls} ≠ .zero
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s c}
    {h : (E.get η).block.IsStructure s c} {ls ps f a}
  E[Γ] ⊢ .proj η h ls ps f a nf

  u ≠ .zero
  (E.get η).block.LargeElim
  ∀ p, E[Γ] ⊢ ps p nf
  ∀ t, E[Γ] ⊢ ms t nf
  ∀ t c, E[Γ] ⊢ cs t c nf
  ∀ i, E[Γ] ⊢ is i nf
  E[Γ] ⊢ a nf
  Scrutinee Γ η s ls ps is a
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a nf

  u ≠ .zero
  v ≠ .zero
  E[Γ] ⊢ α nf
  E[Γ] ⊢ r nf
  E[Γ] ⊢ β nf
  E[Γ] ⊢ f nf
  E[Γ] ⊢ h nf
  E[Γ] ⊢ a nf
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a}
  E[Γ] ⊢ .quotLift η u v α r β f h a nf

end Metalean.Normalisation
