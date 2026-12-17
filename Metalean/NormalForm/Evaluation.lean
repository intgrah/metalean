/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Syntax
public import Metalean.Typing.Quot
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs}

structure SingletonCase {ι : IndSig} {E : Env ζ} (η : Head ζ (.inductive ι))
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) : Prop where
  unique : ∀ j, j = c
  fields : IsEmpty (Fin (ι.ctors s c).nfields)
  recursive : IsEmpty (Fin (ι.ctors s c).nrecFields)
  nonstruct : ¬(E.get η).block.IsStructure s c

section
set_option hygiene false
notation:65 E "[" Γ "]" " ⊢ " a:66 " ↝ " b:66 => Step E Γ a b
scoped notation:65 E "[" Γ "]" " ⊢ " a:66 " whnf" => WHNF E Γ a
scoped notation:65 E "[" Γ "]" " ⊢ " a:66 " whne" => WHNE E Γ a
notation:65 E "[" Γ "]" " ⊢ " a:66 " ↠ " b:66 " : " A:lead => HeadReduces E Γ a b A
notation:65 E "[" Γ "]" " ⊢ " a:66 " ⇓ " x:66 " : " A:lead => Normalises E Γ a x A
notation:65 E "[" Γ "]" " ⊢ " a:66 " ⇓ₙₑ " x:66 " : " A:lead => Neutral E Γ a x A
notation:65 E "[" Γ "]" " ⊢ " a:66 " ⇓ᵥ " x:66 " : " A:lead => Canonical E Γ a x A
end

set_option linter.longDeclaration false in
mutual

judgement Step (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  ──────────────────── beta {n} {Γ : Ctx ζ ℓ 0 n} {A a b}
  E[Γ] ⊢ .app (.lam A b) a ↝ b.inst a

  ──────────────────── zeta {n} {Γ : Ctx ζ ℓ 0 n} {A a b}
  E[Γ] ⊢ .letE A a b ↝ b.inst a

  ──────────────────── delta {n k} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const .def k)} {ls}
  E[Γ] ⊢ .const η ls ↝ (E.get η).defValue{ls}.wkClosed

  E[Γ] ⊢ f ↝ f'
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f f' a}
  E[Γ] ⊢ .app f a ↝ .app f' a

  u ≠ .zero
  E[Γ] ⊢ a ↝ a'
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a a'}
  E[Γ] ⊢ .quotLift η u v α r β f h a ↝ .quotLift η u v α r β f h a'

  u ≠ .zero
  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η u u' v α α' r r' β f h a}
  E[Γ] ⊢ .quotLift η u v α r β f h (.quotMk η u' α' r' a) ↝ .app f a

  ──────────────────── quotLiftProp {n} {Γ : Ctx ζ ℓ 0 n} {η v P r β f h q}
  E[Γ] ⊢ .quotLift η .zero v P r β f h q ↝ .app f (Quot.rep η P r q)

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a ↝ a'
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a a'}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a ↝ .recr η s ls u ps ms cs is a'

  (E.get η).block.level{ls} ≠ .zero
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is c ls' ps' fs rs}
  E[Γ] ⊢ .recr η s ls u ps ms cs is (.ctor η s c ls' ps' fs rs) ↝
    (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a whne
  ∀ f, Expr.recr η s ls u ps ms cs is a ≠ h.projTerm η ls ps f a
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a c} (h : (E.get η).block.IsStructure s c)
  E[Γ] ⊢ .recr η s ls u ps ms cs is a ↝
    (E.get η).block.iotaRhs η ls u ps ms cs s c (fun f => h.projTerm η ls ps f a) h.recursive

  (E.get η).block.level{ls} = .zero
  ──────────────────── proofStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a c} (h : (E.get η).block.IsStructure s c)
  E[Γ] ⊢ .recr η s ls u ps ms cs is a ↝
    (E.get η).block.iotaRhs η ls u ps ms cs s c (fun f => h.projTerm η ls ps f a) h.recursive

  (E.get η).block.level{ls} = .zero
  SingletonCase (E := E) η (s := s) c
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  ∀ i, E[Γ] ⊢ js i ⇓ is' i : (E.get η).block.indexType ls s ps js i
  js = ((E.get η).block.ctors s c).targetIndex ls ps fs
  ──────────────────── transport {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a c fs rs js} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a ↝
    (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs

judgement WHNF (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop where

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {u}
  E[Γ] ⊢ .sort u whnf

  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {A B}
  E[Γ] ⊢ .forallE A B whnf

  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {A b}
  E[Γ] ⊢ .lam A b whnf

  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls ps is}
  E[Γ] ⊢ .ind η s ls ps is whnf

  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s c ls ps fs rs}
  E[Γ] ⊢ .ctor η s c ls ps fs rs whnf

  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η u α r}
  E[Γ] ⊢ .quot η u α r whnf

  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η u α r a}
  E[Γ] ⊢ .quotMk η u α r a whnf

  E[Γ] ⊢ a whne
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a}
  E[Γ] ⊢ a whnf

judgement WHNE (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop where

  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  E[Γ] ⊢ .var i whne

  kind ≠ .def
  ──────────────────── const {n k kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind k)} {ls}
  E[Γ] ⊢ .const η ls whne

  E[Γ] ⊢ f whne
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a}
  E[Γ] ⊢ .app f a whne

  u ≠ .zero
  E[Γ] ⊢ a whne
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a}
  E[Γ] ⊢ .quotLift η u v α r β f h a whne

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a whne
  ∀ c (h : (E.get η).block.IsStructure s c), ∃ f, Expr.recr η s ls u ps ms cs is a =
    h.projTerm η ls ps f a
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a whne

  (E.get η).block.level{ls} = .zero
  IsEmpty (Fin (ι.nctors s))
  ──────────────────── empty {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a whne

  (E.get η).block.level{ls} = .zero
  SingletonCase (E := E) η (s := s) c
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  ∀ i, E[Γ] ⊢ js i ⇓ js' i : (E.get η).block.indexType ls s ps js i
  js = ((E.get η).block.ctors s c).targetIndex ls ps fs
  is' ≠ js'
  ──────────────────── mismatch {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a c fs js} {is' js' : Fin (ι.nindices s) → Form E ℓ n .normal}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a whne

judgement HeadReduces (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a whnf
  E[Γ] ⊢ a : A
  ──────────────────── refl {n} {Γ : Ctx ζ ℓ 0 n} {a A}
  E[Γ] ⊢ a ↠ a : A

  E[Γ] ⊢ a₁ ↝ a₂
  E[Γ] ⊢ a₁ ≡ a₂ : A
  E[Γ] ⊢ a₂ ↠ a₃ : A
  ──────────────────── step {n} {Γ : Ctx ζ ℓ 0 n} {a₁ a₂ a₃ A}
  E[Γ] ⊢ a₁ ↠ a₃ : A

judgement Normalises (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Form E ℓ n .normal → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a : A
  E[Γ] ⊢ A ↠ A₀ : .prop
  E[Γ] ⊢ A₀ ⇓ᵥ A' : .prop
  ──────────────────── proof {n} {Γ : Ctx ζ ℓ 0 n} {a A A₀ A'}
  E[Γ] ⊢ a ⇓ .proof A' : A

  u ≠ Level.zero
  E[Γ] ⊢ A ↠ A₀ : .sort u
  E[Γ] ⊢ A₀ ⇓ᵥ A' : .sort u
  E[Γ] ⊢ a ↠ a₀ : A₀
  E[Γ] ⊢ a₀ ⇓ᵥ a' : A₀
  ──────────────────── term {n} {Γ : Ctx ζ ℓ 0 n} {a a₀ A A₀ u A' a'}
  E[Γ] ⊢ a ⇓ a' : A

judgement Neutral (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Form E ℓ n .neutral → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ Γ.get i typ
  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  E[Γ] ⊢ .var i ⇓ₙₑ .var i : Γ.get i

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed typ
  ──────────────────── const {n k kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind k)}
    {ls} (h : kind ≠ .def)
  E[Γ] ⊢ .const η ls ⇓ₙₑ .const η ls h : (E.get η).constType{ls}.wkClosed

  E[Γ] ⊢ f ⇓ₙₑ f' : F
  E[Γ] ⊢ F ↠ .forallE A B : .sort u
  E[Γ] ⊢ a ⇓ a' : A
  E[Γ] ⊢ B.inst a typ
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f f' a a' F A B u}
  E[Γ] ⊢ .app f a ⇓ₙₑ .app f' a' : B.inst a

  u ≠ .zero
  E[Γ] ⊢ α ⇓ α' : .sort u
  E[Γ] ⊢ r ⇓ r' : Quot.relType α
  E[Γ] ⊢ β ⇓ β' : .sort v
  E[Γ] ⊢ f ⇓ f' : .forallE α β.wk
  E[Γ] ⊢ h ⇓ h' : Quot.compatType (E.get η).eqHead v α r β f
  E[Γ] ⊢ a ⇓ₙₑ a' : A
  E[Γ] ⊢ A ≡ .quot η u α r typ
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot}
    {u v α r β f h a α' r' β' f' h' a' A}
  E[Γ] ⊢ .quotLift η u v α r β f h a ⇓ₙₑ .quotLift η u v α' r' β' f' h' a' : β

  (E.get η).block.level{ls} ≠ .zero
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  E[Γ] ⊢ a ⇓ₙₑ a' : A
  E[Γ] ⊢ A ≡ .ind η s ls ps h.indices typ
  E[Γ] ⊢ h.projType η ls ps f a typ
  Expr.recr η s ls u ps ms cs is a = h.projTerm η ls ps f a
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls u ps ms cs is f a ps' a' A} (h : (E.get η).block.IsStructure s c)
  E[Γ] ⊢ .recr η s ls u ps ms cs is a ⇓ₙₑ .proj η h ls ps' f a' : h.projType η ls ps f a

  E[Γ] ⊢ .recr η s ls u ps ms cs is a whne
  (E.get η).block.LargeElim
  u ≠ Level.zero
  ∀ c, ¬(E.get η).block.IsStructure s c
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ t, E[Γ] ⊢ ms t ⇓ ms' t : (E.get η).block.motiveType η ls ps u t
  ∀ t j, E[Γ] ⊢ cs t j ⇓ cs' t j : (E.get η).block.caseFnType η ls ps ms t j
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  E[Γ] ⊢ a ⇓ a' : .ind η s ls ps is
  E[Γ] ⊢ Inductive.motiveResult (ms s) is a typ
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps ms cs is a ps' ms' cs' is' a'}
  E[Γ] ⊢ .recr η s ls u ps ms cs is a ⇓ₙₑ .recr η s ls u ps' ms' cs' is' a' :
    Inductive.motiveResult (ms s) is a

judgement Canonical (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Form E ℓ n .normal → Expr ζ ℓ n → Prop where

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {u}
  E[Γ] ⊢ .sort u ⇓ᵥ .sort u : .sort (.succ u)

  E[Γ] ⊢ A ⇓ A' : .sort u
  E[Γ.snoc A] ⊢ B ⇓ B' : .sort v
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {A B A' B' u v}
  E[Γ] ⊢ .forallE A B ⇓ᵥ .forallE A' B' : .sort (.imax u v)

  E[Γ] ⊢ f : .forallE A B
  E[Γ] ⊢ f whnf
  E[Γ] ⊢ A ⇓ A' : .sort u
  E[Γ.snoc A] ⊢ .app f.wk (.var (Fin.last n)) ⇓ f' : B
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {f A B A' f' u}
  E[Γ] ⊢ f ⇓ᵥ .lam A' f' : .forallE A B

  E[Γ] ⊢ α ⇓ α' : .sort u
  E[Γ] ⊢ r ⇓ r' : Quot.relType α
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η u α r α' r'}
  E[Γ] ⊢ .quot η u α r ⇓ᵥ .quot η u α' r' : .sort u

  u ≠ .zero
  E[Γ] ⊢ α ⇓ α' : .sort u
  E[Γ] ⊢ r ⇓ r' : Quot.relType α
  E[Γ] ⊢ a ⇓ a' : α
  E[Γ] ⊢ .quotMk η u α r a : .quot η u β t
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η u α r a β t α' r' a'}
  E[Γ] ⊢ .quotMk η u α r a ⇓ᵥ .quotMk η u α' r' a' : .quot η u β t

  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls ps is ps' is'}
  E[Γ] ⊢ .ind η s ls ps is ⇓ᵥ .ind η s ls ps' is' : .sort (E.get η).block.level{ls}

  (E.get η).block.level{ls} ≠ .zero
  ∀ j, ¬(E.get η).block.IsStructure s j
  E[Γ] ⊢ .ctor η s c ls ps fs rs : .ind η s ls qs is
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ f, E[Γ] ⊢ fs f ⇓ fs' f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f
  ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps fs rs qs is ps' fs' rs'}
  E[Γ] ⊢ .ctor η s c ls ps fs rs ⇓ᵥ .ctor η s c ls ps' fs' rs' : .ind η s ls qs is

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a : .ind η s ls ps is
  E[Γ] ⊢ a whnf
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ f, E[Γ] ⊢ h.projTerm η ls ps f a ⇓ fs' f : h.projType η ls ps f a
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps is a ps' fs'} (h : (E.get η).block.IsStructure s c)
  E[Γ] ⊢ a ⇓ᵥ .ctor η s c ls ps' fs' (fun r => h.no_recursive.elim r) : .ind η s ls ps is

  E[Γ] ⊢ A whnf
  ∀ D C, A ≠ Expr.forallE D C
  ∀ {ι} (η : Head ζ (.inductive ι)) s ls ps is c,
    A = .ind η s ls ps is → ¬(E.get η).block.IsStructure s c
  E[Γ] ⊢ a whne
  E[Γ] ⊢ a ⇓ₙₑ a' : T
  E[Γ] ⊢ T ≡ A typ
  ∀ u, A = .sort u → E[Γ] ⊢ T ↠ .sort u : .sort (.succ u)
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {A T a a'}
  E[Γ] ⊢ a ⇓ᵥ .ne a' : A

end

end Metalean.Normalisation
