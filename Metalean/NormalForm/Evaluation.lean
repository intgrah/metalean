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

/-- The sort has a unique constructor with no fields and is not a structure. -/
structure SingletonCase (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) : Prop where
  unique : ∀ j, j = c
  fields : IsEmpty (Fin (ι.ctors s c).nfields)
  positive : IsEmpty (Fin (ι.ctors s c).nposFields)
  nonstruct : ¬IsStructure ι s c

section
set_option hygiene false
notation:65 (name := Step.notation) E "[" Γ "]" " ⊢ " a:66 " ↝ " b:66 => Step E Γ a b
scoped notation:65 (name := WHNF.notation) (priority := low)
  E "[" Γ "]" " ⊢ " a:66 " whnf" => WHNF E Γ a
scoped notation:65 (name := WHNE.notation) (priority := low)
  E "[" Γ "]" " ⊢ " a:66 " whne" => WHNE E Γ a
notation:65 (name := HeadReduces.notation) E "[" Γ "]" " ⊢ " a:66 " ↠ " b:66 " : " A:lead =>
    HeadReduces E Γ a b A
notation:65 (name := Normalises.notation) E "[" Γ "]" " ⊢ " a:66 " ⇓ " x:66 " : " A:lead =>
    Normalises E Γ a x A
notation:65 (name := Neutral.notation) E "[" Γ "]" " ⊢ " a:66 " ⇓ₙₑ " x:66 " : " A:lead =>
    Neutral E Γ a x A
notation:65 (name := Canonical.notation) E "[" Γ "]" " ⊢ " a:66 " ⇓ᵥ " x:66 " : " A:lead =>
    Canonical E Γ a x A
notation:65 (name := ChoiceNormalises.notation)
  E "[" Γ "]" " ⊢ " "[" F "; " fd "] " q:66 " ⇓ " x:66 => ChoiceNormalises E Γ F fd q x
end

attribute [scoped term_parser] WHNF.notation WHNE.notation

set_option linter.longDeclaration false in
mutual

/-- `E[Γ] ⊢ a ↝ b` means that `a` evaluates to `b` in one head evaluation step. -/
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

  E[Γ] ⊢ a ↝ a'
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a a'}
  E[Γ] ⊢ .quotLift η u v α r β f h a ↝ .quotLift η u v α r β f h a'

  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η u u' v α α' r r' β f h a}
  E[Γ] ⊢ .quotLift η u v α r β f h (.quotMk η u' α' r' a) ↝ .app f a

  E[Γ] ⊢ a ↝ a'
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {idx a a'}
  E[Γ] ⊢ .proj idx a ↝ .proj idx a'

  f.index = idx
  ──────────────────── projCtor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c} {f : (ι.ctors s c).Field} {idx ls ps as fs rs}
  E[Γ] ⊢ .proj idx (.ctor η s c ls ps as fs rs) ↝ Sum.elim fs rs f

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a ↝ a'
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a a'}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a ↝
    .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a'

  (E.get η).block.level{ls} ≠ .zero
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is c ls' ps' as' fs rs}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is (.ctor η s c ls' ps' as' fs rs) ↝
    (⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩ : Eliminator ζ ℓ n ι).iotaRhs E s c fs rs

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a whne
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a c} (h : IsStructure ι s c)
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a ↝
    (⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩ : Eliminator ζ ℓ n ι).iotaRhs E s c
      (fun f => .proj f.val a) (fun j => .proj ((ι.ctors s c).nfields + j.val) a)

  (E.get η).block.level{ls} = .zero
  ──────────────────── proofStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a c} (h : IsStructure ι s c)
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a ↝
    (⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩ : Eliminator ζ ℓ n ι).iotaRhs E s c
      (fun f => .proj f.val a) (fun j => .proj ((ι.ctors s c).nfields + j.val) a)

  (E.get η).block.level{ls} = .zero
  SingletonCase E η c
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  ∀ i, E[Γ] ⊢ js i ⇓ is' i : (E.get η).block.indexType ls s ps js i
  js = ((E.get η).block.ctors s c).targetIndex ls ps fs
  ──────────────────── transport {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a c fs rs js} {is' : Fin (ι.nindices s) → Nf E ℓ n}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a ↝
    (⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩ : Eliminator ζ ℓ n ι).iotaRhs E s c fs rs

/--
A weak-head form is a sort, product, abstraction, inductive type, constructor,
quotient, quotient class or weak-head neutral term.
-/
judgement WHNF (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Prop where

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {u}
  E[Γ] ⊢ .sort u whnf

  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {A B}
  E[Γ] ⊢ .forallE A B whnf

  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {A b}
  E[Γ] ⊢ .lam A b whnf

  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls ps as is}
  E[Γ] ⊢ .ind η s ls ps as is whnf

  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps as fs rs}
  E[Γ] ⊢ .ctor η s c ls ps as fs rs whnf

  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η u α r}
  E[Γ] ⊢ .quot η u α r whnf

  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η u α r a}
  E[Γ] ⊢ .quotMk η u α r a whnf

  E[Γ] ⊢ a whne
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a}
  E[Γ] ⊢ a whnf

/--
A weak-head neutral term is a variable, a non-unfolding constant or an elimination
that cannot compute at its principal argument.
-/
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

  E[Γ] ⊢ a whne
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a}
  E[Γ] ⊢ .quotLift η u v α r β f h a whne

  E[Γ] ⊢ a whne
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {idx a}
  E[Γ] ⊢ .proj idx a whne

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a whne
  ∀ c, ¬IsStructure ι s c
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a whne

  (E.get η).block.level{ls} = .zero
  IsEmpty (Fin (ι.nctors s))
  ──────────────────── empty {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a whne

  (E.get η).block.level{ls} = .zero
  SingletonCase E η c
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  ∀ i, E[Γ] ⊢ js i ⇓ js' i : (E.get η).block.indexType ls s ps js i
  js = ((E.get η).block.ctors s c).targetIndex ls ps fs
  is' ≠ js'
  ──────────────────── mismatch {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a c fs js} {is' js' : Fin (ι.nindices s) → Nf E ℓ n}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a whne

/--
`E[Γ] ⊢ a ↠ b : A` means that `a` evaluates to the weak-head form `b` at type `A`.
Each step is justified by definitional equality at `A`.
-/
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

/--
`E[Γ] ⊢ a ⇓ x : A` means that `a` normalises to `x` at type `A`.
For a proof, normalising its proposition already determines the result.
-/
judgement Normalises (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Nf E ℓ n → Expr ζ ℓ n → Prop where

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

/--
`E[Γ] ⊢ a ⇓ₙₑ z : A` means that `a` normalises to the neutral form `z` with
synthesised type `A`.
-/
judgement Neutral (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Neu E ℓ n → Expr ζ ℓ n → Prop where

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

  E[Γ] ⊢ α ⇓ α' : .sort u
  E[Γ] ⊢ r ⇓ r' : Quot.relType α
  E[Γ] ⊢ β ⇓ β' : .sort v
  E[Γ] ⊢ f ⇓ f' : .forallE α β.wk
  E[Γ] ⊢ h ⇓ h' : Quot.compatType (E.get η).eqHead v α r β f
  E[Γ] ⊢ a ⇓ₙₑ a' : A
  E[Γ] ⊢ A ≡ .quot η u α r typ
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {u v α r β f h a α' r' β' f' h' a' A}
  E[Γ] ⊢ .quotLift η u v α r β f h a ⇓ₙₑ .quotLift η u v α' r' β' f' h' a' : β

  f.index = idx
  E[Γ] ⊢ a ⇓ₙₑ a' : A
  E[Γ] ⊢ A ↠ .ind η s ls ps as is : .sort u
  E[Γ] ⊢ h.projectionType E ⟨η, ls, ps, as⟩ f a typ
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c} {f : (ι.ctors s c).Field} {idx ls ps as is a a' A u} (h : Projectible ι s c)
  E[Γ] ⊢ .proj idx a ⇓ₙₑ .proj idx a' : h.projectionType E ⟨η, ls, ps, as⟩ f a

  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a whne
  (E.get η).block.LargeElim E
  u ≠ Level.zero
  ∀ c, ¬IsStructure ι s c
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls}
  ∀ i, E[(Γ ++ (E.get η).block.inputTele ls ps i).snoc (as i)] ⊢ preds i ⇓ preds' i : .sort (vs i)
  ∀ i, E[(Γ ++ (E.get η).block.inputTele ls ps i).snoc (as i)] ⊢ sections i ⇓ sections' i : preds i
  ∀ t,
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    E[Γ] ⊢ ms t ⇓ ms' t : F.motiveType t E
  ∀ t c,
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    E[Γ] ⊢ cs t c ⇓ cs' t c : F.caseFnType E t c
  ∀ t c j,
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    E[Γ ++ ((E.get η).block.ctors t c).ordinaryFieldTele ls ps] ⊢
      [F.subst (Subst.wkN _); F.args.posField E t c j] qs t c j ⇓ qs' t c j
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  E[Γ] ⊢ a ⇓ a' : .ind η s ls ps as is
  E[Γ] ⊢ Inductive.motiveResult (ms s) is a typ
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u ps as vs preds sections ms cs qs is a ps' as' preds' sections' ms' cs' qs' is' a'}
  E[Γ] ⊢ .recr η s ls ps as vs preds sections ⟨u, ms, cs, qs⟩ is a ⇓ₙₑ
    .recr η s ls ps' as' vs preds' sections' ⟨u, ms', cs', qs'⟩ is' a' :
    Inductive.motiveResult (ms s) is a

/--
`E[Γ] ⊢ a ⇓ᵥ x : A` normalises a weak-head form at a given type, expanding functions
by application to a fresh variable and structures by projection.
-/
judgement Canonical (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Nf E ℓ n → Expr ζ ℓ n → Prop where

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
  E[Γ] ⊢ .quot η u α r ⇓ᵥ .quot η u α' r' : .sort (.max .one u)

  E[Γ] ⊢ α ⇓ α' : .sort u
  E[Γ] ⊢ r ⇓ r' : Quot.relType α
  E[Γ] ⊢ a ⇓ a' : α
  E[Γ] ⊢ .quotMk η u α r a : .quot η u β t
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η u α r a β t α' r' a'}
  E[Γ] ⊢ .quotMk η u α r a ⇓ᵥ .quotMk η u α' r' a' : .quot η u β t

  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls}
  ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls ps as is ps' as' is'}
  E[Γ] ⊢ .ind η s ls ps as is ⇓ᵥ .ind η s ls ps' as' is' : .sort (E.get η).block.level{ls}

  (E.get η).block.level{ls} ≠ .zero
  ∀ j, ¬IsStructure ι s j
  E[Γ] ⊢ .ctor η s c ls ps as fs rs : .ind η s ls qs bs is
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls}
  ∀ f, E[Γ] ⊢ fs f ⇓ fs' f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f
  ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get η).block.ctors s c).positiveFieldExpr ⟨η, ls, ps, as⟩ fs r
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps as fs rs qs bs is ps' as' fs' rs'}
  E[Γ] ⊢ .ctor η s c ls ps as fs rs ⇓ᵥ .ctor η s c ls ps' as' fs' rs' : .ind η s ls qs bs is

  (E.get η).block.level{ls} ≠ .zero
  E[Γ] ⊢ a : .ind η s ls ps as is
  E[Γ] ⊢ a whnf
  ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
    .sort ((E.get η).block.inputLevels i){ls}
  ∀ f : Fin (ι.ctors s c).nfields, E[Γ] ⊢ .proj f.val a ⇓ fs' f : h.projType E ⟨η, ls, ps, as⟩ f a
  ∀ j : Fin (ι.ctors s c).nposFields, E[Γ] ⊢ .proj ((ι.ctors s c).nfields + j.val) a ⇓ rs' j :
    h.projPositiveType E ⟨η, ls, ps, as⟩ j a
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps as is a ps' as' fs' rs'} (h : IsStructure ι s c)
  E[Γ] ⊢ a ⇓ᵥ .ctor η s c ls ps' as' fs' rs' : .ind η s ls ps as is

  E[Γ] ⊢ A whnf
  ∀ D C, A ≠ Expr.forallE D C
  ∀ {ι} (η : Head ζ (.inductive ι)) s ls ps as is c,
    A = .ind η s ls ps as is → ¬IsStructure ι s c
  E[Γ] ⊢ a whne
  E[Γ] ⊢ a ⇓ₙₑ a' : T
  E[Γ] ⊢ T ≡ A typ
  ∀ u, A = .sort u → E[Γ] ⊢ T ↠ .sort u : .sort (.succ u)
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {A T a a'}
  E[Γ] ⊢ a ⇓ᵥ .ne a' : A

/-- An elimination choice normalises by normalising its data under the field's binders. -/
judgement ChoiceNormalises (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → PosField ζ ℓ n d → FieldElim ζ ℓ n d →
      Form.Choice E ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ n d}
  E[Γ] ⊢ [F; fd] .skip ⇓ .skip

  E[Γ.snoc t] ⊢ [F.subst Subst.wk; fd] q ⇓ q'
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t u} {fd : PosField ζ ℓ (n + 1) d} {q q'}
  E[Γ] ⊢ [F; .pi t u fd] .pi q ⇓ .pi q'

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {t} {is : Subst ζ ℓ (ι.nindices t) n}
  E[Γ] ⊢ [F; .leaf is] .leaf ⇓ .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {i} {xs : Subst ζ ℓ (ι.arity i) n}
  E[Γ] ⊢ [F; .input xs] .input ⇓ .input

  (E.get η).block.RecAllowed E u
  ∀ s,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    E[Γ] ⊢ ms s ⇓ ms' s : G.motiveType s E
  ∀ s c,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    E[Γ] ⊢ cs s c ⇓ cs' s c : G.caseFnType E s c
  ∀ s c j,
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps] ⊢
      [G.subst (Subst.wkN _); G.args.posField E s c j] qs s c j ⇓ qs' s c j
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ [F.subst (Subst.wkN _); args i] es i ⇓ es' i
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es ms' cs' qs' es'}
  E[Γ] ⊢ [F; .nested η ls ps args is] .nested ⟨u, ms, cs, qs⟩ es ⇓ .nested ⟨u, ms', cs', qs'⟩ es'

end

attribute [inherit_doc Step] Step.notation
attribute [inherit_doc WHNF] WHNF.notation
attribute [inherit_doc WHNE] WHNE.notation
attribute [inherit_doc HeadReduces] HeadReduces.notation
attribute [inherit_doc Normalises] Normalises.notation
attribute [inherit_doc Neutral] Neutral.notation
attribute [inherit_doc Canonical] Canonical.notation
attribute [inherit_doc ChoiceNormalises] ChoiceNormalises.notation

end Metalean.Normalisation
