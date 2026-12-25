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

variable {ζ : Sigs}

syntax:65 (name := Defeq.notation) term:66 "[" term "]" " ⊢ " term:51
    (" ≡ " term:51)? " : " term:lead : term

set_option hygiene false in
macro_rules
  | `($E[$Γ] ⊢ $e₁ ≡ $e₂ : $t) => `(Defeq $E $Γ $e₁ $e₂ $t)
  | `($E[$Γ] ⊢ $e : $t) => `(Defeq $E $Γ $e $e $t)

set_option hygiene false in
notation:65 (name := ChoiceEq.notation)
  E "[" Γ "]" " ⊢ " "[" F₁ "; " fd₁ "] " q₁:66 " ≡ " "[" F₂ "; " fd₂ "] " q₂:66 =>
  ChoiceEq E Γ F₁ F₂ fd₁ fd₂ q₁ q₂

set_option linter.longDeclaration false in
mutual

/--
`E[Γ] ⊢ a ≡ b : A` means that `a` and `b` are definitionally equal at `A`.
Typing is the diagonal: `E[Γ] ⊢ a : A` means `E[Γ] ⊢ a ≡ a : A`.
Regularity ensures that the common type `A` inhabits a sort.
-/
judgement Defeq (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ Γ.get v : .sort l
  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {v : Var n} {l}
  E[Γ] ⊢ .var v : Γ.get v

  E[Γ] ⊢ e₁ ≡ e₂ : t
  ──────────────────── symm {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}
  E[Γ] ⊢ e₂ ≡ e₁ : t

  E[Γ] ⊢ e₁ ≡ e₂ : t
  E[Γ] ⊢ e₂ ≡ e₃ : t
  ──────────────────── trans {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t}
  E[Γ] ⊢ e₁ ≡ e₃ : t

  ──────────────────── sortDF {n} {Γ : Ctx ζ ℓ 0 n} {l}
  E[Γ] ⊢ .sort l : .sort (.succ l)

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l
  ──────────────────── constDF {n nlevels kind} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const kind nlevels)} {ls l}
  E[Γ] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
    (E.get a₁.head).block.paramType a₁.levels a₁.params p
  ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
    a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
    (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i
  ──────────────────── indDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s is₁ is₂}
  E[Γ] ⊢ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (E.get a₁.head).block.level{a₁.levels}

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
    (E.get a₁.head).block.paramType a₁.levels a₁.params p
  ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
    a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
  ∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f :
    ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fds₁ f
  ∀ f, E[Γ] ⊢ posFds₁ f ≡ posFds₂ f :
    ((E.get a₁.head).block.ctors s c).positiveFieldExpr a₁ fds₁ f
  ∀ f, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fds₁ f ≡
    ((E.get a₂.head).block.ctors s c).ordinaryFieldExpr a₂.levels a₂.params fds₂ f :
      .sort (fieldLevels f)
  ∀ f, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).positiveFieldExpr a₁ fds₁ f ≡
    ((E.get a₂.head).block.ctors s c).positiveFieldExpr a₂ fds₂ f : .sort (posFieldLevels f)
  E[Γ] ⊢ a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁) ≡
    a₂.ind s (((E.get a₂.head).block.ctors s c).targetIndex a₂.levels a₂.params fds₂) :
      .sort (E.get a₁.head).block.level{a₁.levels}
  ──────────────────── ctorDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c fds₁ fds₂ posFds₁ posFds₂}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {posFieldLevels : Fin (ι.ctors s c).nposFields → Level ℓ}
  E[Γ] ⊢ a₁.ctor s c fds₁ posFds₁ ≡ a₂.ctor s c fds₂ posFds₂ :
    a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁)

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
    (E.get a₁.head).block.paramType a₁.levels a₁.params p
  ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
    a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
  E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices
  E[Γ] ⊢ h.projectionType E a₁ f maj₁ ≡ h.projectionType E a₂ f maj₂ : .sort u
  ──────────────────── projDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c f maj₁ maj₂ u} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (CtorSig.Field.index f) maj₁ ≡ .proj (CtorSig.Field.index f) maj₂ :
    h.projectionType E a₁ f maj₁

  ∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p
  ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
    a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}
  ∀ i, E[Γ] ⊢ fs i : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs i
  ∀ j, E[Γ] ⊢ xs j : ((E.get a.head).block.ctors s c).positiveFieldExpr a fs j
  E[Γ] ⊢ h.projectionType E a f (a.ctor s c fs xs) : .sort u
  E[Γ] ⊢ .proj (CtorSig.Field.index f) (a.ctor s c fs xs) :
    h.projectionType E a f (a.ctor s c fs xs)
  E[Γ] ⊢ Sum.elim fs xs f : h.projectionType E a f (a.ctor s c fs xs)
  ──────────────────── projCtor {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c f fs xs u} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (CtorSig.Field.index f) (a.ctor s c fs xs) ≡ Sum.elim fs xs f :
    h.projectionType E a f (a.ctor s c fs xs)

  F₁.args.head = F₂.args.head
  F₁.args.levels = F₂.args.levels
  ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
    (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p
  ∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
    F₁.args.inputs i ≡ F₂.args.inputs i :
      .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}
  F₁.predLevels = F₂.predLevels
  ∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)] ⊢ F₁.predicates i ≡ F₂.predicates i : .sort (F₁.predLevels i)
  ∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i
  F₁.level = F₂.level
  (E.get F₁.args.head).block.RecAllowed E F₁.level
  ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E
  ∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c
  ∀ s c j,
    E[Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params] ⊢
    [F₁.subst (Subst.wkN _); F₁.args.posField E s c j] F₁.choices s c j ≡
    [F₂.subst (Subst.wkN _); F₂.args.posField E s c j] F₂.choices s c j
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
    (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i
  E[Γ] ⊢ maj₁ ≡ maj₂ : F₁.args.ind s is₁
  E[Γ] ⊢ Inductive.motiveResult (F₁.motive s) is₁ maj₁ ≡
    Inductive.motiveResult (F₂.motive s) is₂ maj₂ : .sort F₁.level
  ──────────────────── recrDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {s is₁ is₂ maj₁ maj₂}
  E[Γ] ⊢ F₁.apply s is₁ maj₁ ≡ F₂.apply s is₂ maj₂ :
    Inductive.motiveResult (F₁.motive s) is₁ maj₁

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t'
  E[Γ] ⊢ a₁ ≡ a₂ : t
  E[Γ] ⊢ t'.inst a₁ ≡ t'.inst a₂ : .sort l₂
  ──────────────────── appDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ f₁ f₂ a₁ a₂ t t'}
  E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t' : .sort l₂
  E[Γ.snoc t₂] ⊢ t' : .sort l₂
  E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t'
  E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t'
  ──────────────────── lamDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ e₁' e₂' t'}
  E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t'

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂
  E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' : .sort l₂
  ──────────────────── forallEDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'}
  E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂)

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ] ⊢ e₁ ≡ e₂ : t₁
  ──────────────────── defeqDF {n} {Γ : Ctx ζ ℓ 0 n} {l e₁ e₂ t₁ t₂}
  E[Γ] ⊢ e₁ ≡ e₂ : t₂

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ.snoc t] ⊢ e' : t'
  E[Γ] ⊢ e : t
  E[Γ] ⊢ t'.inst e : .sort l₂
  E[Γ] ⊢ e'.inst e : t'.inst e
  ──────────────────── beta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t e' t'}
  E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e

  E[Γ] ⊢ t : .sort l₁
  E[Γ] ⊢ v : t
  E[Γ] ⊢ r : .sort l₂
  E[Γ] ⊢ e'.inst v : r
  ──────────────────── zeta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t v r e'}
  E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ.snoc t] ⊢ t.wk : .sort l₁
  E[Γ.snoc t] ⊢ e.wk : .forallE t.wk (t'.wkFrom n)
  E[Γ] ⊢ e : .forallE t t'
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t t'}
  E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t'

  ∀ p, E[Γ] ⊢ a.params p :
    (E.get a.head).block.paramType a.levels a.params p
  ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
    a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}
  E[Γ] ⊢ maj : a.ind s is
  E[Γ] ⊢ h.rebuildTerm a maj : a.ind s is
  ──────────────────── etaStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c is maj}
    (h : IsStructure ι s c)
  E[Γ] ⊢ h.rebuildTerm a maj ≡ maj : a.ind s is

  E[Γ] ⊢ p : .prop
  E[Γ] ⊢ h₁ : p
  E[Γ] ⊢ h₂ : p
  ──────────────────── proofIrrel {n} {Γ : Ctx ζ ℓ 0 n} {p h₁ h₂}
  E[Γ] ⊢ h₁ ≡ h₂ : p

  (E.get F.args.head).block.LargeElim E
  ∀ p, E[Γ] ⊢ F.args.params p :
    (E.get F.args.head).block.paramType F.args.levels F.args.params p
  ∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
    F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}
  ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊢ F.predicates i : .sort (F.predLevels i)
  ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊢ F.sections i : F.predicates i
  ∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E
  ∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c
  ∀ s c j,
    E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊢
    [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j ≡
    [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j
  ∀ f, E[Γ] ⊢ fds f :
    ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fds f
  ∀ f, E[Γ] ⊢ posFds f :
    ((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fds f
  E[Γ] ⊢ F.iotaType E s c fds posFds : .sort F.level
  E[Γ] ⊢ F.iotaLhs E s c fds posFds : F.iotaType E s c fds posFds
  E[Γ] ⊢ F.iotaRhs E s c fds posFds : F.iotaType E s c fds posFds
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F : Eliminator ζ ℓ n ι} {s c fds posFds}
  E[Γ] ⊢ F.iotaLhs E s c fds posFds ≡ F.iotaRhs E s c fds posFds : F.iotaType E s c fds posFds

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  ──────────────────── quotDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂}
  E[Γ] ⊢ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort (.max .one l)

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ a₁ ≡ a₂ : α₁
  ──────────────────── quotMkDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ a₁ a₂}
  E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk
  E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁
  ──────────────────── quotLiftDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
  E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
    .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁
  E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁
  E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop
  ──────────────────── quotIndDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
  E[Γ] ⊢ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

  E[Γ] ⊢ α : .sort l₁
  E[Γ] ⊢ r : Quot.relType α
  E[Γ] ⊢ β : .sort l₂
  E[Γ] ⊢ f : .forallE α β.wk
  E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f
  E[Γ] ⊢ a : α
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β
  E[Γ] ⊢ .app f a : β
  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α r β f h a}
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u
  E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed :
    (E.get η).constType{ls}.wkClosed
  ──────────────────── delta {n nlevels : Nat} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const .def nlevels)} {ls u}
  E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
    (E.get η).constType{ls}.wkClosed

/-- The two eliminators make equal choices for positive fields of the same shape. -/
judgement ChoiceEq (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} →
    Eliminator ζ ℓ n ι → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → PosField ζ ℓ n d → PosField ζ ℓ n d →
    FieldElim ζ ℓ n d → FieldElim ζ ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}
    {fd₁ fd₂ : PosField ζ ℓ n d}
  E[Γ] ⊢ [F₁; fd₁] .skip ≡ [F₂; fd₂] .skip

  E[Γ.snoc t₁] ⊢ [F₁.subst Subst.wk; b₁] q₁ ≡ [F₂.subst Subst.wk; b₂] q₂
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}
    {t₁ t₂ u} {b₁ b₂ : PosField ζ ℓ (n + 1) d} {q₁ q₂}
  E[Γ] ⊢ [F₁; .pi t₁ u b₁] .pi q₁ ≡ [F₂; .pi t₂ u b₂] .pi q₂

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {s} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
  E[Γ] ⊢ [F₁; .leaf is₁] .leaf ≡ [F₂; .leaf is₂] .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {i} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n}
  E[Γ] ⊢ [F₁; .input xs₁] .input ≡ [F₂; .input xs₂] .input

  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢
    [F₁.subst (Subst.wkN _); args₁ i] es₁ i ≡
    [F₂.subst (Subst.wkN _); args₂ i] es₂ i
  (E.get η).block.RecAllowed E u
  ∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s :
    (Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁,
        mins₁, qs₁⟩).motiveType s E
  ∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
    (Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁,
        mins₁, qs₁⟩).caseFnType E s c
  ∀ s c j,
    let G₁ := Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, mins₁, qs₁⟩
    let G₂ := Eliminator.ofLiftings η ls ps₂
      (fun i => (args₂ i).interpret E (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, mins₂, qs₂⟩
    E[Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps₁] ⊢
      [G₁.subst (Subst.wkN _); G₁.args.posField E s c j] qs₁ s c j ≡
      [G₂.subst (Subst.wkN _); G₂.args.posField E s c j] qs₂ s c j
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args₁ args₂ : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps₁ ps₂} {is₁ is₂ : Subst ζ ℓ (κ.nindices t) n} {u ms₁ ms₂ mins₁ mins₂ qs₁ qs₂ es₁ es₂}
  E[Γ] ⊢
    [F₁; .nested η ls ps₁ args₁ is₁] .nested ⟨u, ms₁, mins₁, qs₁⟩ es₁ ≡
    [F₂; .nested η ls ps₂ args₂ is₂] .nested ⟨u, ms₂, mins₂, qs₂⟩ es₂

end

attribute [inherit_doc Defeq] Defeq.notation
attribute [inherit_doc ChoiceEq] ChoiceEq.notation

namespace Defeq

@[app_unexpander Defeq]
meta def unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $e₁ $e₂ $t) =>
    if e₁ == e₂ then
      `($E[$Γ] ⊢ $e₁ : $t)
    else
      `($E[$Γ] ⊢ $e₁ ≡ $e₂ : $t)
  | _ => throw ()

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}

theorem left :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₁ : t :=
  fun h => h.trans h.symm

theorem right :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ e₂ : t :=
  fun h => h.symm.trans h

end Defeq

section

variable {E : Env ζ} {ℓ n m : Nat} {Γ Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m}

/--
The arguments instantiate the same block at the same universe levels.
Corresponding ordinary and nestable parameters are definitionally equal.
-/
structure IndArgsEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (a₁ a₂ : IndArgs ζ ℓ n ι) :
    Prop where
  head : a₁.head = a₂.head
  levels : a₁.levels = a₂.levels
  params : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
    (E.get a₁.head).block.paramType a₁.levels a₁.params p
  inputs : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
    a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}

@[inherit_doc IndArgsEq] macro:65
  E:term:66 "[" Γ:term "]" " ⊢ " a₁:term:51 " ≡ " a₂:term:arg &" args" : term =>
  `(IndArgsEq $E $Γ $a₁ $a₂)

@[app_unexpander IndArgsEq]
meta def IndArgsEq.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ $a₁ $a₂) => `($E[$Γ] ⊢ $a₁ ≡ $a₂ args)
  | _ => throw ()

theorem ChoiceEq.left {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : PosField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d} :
    E[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd₂] q₂ →
    E[Γ] ⊢ [F₁; fd₁] q₁ ≡ [F₁; fd₁] q₁ := by
  intro h
  induction h using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True) with
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr hm hc _ ihe _ _ ihq =>
    exact .nested ihe hr (fun s => (hm s).left) (fun s c => (hc s c).left) ihq
  | _ => trivial

theorem Defeq.regular {e₁ e₂ t : Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    ∃ l : Level ℓ, E[Γ] ⊢ t : .sort l := by
  intro h
  induction h using Defeq.rec
    (motive_2 := fun {_} _ {_} _ _ {_} _ _ _ _ _ => True) with
  | var ht => exact ⟨_, ht⟩
  | symm _ ih => exact ih
  | trans _ _ ih₁ => exact ih₁
  | sortDF => exact ⟨_, .sortDF⟩
  | constDF htype => exact ⟨_, htype.left⟩
  | indDF => exact ⟨_, .sortDF⟩
  | ctorDF _ _ _ _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | projDF _ _ _ _ _ _ ht => exact ⟨_, ht.left⟩
  | projCtor _ _ _ _ _ ht => exact ⟨_, ht⟩
  | recrDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | appDF _ _ _ _ htype => exact ⟨_, htype.left⟩
  | lamDF ht ht' => exact ⟨_, .forallEDF ht.left ht' ht'⟩
  | forallEDF => exact ⟨_, .sortDF⟩
  | defeqDF ht => exact ⟨_, ht.right⟩
  | beta _ _ _ _ htype => exact ⟨_, htype⟩
  | zeta _ _ htype => exact ⟨_, htype⟩
  | eta ht ht' => exact ⟨_, .forallEDF ht ht' ht'⟩
  | etaStruct _ _ _ _ _ _ _ ihmaj => exact ihmaj
  | proofIrrel hp => exact ⟨_, hp⟩
  | iota _ _ _ _ _ _ _ _ _ _ htype => exact ⟨_, htype⟩
  | quotDF => exact ⟨_, .sortDF⟩
  | quotMkDF hα hr =>
    exact ⟨_, .quotDF hα.left hr.left⟩
  | quotLiftDF _ _ hβ => exact ⟨_, hβ.left⟩
  | quotIndDF _ _ _ _ _ htype => exact ⟨_, htype.left⟩
  | quotIota _ _ hβ => exact ⟨_, hβ.left⟩
  | delta htype => exact ⟨_, htype⟩
  | _ => trivial

/--
`E[Δ] ⊢ σ ≡ τ ⊣ Γ` means that `σ` and `τ` are equal substitutions from `Δ` to `Γ`.
Corresponding terms are definitionally equal at the types obtained by applying `σ`.
-/
def SubstEq (E : Env ζ) {ℓ n m : Nat} (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m)
    (σ₁ σ₂ : Subst ζ ℓ n m) : Prop :=
  ∀ v : Var n, E[Γ₂] ⊢ σ₁ v ≡ σ₂ v : (Γ₁.get v).subst σ₁

@[inherit_doc] notation:65 E "[" Γ₂ "]" " ⊢ " σ₁:51 " ≡ " σ₂:51 " ⊣ " Γ₁:51 => SubstEq E Γ₁ Γ₂ σ₁ σ₂

@[app_unexpander SubstEq]
meta def SubstEq.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ₁ $Γ₂ $σ₁ $σ₂) => `($E[$Γ₂] ⊢ $σ₁ ≡ $σ₂ ⊣ $Γ₁)
  | _ => throw ()

/--
`E[Δ] ⊢ σ ⊣ Γ` means that `σ` is a substitution from `Δ` to `Γ`.
Each variable of `Γ` receives a term in `Δ` at its substituted type.
-/
def SubstWF (E : Env ζ) {ℓ n m : Nat} (Γ₁ : Ctx ζ ℓ 0 n) (Γ₂ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m) :
    Prop :=
  SubstEq E Γ₁ Γ₂ σ σ

@[inherit_doc] notation:65 E "[" Γ₂ "]" " ⊢ " σ:51 " ⊣ " Γ₁:51 => SubstWF E Γ₁ Γ₂ σ

@[app_unexpander SubstWF]
meta def SubstWF.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E $Γ₁ $Γ₂ $σ) => `($E[$Γ₂] ⊢ $σ ⊣ $Γ₁)
  | _ => throw ()

theorem SubstEq.left {σ₁ σ₂ : Subst ζ ℓ n m} :
    E[Γ₂] ⊢ σ₁ ≡ σ₂ ⊣ Γ₁ →
    E[Γ₂] ⊢ σ₁ ⊣ Γ₁ :=
  fun h v => (h v).left

/-- `E[Γ] ⊢ A typ` means that `A` inhabits some sort. -/
@[implicit_reducible] def IsType (E : Env ζ) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Prop :=
  ∃ u, E[Γ] ⊢ t : .sort u

@[inherit_doc] notation:65 E "[" Γ "]" " ⊢ " t:51 " typ" => IsType E Γ t

/-- `E[Γ] ⊢ ok` means that each declaration in `Γ` has a type in the preceding context. -/
def CtxWF (E : Env ζ) {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Γ.Forall fun Γ₁ t => E[Γ₁] ⊢ t typ

@[inherit_doc] notation:65 E "[" Γ "]" " ⊢ " "ok" => CtxWF E Γ

variable (E) {ι : IndSig} (I : Inductive ζ ι)

/--
`Δ` is a well-formed telescope over `Γ` with sort levels satisfying `P`.
Each type is checked in `Γ` extended by the preceding declarations of `Δ`.
-/
def TeleWF (P : Level ℓ → Prop) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) : Prop :=
  Δ.Forall fun Δ' t => ∃ u, P u ∧ E[Γ ++ Δ'] ⊢ t : .sort u

@[inherit_doc TeleWF] macro:65 E:term:66 "[" Γ:term "]" " ⊢ " Ξ:term:arg &" ctx" : term =>
  `(TeleWF $E (fun _ => True) $Γ $Ξ)

@[inherit_doc TeleWF] macro:65
  E:term:66 "[" Γ:term "]" " ⊢ " Ξ:term:arg &" ctx" "[" P:term "]" : term =>
  `(TeleWF $E $P $Γ $Ξ)

@[app_unexpander TeleWF]
meta def TeleWF.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $E (fun _ => True) $Γ $Ξ) => `($E[$Γ] ⊢ $Ξ ctx)
  | `($_ $E $P $Γ $Ξ) => `($E[$Γ] ⊢ $Ξ ctx[$P])
  | _ => throw ()

/-- The indices instantiate the index telescope of sort `s` at levels `ls` and parameters `ps`. -/
def Inductive.IdxWF (Γ : Ctx ζ ℓ 0 n) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Prop :=
  ∀ i, E[Γ] ⊢ is i : I.indexType ls s ps is i

end

variable (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι)

/-- The ordinary field has its declared sort and its level is permitted by the block. -/
structure FieldWF {nfields : Nat} (Γ : Ctx ζ ι.nlevels 0 (ι.nparams + nfields))
    (fd : Field ζ ι nfields) : Prop where
  typeExact : E[Γ] ⊢ fd.type : .sort fd.level
  levelOK : I.LevelOK fd.level

syntax:65 (name := PosFieldWF.notation)
  term:66 "[" term "]" " ⊢[" term "; " term "] " term:arg &" pos" : term

section

set_option hygiene false in
local macro_rules
  | `($E[$Γ] ⊢[$I; $ps] $fd pos) => `(PosFieldWF $E $I $Γ $ps $fd)

/--
`E[Γ] ⊢[I; ps] R pos` means that `R` is a well-formed positive field expression
for the block `I` with ordinary parameters `ps`.
-/
judgement PosFieldWF (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι) :
    {n : Nat} → Ctx ζ ι.nlevels 0 n → Subst ζ ι.nlevels ι.nparams n →
    {d : FieldSig ι.toIndArity} → PosField ζ ι.nlevels n d → Prop where

  E[Γ] ⊢ t : .sort u
  ──────────────────── const {n} {Γ : Ctx ζ ι.nlevels 0 n} {ps t u}
  E[Γ] ⊢[I; ps] (.const t u) pos

  E[Γ] ⊢ t : .sort u
  E[Γ.snoc t] ⊢[I; ps.comp Subst.wk] b pos
  ──────────────────── pi {n} {Γ : Ctx ζ ι.nlevels 0 n} {ps : Subst ζ ι.nlevels ι.nparams n}
    {t u} {d : FieldSig ι.toIndArity} {b : PosField ζ ι.nlevels (n + 1) d}
  E[Γ] ⊢[I; ps] (.pi t u b) pos

  I.IdxWF E Γ s Level.param ps is
  ──────────────────── leaf {n} {Γ : Ctx ζ ι.nlevels 0 n} {s ps is}
  E[Γ] ⊢[I; ps] (.leaf is) pos

  ∀ j, E[Γ] ⊢ xs j : I.inputType Level.param ps i xs j
  ──────────────────── input {n} {Γ : Ctx ζ ι.nlevels 0 n} {i ps xs}
  E[Γ] ⊢[I; ps] (.input xs) pos

  ∀ p, E[Γ] ⊢ qs p : (E.get η).block.paramType ls qs p
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls qs i] ⊢[I; ps.comp (Subst.wkN (κ.arity i))] (args i) pos
  ∀ i, (args i).level E I Level.param = ((E.get η).block.inputLevels i){ls}
  (E.get η).block.IdxWF E Γ t ls qs is
  ──────────────────── nested {n} {Γ : Ctx ζ ι.nlevels 0 n} {ps : Subst ζ ι.nlevels ι.nparams n}
    {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → PosField ζ ι.nlevels (n + κ.arity i) (ds i)}
    {ls qs is}
  E[Γ] ⊢[I; ps] (.nested η ls qs args is) pos

end

attribute [inherit_doc PosFieldWF] PosFieldWF.notation

macro_rules
  | `($E[$Γ] ⊢[$I; $ps] $fd pos) => `(PosFieldWF $E $I $Γ $ps $fd)

@[app_unexpander PosFieldWF]
meta def unexpandPosFieldWF : Lean.PrettyPrinter.Unexpander
  | `($_ $E $I $Γ $ps $fd) => `($E[$Γ] ⊢[$I; $ps] $fd pos)
  | _ => throw ()

/--
The ordinary and positive fields are well formed at levels permitted by the block.
The target indices are checked over the ordinary parameters and ordinary fields.
-/
structure CtorWF {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (ctor : Ctor ζ ι s c) : Prop where
  ordinary : ∀ f,
    FieldWF E I (I.params ++ ctor.ordinaryTeleAux f.val) (ctor.ordinary f)
  positive : ∀ f,
    E[I.params ++ ctor.ordinaryTele] ⊢[I; Subst.wkN _] (ctor.positive f) pos
  levelOK : ∀ f, I.LevelOK ((ctor.positive f).level E I Level.param)
  targetIndices :
    I.IdxWF E (I.params ++ ctor.ordinaryTele) s Level.param (Subst.wkN _) ctor.targetIndices

/-- `I` is a well-formed mutual inductive block in `E`. -/
structure InductiveWF : Prop where
  flags : ι.FlagsWF I.level
  params : E[.nil] ⊢ I.params ctx
  inputs : ∀ i, E[I.params] ⊢ (I.inputs i) ctx
  indices : ∀ s : Fin ι.nsorts,
    E[I.params] ⊢ (I.indices s) ctx
  ctors : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
    CtorWF E I (I.ctors s c)

end Metalean
