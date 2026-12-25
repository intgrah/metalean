/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context
public import Metalean.Typing.Quot

import Metalean.Meta.Judgement
import Metalean.Meta.Typing

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

set_option hygiene false in
notation:65 (name := Generation.notation) E "[" Γ "]" " ⊢ᵍ " e:51 " : " t:lead => Generation E Γ e t

/--
`E[Γ] ⊢ᵍ a : A` gives the typing premises for the outermost constructor of `a`,
with its resulting type definitionally equal to `A`.
-/
judgement Generation (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ t ≡ Γ.get v typ
  ──────────────────── var {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v t}
  E[Γ] ⊢ᵍ .var v : t

  E[Γ] ⊢ t ≡ .sort (.succ l) typ
  ──────────────────── sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l t}
  E[Γ] ⊢ᵍ .sort l : t

  E[Γ] ⊢ t ≡ (E.get η).constType{ls}.wkClosed typ
  ──────────────────── const {n k kind} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const kind k)} {ls t}
  E[Γ] ⊢ᵍ .const η ls : t

  E[Γ] ⊢ t ≡ .sort (E.get a₁.head).block.level{a₁.levels} typ
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p
  ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢ a₁.inputs i ≡ a₂.inputs i :
    .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
    (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s is₁ is₂ t}
  E[Γ] ⊢ᵍ a₂.ind s is₂ : t

  E[Γ] ⊢ t ≡ a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁) typ
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p
  ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢ a₁.inputs i ≡ a₂.inputs i :
    .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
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
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c fds₁ fds₂}
    {posFds₁ : Subst ζ ℓ (ι.ctors s c).nposFields n} {posFds₂ t}
    {fieldLevels : Fin (ι.ctors s c).nfields → Level ℓ}
    {posFieldLevels : Fin (ι.ctors s c).nposFields → Level ℓ}
  E[Γ] ⊢ᵍ a₂.ctor s c fds₂ posFds₂ : t

  CtorSig.Field.index f = idx
  E[Γ] ⊢ t ≡ h.projectionType E a₁ f maj₁ typ
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p
  ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢ a₁.inputs i ≡ a₂.inputs i :
    .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}
  E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices
  E[Γ] ⊢ h.projectionType E a₁ f maj₁ ≡ h.projectionType E a₂ f maj₂ : .sort u
  E[Γ] ⊢ᵍ maj₂ : a₁.ind s h.indices
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c f idx maj₁ maj₂ t u} (h : Projectible ι s c)
  E[Γ] ⊢ᵍ .proj idx maj₂ : t

  E[Γ] ⊢ t ≡ Inductive.motiveResult (F₁.motive s) is₁ maj₁ typ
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
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {s is₁ is₂ maj₁ maj₂ t}
  E[Γ] ⊢ᵍ F₂.apply s is₂ maj₂ : t

  E[Γ] ⊢ t ≡ .sort (.max .one l) typ
  E[Γ] ⊢ α : .sort l
  E[Γ] ⊢ r : Quot.relType α
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α r t}
  E[Γ] ⊢ᵍ .quot η l α r : t

  E[Γ] ⊢ t ≡ .quot η l α₁ r₁ typ
  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ a₁ ≡ a₂ : α₁
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ a₁ a₂ t}
  E[Γ] ⊢ᵍ .quotMk η l α₂ r₂ a₂ : t

  E[Γ] ⊢ t ≡ β₁ typ
  E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk
  E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ t}
  E[Γ] ⊢ᵍ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : t

  E[Γ] ⊢ t ≡ .app β₁ a₁ typ
  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁
  E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁
  E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop
  ──────────────────── quotInd {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ t}
  E[Γ] ⊢ᵍ .quotInd η l α₂ r₂ β₂ f₂ a₂ : t

  E[Γ] ⊢ t ≡ t'.inst a typ
  E[Γ] ⊢ f : .forallE t₁ t'
  E[Γ] ⊢ a : t₁
  E[Γ] ⊢ᵍ f : .forallE t₁ t'
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a t t₁ t'}
  E[Γ] ⊢ᵍ .app f a : t

  E[Γ] ⊢ t ≡ .forallE t₁ t' typ
  E[Γ] ⊢ t₁ typ
  E[Γ.snoc t₁] ⊢ e' : t'
  E[Γ.snoc t₁] ⊢ᵍ e' : t'
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {t t₁ e' t'}
  E[Γ] ⊢ᵍ .lam t₁ e' : t

  E[Γ] ⊢ t ≡ .sort (.imax l₁ l₂) typ
  E[Γ] ⊢ t₁ : .sort l₁
  E[Γ.snoc t₁] ⊢ t' : .sort l₂
  E[Γ] ⊢ᵍ t₁ : .sort l₁
  E[Γ.snoc t₁] ⊢ᵍ t' : .sort l₂
  ──────────────────── forallE {n} {Γ : Ctx ζ ℓ 0 n} {t t₁ t' l₁ l₂}
  E[Γ] ⊢ᵍ .forallE t₁ t' : t

  E[Γ] ⊢ t ≡ r typ
  E[Γ] ⊢ t₁ typ
  E[Γ] ⊢ v : t₁
  E[Γ] ⊢ e'.inst v : r
  E[Γ] ⊢ᵍ e'.inst v : r
  ──────────────────── letE {n} {Γ : Ctx ζ ℓ 0 n} {t t₁ v e' r}
  E[Γ] ⊢ᵍ .letE t₁ v e' : t

attribute [inherit_doc Generation] Generation.notation

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}

private theorem Defeq.generation_pair {e₁ e₂ r : Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ r ≡ t typ →
    E[Γ] ⊢ᵍ e₁ : r ∧ E[Γ] ⊢ᵍ e₂ : r := by
  intro h
  induction h using Defeq.rec
    (motive_2 := fun {_} _ {_} _ _ {_} _ _ _ _ _ => True) with
  | var => exact fun ht => ⟨.var ht, .var ht⟩
  | sortDF => exact fun ht => ⟨.sort ht, .sort ht⟩
  | constDF => exact fun ht => ⟨.const ht, .const ht⟩
  | symm _ ih => exact fun ht => (ih ht).symm
  | trans _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).2⟩
  | defeqDF he _ _ ih => exact fun ht => ih (ht.trans (.ofDefEq he.symm))
  | indDF hη hl hp ha hi => exact fun ht =>
    ⟨.ind ht rfl rfl (fun p => (hp p).left) (fun i => (ha i).left) (fun i => (hi i).left),
      .ind ht hη hl hp ha hi⟩
  | ctorDF hη hl hp ha hf hr htf htr hres => exact fun ht =>
    ⟨.ctor ht rfl rfl (fun p => (hp p).left) (fun i => (ha i).left)
        (fun f => (hf f).left) (fun f => (hr f).left)
        (fun f => (htf f).left) (fun f => (htr f).left) hres.left,
      .ctor ht hη hl hp ha hf hr htf htr hres⟩
  | projDF h hη hl hp ha hm hres _ _ ihm _ =>
    have ⟨hg₁, hg₂⟩ := ihm (IsType.typeEq hm.regular)
    exact fun ht =>
      ⟨.proj h rfl ht rfl rfl (fun p => (hp p).left) (fun i => (ha i).left) hm.left hres.left hg₁,
        .proj h rfl ht hη hl hp ha hm hres hg₂⟩
  | projCtor _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).1⟩
  | recrDF hη hl hp ha hv hP hh hu hr hm hc hq hi hj hres => exact fun ht =>
    ⟨.recr ht rfl rfl (fun p => (hp p).left) (fun i => (ha i).left) rfl
        (fun i => (hP i).left) (fun i => (hh i).left) rfl hr
        (fun s => (hm s).left) (fun s c => (hc s c).left) (fun s c j => (hq s c j).left)
        (fun i => (hi i).left) hj.left hres.left,
      .recr ht hη hl hp ha hv hP hh hu hr hm hc hq hi hj hres⟩
  | appDF _ _ hf ha hres _ _ ih =>
    have ⟨gi, gj⟩ := ih (IsType.typeEq hf.regular)
    exact fun ht => ⟨.app ht hf.left ha.left gi,
      .app (ht.trans (.ofDefEq hres)) hf.right ha.right gj⟩
  | lamDF hd hc hc₂ he he₂ _ _ _ ih ih₂ =>
    exact fun ht => ⟨.lam ht ⟨_, hd.left⟩ he.left (ih (.ofDefEq hc)).1,
      .lam (ht.trans (.ofDefEq (.forallEDF hd hc hc₂))) ⟨_, hd.right⟩
        he₂.right (ih₂ (.ofDefEq hc₂)).2⟩
  | forallEDF hd hc hc₂ ihd ihc ihc₂ =>
    have ⟨gd₁, gd₂⟩ := ihd (.ofDefEq .sortDF)
    exact fun ht => ⟨.forallE ht hd.left hc.left gd₁ (ihc (.ofDefEq .sortDF)).1,
      .forallE ht hd.right hc₂.right gd₂ (ihc₂ (.ofDefEq .sortDF)).2⟩
  | beta hd hc hb ha _ _ _ _ ihb _ _ ihr =>
    have hπ := TypeEq.ofDefEq (.forallEDF hd hc hc)
    exact fun ht => ⟨.app ht (.lamDF hd hc hc hb hb) ha
      (.lam hπ ⟨_, hd⟩ hb (ihb (.ofDefEq hc)).1), (ihr ht).1⟩
  | zeta hd hv hr hb _ _ _ ih =>
    exact fun ht => ⟨.letE ht ⟨_, hd⟩ hv hb (ih (.ofDefEq hr)).1, (ih ht).1⟩
  | @eta n Γ u v e t₁ t' hd hc hw hf _ _ _ _ ihf ih =>
    have hv : E[Γ.snoc t₁] ⊢ .var (Fin.last n) : t₁.wk := by
      rw [← Ctx.get_last]
      exact .var (by simpa using hw)
    have hc' := hc.wkFrom Γ #t[t₁] t₁
    have he := appDF hw hc' hf hv (by rw [Expr.inst_wkFrom_last]; exact hc)
    have ge := Generation.app (IsType.typeEq he.regular) hf hv (ihf (IsType.typeEq hf.regular)).1
    rw [Expr.inst_wkFrom_last] at he ge
    exact fun ht => ⟨.lam ht ⟨_, hd⟩ he ge, (ih ht).1⟩
  | etaStruct _ _ _ _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₂ ht).1, (ih₁ ht).1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact fun ht =>
      ⟨(ih₁ ht).1, (ih₂ ht).1⟩
  | quotDF hα hr => exact fun ht =>
    ⟨.quot ht hα.left hr.left, .quot ht hα.right (.defeqDF (Quot.relType_congr hα) hr.right)⟩
  | quotMkDF hα hr ha => exact fun ht =>
    ⟨.quotMk ht hα.left hr.left ha.left, .quotMk ht hα hr ha⟩
  | quotLiftDF hα hr hβ hf hh ha => exact fun ht =>
    ⟨.quotLift ht hα.left hr.left hβ.left hf.left hh.left ha.left, .quotLift ht hα hr hβ hf hh ha⟩
  | quotIndDF hα hr hβ hf ha hres => exact fun ht =>
    ⟨.quotInd ht hα.left hr.left hβ.left hf.left ha.left hres.left, .quotInd ht hα hr hβ hf ha hres⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).1⟩
  | delta _ _ _ ih => exact fun ht => ⟨.const ht, (ih ht).1⟩
  | _ => trivial

variable {t₁ α r β f a f₂ a₂ : Expr ζ ℓ n}
  {e' t' : Expr ζ ℓ (n + 1)} {η : Head ζ .init_quot} {l l₁ l₂ u : Level ℓ}

theorem Defeq.forallE_ty_inv :
    E[Γ] ⊢ .forallE t₁ t' : t →
    ∃ l₁ l₂ : Level ℓ,
      E[Γ] ⊢ t₁ : .sort l₁ ∧
      E[Γ.snoc t₁] ⊢ t' : .sort l₂ ∧
      E[Γ] ⊢ t ≡ .sort (.imax l₁ l₂) typ := by
  intro h
  have .forallE ht hd hc _ _ := (h.generation_pair (IsType.typeEq h.regular)).1
  exact ⟨_, _, hd, hc, ht⟩

theorem Defeq.forallE_inv :
    E[Γ] ⊢ .forallE t₁ t' : t →
    E[Γ] ⊢ t₁ typ ∧ E[Γ.snoc t₁] ⊢ t' typ := by
  intro h
  have ⟨_, _, hd, hc, _⟩ := h.forallE_ty_inv
  exact ⟨⟨_, hd⟩, ⟨_, hc⟩⟩

@[typing_rule]
theorem Defeq.app :
    E[Γ] ⊢ f ≡ f₂ : .forallE t₁ t' →
    E[Γ] ⊢ a ≡ a₂ : t₁ →
    E[Γ] ⊢ .app f a ≡ .app f₂ a₂ : t'.inst a := by
  intro hf ha
  have ⟨_, hπ⟩ := hf.regular
  have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hπ.forallE_inv
  exact .appDF hd hc hf ha (hc.substitution_congr (.extend .id ha.regular (by simpa using ha)))

theorem typed_iff_generation :
    E[Γ] ⊢ e : t ↔ E[Γ] ⊢ᵍ e : t where
  mp h := (h.generation_pair (IsType.typeEq h.regular)).1
  mpr
    | .var ht =>
      have ⟨_, ha⟩ := ht.right
      ht.symm.conv (.var ha)
    | .sort ht => ht.symm.conv .sortDF
    | .const ht =>
      have ⟨_, ha⟩ := ht.right
      ht.symm.conv (.constDF ha)
    | .ind ht hη hl hp ha hi =>
      ht.symm.conv (.right (.indDF hη hl hp ha hi))
    | .ctor ht hη hl hp ha hf hr htf htr hres =>
      ht.symm.conv (.right (.ctorDF hη hl hp ha hf hr htf htr hres))
    | .proj h rfl ht hη hl hp ha hm hres _ =>
      ht.symm.conv (.right (.projDF h hη hl hp ha hm hres))
    | .recr ht hη hl hp ha hv hP hh hu hr hm hc hq hi hj hres =>
      ht.symm.conv (.right (.recrDF hη hl hp ha hv hP hh hu hr hm hc hq hi hj hres))
    | .quot ht hα hr => ht.symm.conv (.quotDF hα hr)
    | .quotMk ht hα hr ha => ht.symm.conv (.right (.quotMkDF hα hr ha))
    | .quotLift ht hα hr hβ hf hh ha =>
      ht.symm.conv (.right (.quotLiftDF hα hr hβ hf hh ha))
    | .quotInd ht hα hr hβ hf ha hres =>
      ht.symm.conv (.right (.quotIndDF hα hr hβ hf ha hres))
    | .app ht hf ha _ => ht.symm.conv (.app hf ha)
    | .lam ht ⟨_, hd⟩ hb _ =>
      have ⟨_, hc⟩ := hb.regular
      ht.symm.conv (.lamDF hd hc hc hb hb)
    | .forallE ht hd hc _ _ => ht.symm.conv (.forallEDF hd hc hc)
    | .letE ht ⟨_, hd⟩ hv hb _ =>
      have ⟨_, hr⟩ := ht.right
      ht.symm.conv (.left (.zeta hd hv hr hb))

alias ⟨Defeq.generation, Generation.typed⟩ := typed_iff_generation

namespace Defeq

theorem var_inv {v : Var n} :
    E[Γ] ⊢ .var v : t →
    E[Γ] ⊢ t ≡ Γ.get v typ := by
  intro h
  cases h.generation with
  | var ht => exact ht

theorem sort_inv :
    E[Γ] ⊢ .sort l : t →
    E[Γ] ⊢ t ≡ .sort (.succ l) typ := by
  intro h
  cases h.generation with
  | sort ht => exact ht

theorem const_inv {kind nlevels}
    {η : Head ζ (.const kind nlevels)}
    {ls : Fin nlevels → Level ℓ} :
    E[Γ] ⊢ .const η ls : t →
    E[Γ] ⊢ t ≡ (E.get η).constType{ls}.wkClosed typ := by
  intro h
  cases h.generation with
  | const ht => exact ht

section Inductive

variable {ι : IndSig} {a₂ : IndArgs ζ ℓ n ι}
  {F₂ : Eliminator ζ ℓ n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {is₂ : Subst ζ ℓ (ι.nindices s) n}
  {fds₂ : Subst ζ ℓ (ι.ctors s c).nfields n}
  {posFds₂ : Subst ζ ℓ (ι.ctors s c).nposFields n}
  {maj₂ : Expr ζ ℓ n}

theorem ind_result :
    E[Γ] ⊢ a₂.ind s is₂ : t →
    E[Γ] ⊢ t ≡ .sort (E.get a₂.head).block.level{a₂.levels} typ := by
  intro h
  obtain ⟨⟩ := a₂
  have .ind ht hη hl _ _ _ := h.generation
  simpa [hη, hl] using ht

theorem ctor_result :
    E[Γ] ⊢ a₂.ctor s c fds₂ posFds₂ : t →
    E[Γ] ⊢ t ≡ a₂.ind s (((E.get a₂.head).block.ctors s c).targetIndex a₂.levels a₂.params fds₂)
      typ := by
  intro h
  obtain ⟨⟩ := a₂
  have .ctor ht _ _ _ _ _ _ _ _ hres := h.generation
  exact ht.trans (.ofDefEq hres)

theorem recr_result :
    E[Γ] ⊢ F₂.apply s is₂ maj₂ : t →
    E[Γ] ⊢ t ≡ Inductive.motiveResult (F₂.motive s) is₂ maj₂ typ := by
  intro h
  obtain ⟨⟨⟩⟩ := F₂
  have .recr ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres := h.generation
  exact ht.trans (.ofDefEq hres)

end Inductive

theorem quot_inv :
    E[Γ] ⊢ .quot η l α r : t →
    E[Γ] ⊢ t ≡ .sort (.max .one l) typ := by
  intro h
  cases h.generation with
  | quot ht => exact ht

theorem quotMk_inv :
    E[Γ] ⊢ .quotMk η l α r a : t →
    E[Γ] ⊢ t ≡ .quot η l α r typ := by
  intro h
  cases h.generation with
  | quotMk ht hα hr => exact ht.trans (.ofDefEq (.quotDF hα hr))

theorem quotLift_inv {h : Expr ζ ℓ n} :
    E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a : t →
    E[Γ] ⊢ t ≡ β typ := by
  intro hd
  cases hd.generation with
  | quotLift ht _ _ hβ => exact ht.trans (.ofDefEq hβ)

theorem quotInd_inv :
    E[Γ] ⊢ .quotInd η l α r β f a : t →
    E[Γ] ⊢ t ≡ .app β a typ := by
  intro h
  cases h.generation with
  | quotInd ht _ _ _ _ _ hres => exact ht.trans (.ofDefEq hres)

theorem quot_formation_inv :
    E[Γ] ⊢ .quot η u α r : t →
    E[Γ] ⊢ α : .sort u ∧ E[Γ] ⊢ r : Quot.relType α := by
  intro h
  cases h.generation with
  | quot _ hα hr => exact ⟨hα, hr⟩

theorem app_inv :
    E[Γ] ⊢ .app f e : t →
    ∃ (t₁ : Expr ζ ℓ n) (t' : Expr ζ ℓ (n + 1)),
    E[Γ] ⊢ f : .forallE t₁ t' ∧
    E[Γ] ⊢ e : t₁ ∧
    E[Γ] ⊢ t ≡ t'.inst e typ := by
  intro h
  cases h.generation with
  | app ht hf ha => exact ⟨_, _, hf, ha, ht⟩

theorem letE_inv {v : Expr ζ ℓ n} :
    E[Γ] ⊢ .letE t₁ v e' : t →
    ∃ r : Expr ζ ℓ n,
    E[Γ] ⊢ t₁ typ ∧
    E[Γ] ⊢ v : t₁ ∧
    E[Γ] ⊢ e'.inst v : r ∧
    E[Γ] ⊢ t ≡ r typ := by
  intro h
  cases h.generation with
  | letE ht hd hv hb => exact ⟨_, hd, hv, hb, ht⟩

theorem lam_inv :
    E[Γ] ⊢ .lam t₁ e' : t →
    ∃ t' : Expr ζ ℓ (n + 1),
    E[Γ] ⊢ t₁ typ ∧
    E[Γ.snoc t₁] ⊢ e' : t' ∧
    E[Γ] ⊢ t ≡ .forallE t₁ t' typ := by
  intro h
  cases h.generation with
  | lam ht hd hb => exact ⟨_, hd, hb, ht⟩

section QuotTyped

variable {t : Expr ζ ℓ n} {η : Head ζ .init_quot} {l l₁ l₂ : Level ℓ} {α r β f h a : Expr ζ ℓ n}

theorem quotMk_typed :
    E[Γ] ⊢ .quotMk η l α r a : t →
    E[Γ] ⊢ α : .sort l ∧
    E[Γ] ⊢ r : Quot.relType α ∧
    E[Γ] ⊢ a : α := by
  intro hq
  have .quotMk _ hα hr ha := hq.generation
  exact ⟨hα.right, (TypeEq.ofDefEq (Quot.relType_congr hα)).conv hr.right,
    (TypeEq.ofDefEq hα).conv ha.right⟩

theorem quotLift_typed (hEq : (E.get (E.get η).eqHead).block = Eq.block) :
    E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a : t →
    E[Γ] ⊢ α : .sort l₁ ∧
    E[Γ] ⊢ r : Quot.relType α ∧
    E[Γ] ⊢ β : .sort l₂ ∧
    E[Γ] ⊢ f : .forallE α β.wk ∧
    E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f ∧
    E[Γ] ⊢ a : .quot η l₁ α r := by
  intro hq
  have .quotLift (α₁ := α₁) _ hα hr hβ hf hh ha := hq.generation
  have hβ₁ : E[Γ.snoc α₁] ⊢ _ ≡ β.wk : .sort l₂ := hβ.wk α₁
  have hβ₂ : E[Γ.snoc α] ⊢ _ ≡ β.wk : .sort l₂ := hβ.wk α
  exact ⟨hα.right, (TypeEq.ofDefEq (Quot.relType_congr hα)).conv hr.right, hβ.right,
    (TypeEq.ofDefEq (.forallEDF hα hβ₁ hβ₂)).conv hf.right,
    .defeqDF (Quot.compatType_congr hEq hα hr hβ hf) hh.right,
    (TypeEq.ofDefEq (.quotDF hα hr)).conv ha.right⟩

theorem quotInd_typed :
    E[Γ] ⊢ .quotInd η l α r β f a : t →
    E[Γ] ⊢ α : .sort l ∧
    E[Γ] ⊢ r : Quot.relType α ∧
    E[Γ] ⊢ β : Quot.motiveType η l α r ∧
    E[Γ] ⊢ f : Quot.minorType η l α r β ∧
    E[Γ] ⊢ a : .quot η l α r := by
  intro hq
  have .quotInd _ hα hr hβ hf ha _ := hq.generation
  have hquot := Defeq.quotDF (η := η) hα hr
  exact ⟨hα.right, (TypeEq.ofDefEq (Quot.relType_congr hα)).conv hr.right,
    (TypeEq.ofDefEq (.forallEDF hquot .sortDF .sortDF)).conv hβ.right,
    .defeqDF (Quot.minorType_congr hα hr hβ) hf.right,
    (TypeEq.ofDefEq hquot).conv ha.right⟩

end QuotTyped

end Defeq

end Metalean
