/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context
public import Metalean.Typing.Quot
import Metalean.Syntax.Substitution

@[expose] public section

namespace Metalean.Defeq

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

inductive Generation (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where
  | var {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v t} :
    E[Γ] ⊢ t ≡ Γ.get v typ →
    Generation E Γ (.var v) t
  | sort {n : Nat} {Γ : Ctx ζ ℓ 0 n} {l t} :
    E[Γ] ⊢ t ≡ .sort (.succ l) typ →
    Generation E Γ (.sort l) t
  | const {n k kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind k)} {ls t} :
    E[Γ] ⊢ t ≡ (E.get η).constType{ls}.wkClosed typ →
    Generation E Γ (.const η ls) t
  | ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls ps₁ ps₂ is₁ is₂ t} :
    E[Γ] ⊢ t ≡ .sort (E.get η).block.level{ls} typ →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    Generation E Γ (.ind η s ls ps₂ is₂) t
  | ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps₁ ps₂ fds₁ fds₂} {recFds₁ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {recFds₂ t} :
    E[Γ] ⊢ t ≡ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) typ →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) →
    (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) →
    E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
      .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
        .sort (E.get η).block.level{ls} →
    Generation E Γ (.ctor η s c ls ps₂ fds₂ recFds₂) t
  | recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls l ps₁ ps₂ ms₁ ms₂} {mins₁ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {mins₂ is₁ is₂ maj₁ maj₂ t} :
    E[Γ] ⊢ t ≡ Inductive.motiveResult (ms₁ s) is₁ maj₁ typ →
    (E.get η).block.RecAllowed ls l →
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) →
    (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s) →
    (∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l →
    Generation E Γ (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) t
  | quot {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l α r t} :
    E[Γ] ⊢ t ≡ .sort l typ →
    E[Γ] ⊢ α : .sort l →
    E[Γ] ⊢ r : Quot.relType α →
    Generation E Γ (.quot η l α r) t
  | quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ a₁ a₂ t} :
    E[Γ] ⊢ t ≡ .quot η l α₁ r₁ typ →
    E[Γ] ⊢ α₁ ≡ α₂ : .sort l →
    E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : α₁ →
    Generation E Γ (.quotMk η l α₂ r₂ a₂) t
  | quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ t} :
    E[Γ] ⊢ t ≡ β₁ typ →
    E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ →
    E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ →
    E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    Generation E Γ (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) t
  | quotInd {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .quot} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ t} :
    E[Γ] ⊢ t ≡ .app β₁ a₁ typ →
    E[Γ] ⊢ α₁ ≡ α₂ : .sort l →
    E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ →
    E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ →
    E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ →
    E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop →
    Generation E Γ (.quotInd η l α₂ r₂ β₂ f₂ a₂) t
  | app {n} {Γ : Ctx ζ ℓ 0 n} {f a t t₁ t'} :
    E[Γ] ⊢ t ≡ t'.inst a typ →
    E[Γ] ⊢ f : .forallE t₁ t' →
    E[Γ] ⊢ a : t₁ →
    Generation E Γ f (.forallE t₁ t') →
    Generation E Γ (.app f a) t
  | lam {n} {Γ : Ctx ζ ℓ 0 n} {t t₁ e' t'} :
    E[Γ] ⊢ t ≡ .forallE t₁ t' typ →
    E[Γ] ⊢ t₁ typ →
    E[Γ.snoc t₁] ⊢ e' : t' →
    Generation E (Γ.snoc t₁) e' t' →
    Generation E Γ (.lam t₁ e') t
  | forallE {n} {Γ : Ctx ζ ℓ 0 n} {t t₁ t' l₁ l₂} :
    E[Γ] ⊢ t ≡ .sort (.imax l₁ l₂) typ →
    E[Γ] ⊢ t₁ : .sort l₁ →
    E[Γ.snoc t₁] ⊢ t' : .sort l₂ →
    Generation E Γ t₁ (.sort l₁) →
    Generation E (Γ.snoc t₁) t' (.sort l₂) →
    Generation E Γ (.forallE t₁ t') t
  | letE {n} {Γ : Ctx ζ ℓ 0 n} {t t₁ v e' r} :
    E[Γ] ⊢ t ≡ r typ →
    E[Γ] ⊢ t₁ typ →
    E[Γ] ⊢ v : t₁ →
    E[Γ] ⊢ e'.inst v : r →
    Generation E Γ (e'.inst v) r →
    Generation E Γ (.letE t₁ v e') t

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e t : Expr ζ ℓ n}

private theorem generation_pair {e₁ e₂ r : Expr ζ ℓ n} :
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    E[Γ] ⊢ r ≡ t typ →
    Generation E Γ e₁ r ∧ Generation E Γ e₂ r := by
  intro h
  induction h with
  | var => exact fun ht => ⟨.var ht, .var ht⟩
  | sortDF => exact fun ht => ⟨.sort ht, .sort ht⟩
  | constDF => exact fun ht => ⟨.const ht, .const ht⟩
  | symm _ ih => exact fun ht => (ih ht).symm
  | trans _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).2⟩
  | defeqDF he _ _ ih => exact fun ht => ih (ht.trans (.ofDefEq he.symm))
  | indDF hp hi => exact fun ht =>
    ⟨.ind ht (fun p => (hp p).left) (fun i => (hi i).left), .ind ht hp hi⟩
  | ctorDF hp hf hr _ _ hres => exact fun ht =>
    ⟨.ctor ht (fun p => (hp p).left) (fun f => (hf f).left) (fun f => (hr f).left) hres.left,
      .ctor ht hp hf hr hres⟩
  | recrDF ha hp hm hc hi hj hres => exact fun ht =>
    ⟨.recr ht ha (fun p => (hp p).left) (fun s => (hm s).left)
      (fun s c => (hc s c).left) (fun i => (hi i).left) hj.left hres.left,
      .recr ht ha hp hm hc hi hj hres⟩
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
  | etaStruct _ _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₂ ht).1, (ih₁ ht).1⟩
  | proofIrrel _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ => exact fun ht => ⟨(ih₁ ht).1, (ih₂ ht).1⟩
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

theorem generation :
    E[Γ] ⊢ e : t →
    Generation E Γ e t :=
  fun h => (h.generation_pair (IsType.typeEq h.regular)).1

variable {t₁ α r β f a α₂ r₂ β₂ f₂ h₂ a₂ : Expr ζ ℓ n}
  {e' t' : Expr ζ ℓ (n + 1)} {η : Head ζ .quot} {l l₁ l₂ u : Level ℓ}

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

theorem forallE_ty_inv :
    E[Γ] ⊢ .forallE t₁ t' : t →
    ∃ l₁ l₂ : Level ℓ,
      E[Γ] ⊢ t₁ : .sort l₁ ∧
      E[Γ.snoc t₁] ⊢ t' : .sort l₂ ∧
      E[Γ] ⊢ t ≡ .sort (.imax l₁ l₂) typ := by
  intro h
  cases h.generation with
  | forallE ht hd hc => exact ⟨_, _, hd, hc, ht⟩

theorem const_inv {kind nlevels}
    {η : Head ζ (.const kind nlevels)}
    {ls : Fin nlevels → Level ℓ} :
    E[Γ] ⊢ .const η ls : t →
    E[Γ] ⊢ t ≡ (E.get η).constType{ls}.wkClosed typ := by
  intro h
  cases h.generation with
  | const ht => exact ht

section Inductive

variable {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {fds₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {recFds₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
  {mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {maj₂ : Expr ζ ℓ n}

theorem ctor_inv :
    E[Γ] ⊢ .ctor η s c ls ps₂ fds₂ recFds₂ : t →
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
      (fds₁ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n)
      (recFds₁ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n),
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p) ∧
      (∀ f, E[Γ] ⊢ fds₁ f ≡ fds₂ f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) ∧
      (∀ f, E[Γ] ⊢ recFds₁ f ≡ recFds₂ f :
        ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps₁ fds₁ f) ∧
      E[Γ] ⊢ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) ≡
        .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) :
          .sort (E.get η).block.level{ls} ∧
      E[Γ] ⊢ t ≡ .ind η s ls ps₁ (((E.get η).block.ctors s c).targetIndex ls ps₁ fds₁) typ := by
  intro h
  cases h.generation with
  | ctor ht hp hf hr hres => exact ⟨_, _, _, hp, hf, hr, hres, ht⟩

theorem recr_inv :
    E[Γ] ⊢ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : t →
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
      (ms₁ : Fin ι.nsorts → Expr ζ ℓ n)
      (mins₁ : (s : Fin ι.nsorts) →
        Fin (ι.nctors s) → Expr ζ ℓ n)
      (is₁ : Fin (ι.nindices s) → Expr ζ ℓ n)
      (maj₁ : Expr ζ ℓ n),
      (E.get η).block.RecAllowed ls l ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
        (E.get η).block.paramType ls ps₁ p) ∧
      (∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s :
        (E.get η).block.motiveType η ls ps₁ l s) ∧
      (∀ s c,
        E[Γ] ⊢ mins₁ s c ≡ mins₂ s c :
          (E.get η).block.caseFnType η ls ps₁ ms₁ s c) ∧
      (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
        (E.get η).block.indexType ls s ps₁ is₁ i) ∧
      E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ ∧
      E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
        Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l ∧
      E[Γ] ⊢ t ≡
        Inductive.motiveResult (ms₁ s) is₁ maj₁ typ := by
  intro h
  cases h.generation with
  | recr ht ha hp hm hc hi hj hres => exact ⟨_, _, _, _, _, ha, hp, hm, hc, hi, hj, hres, ht⟩

theorem ind_inv :
    E[Γ] ⊢ .ind η s ls ps₂ is₂ : t →
    ∃ (ps₁ : Fin ι.nparams → Expr ζ ℓ n)
      (is₁ : Fin (ι.nindices s) → Expr ζ ℓ n),
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p :
        (E.get η).block.paramType ls ps₁ p) ∧
      (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
        (E.get η).block.indexType ls s ps₁ is₁ i) ∧
      E[Γ] ⊢ t ≡ .sort (E.get η).block.level{ls} typ := by
  intro h
  cases h.generation with
  | ind ht hp hi => exact ⟨_, _, hp, hi, ht⟩

theorem ind_result :
    E[Γ] ⊢ .ind η s ls ps₂ is₂ : t →
    E[Γ] ⊢ t ≡ .sort (E.get η).block.level{ls} typ := by
  intro h
  cases h.generation with
  | ind ht => exact ht

theorem ctor_result :
    E[Γ] ⊢ .ctor η s c ls ps₂ fds₂ recFds₂ : t →
    E[Γ] ⊢ t ≡ .ind η s ls ps₂ (((E.get η).block.ctors s c).targetIndex ls ps₂ fds₂) typ := by
  intro h
  cases h.generation with
  | ctor ht _ _ _ hres => exact ht.trans (.ofDefEq hres)

theorem recr_result :
    E[Γ] ⊢ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ : t →
    E[Γ] ⊢ t ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ typ := by
  intro h
  cases h.generation with
  | recr ht _ _ _ _ _ _ hres => exact ht.trans (.ofDefEq hres)

end Inductive

theorem quot_inv :
    E[Γ] ⊢ .quot η l α r : t →
    E[Γ] ⊢ t ≡ .sort l typ := by
  intro h
  cases h.generation with
  | quot ht => exact ht

theorem quotInd_prem :
    E[Γ] ⊢ .quotInd η l α₂ r₂ β₂ f₂ a₂ : t →
    ∃ α₁ r₁ β₁ f₁ a₁ : Expr ζ ℓ n,
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l ∧
      E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
      E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ ∧
      E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ ∧
      E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁ ∧
      E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop ∧
      E[Γ] ⊢ t ≡ .app β₁ a₁ typ := by
  intro h
  cases h.generation with
  | quotInd ht hα hr hβ hf ha hres => exact ⟨_, _, _, _, _, hα, hr, hβ, hf, ha, hres, ht⟩

theorem quotMk_prem :
    E[Γ] ⊢ .quotMk η l α₂ r₂ a₂ : t →
    ∃ α₁ r₁ a₁ : Expr ζ ℓ n,
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l ∧
      E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
      E[Γ] ⊢ a₁ ≡ a₂ : α₁ ∧
      E[Γ] ⊢ t ≡ .quot η l α₁ r₁ typ := by
  intro h
  cases h.generation with
  | quotMk ht hα hr ha => exact ⟨_, _, _, hα, hr, ha, ht⟩

theorem quotLift_prem :
    E[Γ] ⊢ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : t →
    ∃ α₁ r₁ β₁ f₁ h₁ a₁ : Expr ζ ℓ n,
      E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁ ∧
      E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ ∧
      E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂ ∧
      E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk ∧
      E[Γ] ⊢ h₁ ≡ h₂ :
        Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁ ∧
      E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ ∧
      E[Γ] ⊢ t ≡ β₁ typ := by
  intro h
  cases h.generation with
  | quotLift ht hα hr hβ hf hh ha => exact ⟨_, _, _, _, _, _, hα, hr, hβ, hf, hh, ha, ht⟩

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

theorem forallE_inv :
    E[Γ] ⊢ .forallE t₁ t' : t →
    E[Γ] ⊢ t₁ typ ∧ E[Γ.snoc t₁] ⊢ t' typ := by
  intro h
  have ⟨_, _, hd, hc, _⟩ := h.forallE_ty_inv
  exact ⟨⟨_, hd⟩, ⟨_, hc⟩⟩

theorem app :
    E[Γ] ⊢ f ≡ f₂ : .forallE t₁ t' →
    E[Γ] ⊢ a ≡ a₂ : t₁ →
    E[Γ] ⊢ .app f a ≡ .app f₂ a₂ : t'.inst a := by
  intro hf ha
  have ⟨_, hπ⟩ := hf.regular
  have ⟨⟨_, hd⟩, ⟨_, hc⟩⟩ := hπ.forallE_inv
  exact .appDF hd hc hf ha (hc.inst_congr ha)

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

variable {t : Expr ζ ℓ n} {η : Head ζ .quot} {l l₁ l₂ : Level ℓ} {α r β f h a : Expr ζ ℓ n}

theorem quotMk_typed :
    E[Γ] ⊢ .quotMk η l α r a : t →
    E[Γ] ⊢ α : .sort l ∧
    E[Γ] ⊢ r : Quot.relType α ∧
    E[Γ] ⊢ a : α := by
  intro hq
  have ⟨_, _, _, hα, hr, ha, _⟩ := hq.quotMk_prem
  exact ⟨hα.right, (TypeEq.ofDefEq (Quot.relType_congr hα)).conv hr.right,
    (TypeEq.ofDefEq hα).conv ha.right⟩

theorem quotLift_typed :
    E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a : t →
    E[Γ] ⊢ α : .sort l₁ ∧
    E[Γ] ⊢ r : Quot.relType α ∧
    E[Γ] ⊢ β : .sort l₂ ∧
    E[Γ] ⊢ f : .forallE α β.wk ∧
    (∃ t₁, E[Γ] ⊢ h : t₁) ∧
    E[Γ] ⊢ a : .quot η l₁ α r := by
  intro hq
  have ⟨α₁, _, _, _, _, _, hα, hr, hβ, hf, hh, ha, _⟩ := hq.quotLift_prem
  have hβ₁ : E[Γ.snoc α₁] ⊢ _ ≡ β.wk : .sort l₂ := hβ.wk α₁
  have hβ₂ : E[Γ.snoc α] ⊢ _ ≡ β.wk : .sort l₂ := hβ.wk α
  exact ⟨hα.right, (TypeEq.ofDefEq (Quot.relType_congr hα)).conv hr.right, hβ.right,
    (TypeEq.ofDefEq (.forallEDF hα hβ₁ hβ₂)).conv hf.right, ⟨_, hh.right⟩,
    (TypeEq.ofDefEq (.quotDF hα hr)).conv ha.right⟩

theorem quotInd_typed :
    E[Γ] ⊢ .quotInd η l α r β f a : t →
    E[Γ] ⊢ α : .sort l ∧
    E[Γ] ⊢ r : Quot.relType α ∧
    E[Γ] ⊢ β : Quot.motiveType η l α r ∧
    (∃ t₁, E[Γ] ⊢ f : t₁) ∧
    E[Γ] ⊢ a : .quot η l α r := by
  intro hq
  have ⟨_, _, _, _, _, hα, hr, hβ, hf, ha, _, _⟩ := hq.quotInd_prem
  have hquot := Defeq.quotDF (η := η) hα hr
  exact ⟨hα.right, (TypeEq.ofDefEq (Quot.relType_congr hα)).conv hr.right,
    (TypeEq.ofDefEq (.forallEDF hquot .sortDF .sortDF)).conv hβ.right, ⟨_, hf.right⟩,
    (TypeEq.ofDefEq hquot).conv ha.right⟩

end QuotTyped

end Metalean.Defeq
