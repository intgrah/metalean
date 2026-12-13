/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.SetSemantics.Denotation
public import Metalean.SetSemantics.Telescope
import Metalean.SetTheory.ZFC.Aczel.Universe

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

section

variable {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n}

def SemCtx (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat)
    (γ : Slots n) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  ∀ v, γ v ∈ ε[ν; γ]⟦Γ.get v⟧

notation:65 ε:max "[" ν "]" " ⊨ " γ " : " Γ:lead => SemCtx ε ν γ Γ

theorem SemCtx.nil {γ : Slots 0} : ε[ν] ⊨ γ : #t[] := nofun

theorem SemCtx.snoc {t : Expr ζ ℓ n} {x : ZFSet}
    (hΓ : ε[ν] ⊨ γ : Γ) (hx : x ∈ ε[ν; γ]⟦t⟧) :
    ε[ν] ⊨ γ.snoc x : Γ.snoc t := by
  intro v
  cases v using Fin.lastCases with
  | last => simpa using hx
  | cast v => simpa using hΓ v

structure SemDefeq (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) (γ : Slots n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : ε[ν; γ]⟦e₁⟧ = ε[ν; γ]⟦e₂⟧
  mem : ε[ν; γ]⟦e₁⟧ ∈ ε[ν; γ]⟦t⟧

notation:65 ε:max "[" ν "; " γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ν γ e₁ e₂ t
notation:65 ε:max "[" γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ![] γ e₁ e₂ t

namespace SemDefeq

variable {e₁ e₂ e₃ t : Expr ζ ℓ n}

theorem symm :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₁ : t
  | ⟨heq, hmem⟩ => ⟨heq.symm, heq ▸ hmem⟩

theorem trans :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₃ : t →
    ε[ν; γ] ⊨ e₁ ≡ e₃ : t
  | ⟨heq₁, hmem₁⟩, ⟨heq₂, _⟩ => ⟨heq₁.trans heq₂, hmem₁⟩

end SemDefeq

end

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet}
  {ν : Param ℓ → Nat} {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}

def SemDecls (E : Env ζ) (ε : Atom ζ ℓ → ZFSet) (ν : Param ℓ → Nat) : Prop :=
  ∀ {kind : ConstKind} {nlevels : Nat} (η : Head ζ (.const kind nlevels))
    (ls : Fin nlevels → Level ℓ),
  ε (.const η ls) ∈ ε[ν; ![]]⟦(E.get η).constType{ls}⟧

structure Inductive.SemFormation (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) : Prop where
  ind : ∀ {n : Nat} {γ : Slots n} {s ps₁ ps₂ is₁ is₂},
    (∀ p, ε[ν; γ] ⊨ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, ε[ν; γ] ⊨ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    ε[ν; γ] ⊨ .ind η s ls ps₁ is₁ ≡ .ind η s ls ps₂ is₂ : .sort I.level{ls}
  ctor : ∀ {n : Nat} {γ : Slots n}
      {s c ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂},
    (∀ p, ε[ν; γ] ⊨ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ f, ε[ν; γ] ⊨ fds₁ f ≡ fds₂ f : ((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) →
    (∀ f, ε[ν; γ] ⊨ recFds₁ f ≡ recFds₂ f :
      ((I.ctors s c).recursive f).instantiatedType η ls ps₁ (Fin.append ps₁ fds₁)) →
    ε[ν; γ] ⊨ .ctor η s c ls ps₁ fds₁ recFds₁ ≡ .ctor η s c ls ps₂ fds₂ recFds₂ :
      .ind η s ls ps₁ (fun i => (I.ctors s c).targetIndex ls ps₁ fds₁ i)

structure Inductive.SemRecursor (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) : Prop extends Inductive.SemFormation ε ν I η ls where
  recr : ∀ {n : Nat} {γ : Slots n}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed ls l →
    (∀ p, ε[ν; γ] ⊨ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ s, ε[ν; γ] ⊨ ms₁ s ≡ ms₂ s : I.motiveType η ls ps₁ l s) →
    (∀ s c, ε[ν; γ] ⊨ mins₁ s c ≡ mins₂ s c : I.caseFnType η ls ps₁ ms₁ s c) →
    (∀ i, ε[ν; γ] ⊨ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    ε[ν; γ] ⊨ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁ →
    ε[ν; γ] ⊨ .recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁ ≡ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ :
      Inductive.motiveResult (ms₁ s) is₁ maj₁
  iota : ∀ {n : Nat} {γ : Slots n} {l ps ms mins s c fds recFds},
    I.RecAllowed ls l →
    (∀ p, ε[ν; γ] ⊨ ps p ≡ ps p : I.paramType ls ps p) →
    (∀ s, ε[ν; γ] ⊨ ms s ≡ ms s : I.motiveType η ls ps l s) →
    (∀ s c, ε[ν; γ] ⊨ mins s c ≡ mins s c : I.caseFnType η ls ps ms s c) →
    (∀ f, ε[ν; γ] ⊨ fds f ≡ fds f : ((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) →
    (∀ f, ε[ν; γ] ⊨ recFds f ≡ recFds f :
      ((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)) →
    ε[ν; γ] ⊨ I.iotaLhs η ls l ps ms mins s c fds recFds ≡
      I.iotaRhs η ls l ps ms mins s c fds recFds :
      I.iotaType η ls ps ms s c fds recFds

structure Inductive.SemRules (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) : Prop extends Inductive.SemRecursor ε ν I η ls where
  etaStruct : ∀ {n : Nat} {γ : Slots n}
      {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, ε[ν; γ] ⊨ ps p ≡ ps p : I.paramType ls ps p) →
    ε[ν; γ] ⊨ maj ≡ maj : .ind η s ls ps is →
    ε[ν; γ] ⊨ h.rebuildTerm η ls ps maj ≡ maj : .ind η s ls ps is

structure Quot.SemRules (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat)
    (η : Head ζ .quot) (eqHead : Head ζ (.inductive Eq.sig)) : Prop where
  quot : ∀ {n : Nat} {γ : Slots n} {l α₁ α₂ r₁ r₂},
    ε[ν; γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[ν; γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊨ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort l
  quotMk : ∀ {n : Nat} {γ : Slots n} {l α₁ α₂ r₁ r₂ a₁ a₂},
    ε[ν; γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[ν; γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊨ a₁ ≡ a₂ : α₁ →
    ε[ν; γ] ⊨ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁
  quotLift : ∀ {n : Nat} {γ : Slots n} {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂},
    ε[ν; γ] ⊨ α₁ ≡ α₂ : .sort l₁ →
    ε[ν; γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊨ β₁ ≡ β₂ : .sort l₂ →
    ε[ν; γ] ⊨ f₁ ≡ f₂ : .forallE α₁ β₁.wk →
    ε[ν; γ] ⊨ h₁ ≡ h₂ : Quot.compatType eqHead l₂ α₁ r₁ β₁ f₁ →
    ε[ν; γ] ⊨ a₁ ≡ a₂ : .quot η l₁ α₁ r₁ →
    ε[ν; γ] ⊨ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡ .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁
  quotInd : ∀ {n : Nat} {γ : Slots n} {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂},
    ε[ν; γ] ⊨ α₁ ≡ α₂ : .sort l →
    ε[ν; γ] ⊨ r₁ ≡ r₂ : Quot.relType α₁ →
    ε[ν; γ] ⊨ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁ →
    ε[ν; γ] ⊨ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁ →
    ε[ν; γ] ⊨ a₁ ≡ a₂ : .quot η l α₁ r₁ →
    ε[ν; γ] ⊨ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁
  quotIota : ∀ {n : Nat} {γ : Slots n} {l₁ l₂ α r β f h a},
    ε[ν; γ] ⊨ α ≡ α : .sort l₁ →
    ε[ν; γ] ⊨ r ≡ r : Quot.relType α →
    ε[ν; γ] ⊨ β ≡ β : .sort l₂ →
    ε[ν; γ] ⊨ f ≡ f : .forallE α β.wk →
    ε[ν; γ] ⊨ h ≡ h : Quot.compatType eqHead l₂ α r β f →
    ε[ν; γ] ⊨ a ≡ a : α →
    ε[ν; γ] ⊨ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡
      .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β →
    ε[ν; γ] ⊨ .app f a ≡ .app f a : β →
    ε[ν; γ] ⊨ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

structure SemDeclRules (E : Env ζ) (ε : Atom ζ ℓ → ZFSet.{u}) (ν : Param ℓ → Nat) : Prop where
  inductiveRules : EnvWF E → ∀ {ι} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ),
    Inductive.SemRules ε ν (E.get η).block η ls
  quotientRules : EnvWF E → ∀ η : Head ζ .quot, Quot.SemRules ε ν η (E.get η).eqHead
  delta : ∀ {n : Nat} {γ : Slots n} {nlevels} {η : Head ζ (.const .def nlevels)} {ls},
    EnvWF E →
    ε[ν; γ] ⊨ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed


theorem soundness (hdecl : SemDecls E ε ν) (hrule : SemDeclRules E ε ν) :
    EnvWF E →
    E[Γ] ⊢ e₁ ≡ e₂ : t →
    ∀ γ, ε[ν] ⊨ γ : Γ → ε[ν; γ] ⊨ e₁ ≡ e₂ : t := by
  intro hE h γ hρ
  induction h with
  | @var n Γ v _ _ _ => exact ⟨rfl, hρ v⟩
  | symm _ ih => exact (ih γ hρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ hρ).trans (ih₂ γ hρ)
  | @sortDF n Γ l =>
    refine ⟨rfl, ?_⟩
    simpa! using sort_mem_succ (l.eval ν)
  | defeqDF _ _ iht ihe =>
    have ht := iht γ hρ
    have he := ihe γ hρ
    exact ⟨he.eq, ht.eq ▸ he.mem⟩
  | proofIrrel _ _ _ ihp ih₁ ih₂ =>
    have hp := ihp γ hρ
    have h₁ := ih₁ γ hρ
    have h₂ := ih₂ γ hρ
    exact ⟨eq_of_mem_truth hp.mem h₁.mem h₂.mem, h₁.mem⟩
  | @forallEDF n Γ l₁ l₂ t₁ t₂ body₁ body₂ _ _ _ iht ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.pi _ _ = Aczel.pi _ _
      rw [← ht.eq]
      exact Aczel.pi_congr fun x hx => (hbody x hx).eq
    · change Aczel.pi _ _ ∈ S_ ((l₁.imax l₂).eval ν)
      rw [Level.eval_imax]
      refine pi_mem_sort_imax ht.mem fun x hx => ?_
      rw [app_map hx]
      exact (hbody x hx).mem
  | @lamDF n Γ _ _ t₁ t₂ body₁ body₂ bt _ _ _ _ _ iht _ _ ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.lam _ _ = Aczel.lam _ _
      rw [← ht.eq]
      exact Aczel.lam_congr fun x hx => (hbody x hx).eq
    · refine Aczel.lam_mem_piMap fun x hx => ?_
      rw [app_map hx]
      exact (hbody x hx).mem
  | @appDF n Γ _ _ f₁ f₂ a₁ a₂ t bt _ _ _ _ _ _ _ ihf iha _ =>
    have hf := ihf γ hρ
    have ha := iha γ hρ
    constructor
    · exact congr(Aczel.app $hf.eq $ha.eq)
    · simp
      have h := Aczel.app_mem hf.mem ha.mem
      rwa [app_map ha.mem] at h
  | @beta n Γ _ _ e t body bt _ _ _ _ _ _ _ _ ihbody ihe _ _ =>
    have he := ihe γ hρ
    have hbody := ihbody (γ.snoc ε[ν; γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : ε[ν; γ]⟦Expr.app (.lam t body) e⟧ =
        ε[ν; γ]⟦body.inst e⟧ := by
      simpa! using Aczel.app_lam he.mem
    refine ⟨heq, ?_⟩
    simpa [heq] using hbody.mem
  | zeta _ _ _ _ _ _ _ ihbody =>
    have hbody := ihbody γ hρ
    refine ⟨?_, ?_⟩
    · simp!
    · simpa! using hbody.mem
  | @eta n Γ _ _ e t bt _ _ _ _ _ _ _ _ _ ihe =>
    have he := ihe γ hρ
    have heq : ε[ν; γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ =
        ε[ν; γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩
  | @constDF n ℓ' kind Γ η ls _ _ _ =>
    refine ⟨rfl, ?_⟩
    simpa! using hdecl η ls
  | indDF _ _ ihps ihis =>
    exact (hrule.inductiveRules hE _ _).ind (fun p => ihps p γ hρ) fun i => ihis i γ hρ
  | ctorDF _ _ _ _ _ _ ihps ihfields ihrecFields _ _ _ =>
    exact (hrule.inductiveRules hE _ _).ctor (fun p => ihps p γ hρ) (fun f => ihfields f γ hρ)
      fun f => ihrecFields f γ hρ
  | recrDF hallowed _ _ _ _ _ _ ihps ihms ihmins ihis ihmaj _ =>
    exact (hrule.inductiveRules hE _ _).recr hallowed (fun p => ihps p γ hρ) (fun s => ihms s γ hρ)
      (fun s c => ihmins s c γ hρ) (fun i => ihis i γ hρ) (ihmaj γ hρ)
  | quotDF _ _ ihα ihr => exact (hrule.quotientRules hE _).quot (ihα γ hρ) (ihr γ hρ)
  | quotMkDF _ _ _ ihα ihr iha =>
    exact (hrule.quotientRules hE _).quotMk (ihα γ hρ) (ihr γ hρ) (iha γ hρ)
  | quotLiftDF _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    exact (hrule.quotientRules hE _).quotLift (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
  | quotIndDF _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    exact (hrule.quotientRules hE _).quotInd (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (iha γ hρ)
  | quotIota _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha ihlhs ihrhs =>
    exact (hrule.quotientRules hE _).quotIota (ihα γ hρ) (ihr γ hρ) (ihβ γ hρ) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
      (ihlhs γ hρ) (ihrhs γ hρ)
  | iota hallowed _ _ _ _ _ _ _ _ ihps ihms ihmins ihfields ihrecFields _ _ _ =>
    exact (hrule.inductiveRules hE _ _).iota hallowed (fun p => ihps p γ hρ) (fun s => ihms s γ hρ)
      (fun s c => ihmins s c γ hρ) (fun f => ihfields f γ hρ) fun f => ihrecFields f γ hρ
  | etaStruct h _ _ _ ihps ihmaj _ =>
    exact (hrule.inductiveRules hE _ _).etaStruct h (fun p => ihps p γ hρ) (ihmaj γ hρ)
  | delta => exact hrule.delta hE

@[simp] theorem Expr.denote_falseTy {ν : Param 0 → Nat}
    {ε : Atom ζ 0 → ZFSet} {γ : Slots 0} :
    ε[ν; γ]⟦.falseTy⟧ = ∅ :=
  Aczel.pi_truth_id_eq_falsum

theorem con_wf {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (ν : Param 0 → Nat) :
    SemDecls E ε ν →
    SemDeclRules E ε ν →
    EnvWF E →
    E.Con := by
  intro hdecl hrule hE hall
  have ⟨e, he⟩ := hall .falseTy (Expr.falseTy_isType E)
  have hi := soundness hdecl hrule hE he ![] SemCtx.nil
  simpa using hi.mem

end Metalean
