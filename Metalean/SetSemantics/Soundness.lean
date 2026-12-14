/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.Typing.InstLevel
import Metalean.SetTheory.ZFC.Aczel.Universe
import Metalean.SetSemantics.Inductive.Recursion

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs}

theorem Env.Model.soundness {E : Env ζ} (m : Env.Model.{u} E) :
    SemSound E m.atoms ![] := by
  intro n Γ e₁ e₂ t h γ hρ
  induction h with
  | @var n Γ v _ _ _ => exact ⟨rfl, hρ v⟩
  | symm _ ih => exact (ih γ hρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ γ hρ).trans (ih₂ γ hρ)
  | @sortDF n Γ l =>
    refine ⟨rfl, ?_⟩
    simpa! using sort_mem_succ (l.eval ![])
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
    · change Aczel.pi _ _ ∈ S_ ((l₁.imax l₂).eval ![])
      rw [Level.eval_imax]
      exact pi_mem_sort_imax ht.mem fun x hx => (hbody x hx).mem
  | @lamDF n Γ _ _ t₁ t₂ body₁ body₂ bt _ _ _ _ _ iht _ _ ihbody _ =>
    have ht := iht γ hρ
    have hbody := fun x hx => ihbody (γ.snoc x) (hρ.snoc hx)
    constructor
    · change Aczel.lam _ _ = Aczel.lam _ _
      rw [← ht.eq]
      exact Aczel.lam_congr fun x hx => (hbody x hx).eq
    · exact Aczel.lam_mem_pi fun x hx => (hbody x hx).mem
  | @appDF n Γ _ _ f₁ f₂ a₁ a₂ t bt _ _ _ _ _ _ _ ihf iha _ =>
    have hf := ihf γ hρ
    have ha := iha γ hρ
    constructor
    · exact congr(Aczel.app $hf.eq $ha.eq)
    · simp
      exact Aczel.app_mem hf.mem ha.mem
  | @beta n Γ _ _ e t body bt _ _ _ _ _ _ _ _ ihbody ihe _ _ =>
    have he := ihe γ hρ
    have hbody := ihbody (γ.snoc m.atoms[γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : m.atoms[γ]⟦Expr.app (.lam t body) e⟧ =
        m.atoms[γ]⟦body.inst e⟧ := by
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
    have heq : m.atoms[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ =
        m.atoms[γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩
  | @constDF n ℓ' kind Γ η ls _ _ _ =>
    refine ⟨rfl, ?_⟩
    simpa! using m.semDecls η ls
  | @indDF _ _ _ η _ ls _ _ _ _ _ _ ihps ihis =>
    have .intro pre model _ hb hs _ _ := m.inductiveModel η ls
    constructor
    · simp only [Expr.denote]
      rw [funext fun p => (ihps p γ hρ).eq, funext fun i => (ihis i γ hρ).eq]
    · simp only [Expr.denote, hs, hb]
      exact model.fibre_mem_sort _ _
  | ctorDF _ _ _ _ _ _ ihps ihfields ihrecFields _ _ _ =>
    exact (m.inductiveModel _ _).ctor (fun p => ihps p γ hρ) (fun f => ihfields f γ hρ)
      fun f => ihrecFields f γ hρ
  | @recrDF _ _ _ η _ ls l ps _ ms _ mins _ _ _ _ _ hallowed _ _ _ _ _ _
      ihps ihms ihmins ihis ihmaj _ =>
    have .intro (I := I) pre model hatoms hb hsorts hctors hrecr := m.inductiveModel η ls
    constructor
    · simp only [Expr.denote]
      rw [funext fun p => (ihps p γ hρ).eq, funext fun s => (ihms s γ hρ).eq,
        funext₂ fun s c => (ihmins s c γ hρ).eq, funext fun i => (ihis i γ hρ).eq,
        (ihmaj γ hρ).eq]
    · rw [hb] at ihps ihms ihmins hallowed
      simp only [Expr.denote, Expr.denote_apps, hrecr]
      have hp := model.paramsReachable pre hatoms fun p => ihps p γ hρ
      have hstep := model.stepSound pre hatoms hsorts hctors γ l
        ((I.recAllowed_map pre.sigs ls l).mp hallowed) ps ms mins hp
        (fun i => (ihms i γ hρ).mem) (fun i j => (ihmins i j γ hρ).mem)
      have hm := (ihmaj γ hρ).mem
      simp only [Expr.denote, hsorts] at hm
      exact hstep.mem hm
  | @quotDF _ _ η _ _ _ _ _ _ _ ihα ihr =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    refine ⟨by simp! [hα.eq, hr.eq], ?_⟩
    simpa! [h.quotAtom] using quotientCarrier_mem_sort (r := _) hα.mem
  | @quotMkDF _ _ η _ _ _ _ _ _ _ _ _ _ ihα ihr iha =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    have ha := iha γ hρ
    refine ⟨by simp! [hα.eq, hr.eq, ha.eq], ?_⟩
    simp only [Expr.denote, h.quotMkAtom, h.quotAtom]
    exact quotientMk_mem ha.mem
  | @quotLiftDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    have hβ := ihβ γ hρ
    have hf := ihf γ hρ
    have hh := ihh γ hρ
    have ha := iha γ hρ
    refine ⟨by simp! [hα.eq, hr.eq, hβ.eq, hf.eq, hh.eq, ha.eq], ?_⟩
    have hp := hh.mem
    rw [denote_compatType] at hp
    simp only [Expr.denote, h.liftAtom]
    exact quotientLiftResult_mem (h.separates _) hα.mem hβ.mem
      (by simpa! [quotientArrow] using hf.mem) hp (by simpa! [h.quotAtom] using ha.mem)
  | @quotIndDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf iha _ =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hr := ihr γ hρ
    have hβ := ihβ γ hρ
    have hf := ihf γ hρ
    have ha := iha γ hρ
    refine ⟨by simp! [hα.eq, hr.eq, hβ.eq, hf.eq, ha.eq], ?_⟩
    simp only [Expr.denote, h.indAtom]
    have hm := hβ.mem
    have hn := hf.mem
    have hx := ha.mem
    simp! [Quot.motiveType, Quot.minorType, Quot.minorQuotMk, h.quotAtom, h.quotMkAtom] at hm hn hx
    exact quotientIndResult_mem hm hn hx
  | @quotIota _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα _ ihβ ihf ihh iha ihlift _ =>
    have h := m.quotientRules η
    have hα := ihα γ hρ
    have hβ := ihβ γ hρ
    have hf := ihf γ hρ
    have hh := ihh γ hρ
    have ha := iha γ hρ
    have hlift := ihlift γ hρ
    refine ⟨?_, hlift.mem⟩
    have hp := hh.mem
    rw [denote_compatType] at hp
    simp only [Expr.denote, h.quotMkAtom, h.liftAtom]
    exact quotientLiftResult_mk (h.separates _) hα.mem hβ.mem
      (by simpa! [quotientArrow] using hf.mem) hp ha.mem
  | iota hallowed _ _ _ _ _ _ _ _ ihps ihms ihmins ihfields ihrecFields _ ihlhs _ =>
    exact ⟨(m.inductiveModel _ _).iota hallowed (fun p => ihps p γ hρ) (fun s => ihms s γ hρ)
      (fun s c => ihmins s c γ hρ) (fun f => ihfields f γ hρ) (fun f => ihrecFields f γ hρ),
      (ihlhs γ hρ).mem⟩
  | etaStruct h _ _ _ ihps ihmaj _ =>
    have heq := (m.inductiveModel _ _).etaStruct h (fun p => ihps p γ hρ) (ihmaj γ hρ)
    exact ⟨heq, heq.symm ▸ (ihmaj γ hρ).mem⟩
  | @delta _ _ _ η ls _ _ _ _ _ =>
    exact ⟨by simpa! using m.defEq η ls, by simpa! using m.semDecls η ls⟩

theorem Env.Model.soundness_inst {E : Env ζ} (m : Env.Model.{u} E)
    {ℓ : Nat} (ls : Param ℓ → Level 0) :
    SemSound E (fun a => m.atoms a{ls}) (Level.eval ![] ∘ ls) := by
  intro n Γ e₁ e₂ t h γ hγ
  have hγ' : m.atoms[![]] ⊨ γ : Γ{ls} := by simpa [SemCtx, ← Ctx.get_instL] using hγ
  have hs := m.soundness (h.instLevel ls) γ hγ'
  exact ⟨by simpa using hs.eq, by simpa using hs.mem⟩

@[simp] theorem Expr.denote_falseTy {ν : Param 0 → Nat}
    {ε : Atom ζ 0 → ZFSet} {γ : Slots 0} :
    ε[ν; γ]⟦.falseTy⟧ = ∅ :=
  Aczel.pi_truth_id_eq_falsum

theorem con_wf {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (ν : Param 0 → Nat) :
    SemSound E ε ν → E.Con := by
  intro hsound hall
  have ⟨e, he⟩ := hall .falseTy (Expr.falseTy_isType E)
  have hi := hsound he ![] SemCtx.nil
  simpa using hi.mem

end Metalean
