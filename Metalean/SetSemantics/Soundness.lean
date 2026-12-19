/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Environment
public import Metalean.SetSemantics.Nested
public import Metalean.SetSemantics.Structure

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs}

section

variable {E : Env ζ} (m : Env.Model.{u} E)
  (hsep : ∀ (η : Head ζ .init_quot) (l : Level 0), EqualitySeparates fun b x y =>
    (m.interp.get (E.get η).eqHead (fun _ => l)).block ![b, x] (fun i => i.elim0) ⟨0, ![y]⟩)

include hsep

theorem Env.Model.soundness :
    SemSound E m.interp ![] := by
  intro n Γ e₁ e₂ t h γ hρ
  induction h using Defeq.rec
    (motive_2 := fun {_} Γ {_} F₁ _ {_} fd₁ _ q₁ q₂ _ =>
      SemChoiceEq E m.interp Γ F₁ fd₁ q₁ q₂) with
  | @var n Γ v _ _ _ => exact ⟨rfl, hρ.get v⟩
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
    have hbody := ihbody (γ.snoc m.interp[γ]⟦e⟧) (hρ.snoc he.mem)
    have heq : m.interp[γ]⟦Expr.app (.lam t body) e⟧ =
        m.interp[γ]⟦body.inst e⟧ := by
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
    have heq : m.interp[γ]⟦Expr.lam t (.app e.wk (.var (Fin.last n)))⟧ =
        m.interp[γ]⟦e⟧ := by
      simpa! using Aczel.lam_app he.mem
    exact ⟨heq, heq ▸ he.mem⟩
  | @constDF n ℓ' kind Γ η ls _ _ _ =>
    refine ⟨rfl, ?_⟩
    simpa! using m.semDecls η ls
  | @indDF _ _ _ a₁ a₂ s is₁ is₂ hη hl _ _ _ ip ia ii =>
    exact (m.inductiveModel _ _).ind (a₁ := a₁) (a₂ := a₂) hρ hη hl
      (fun p => ip p γ hρ) ia (fun i => ii i γ hρ)
  | @ctorDF _ _ _ a₁ a₂ s c _ _ _ _ _ _ hη hl _ _ _ _ _ _ _ ip ia jf jr _ _ _ =>
    have hp := SemCtx.params (I := (E.get a₁.head).block) (ls := a₁.levels) (ps := a₁.params)
      fun p => (ip p γ hρ).mem
    have ha := SmallInputs.denote (a := a₁) hρ hp fun i δ hδ => (ia i δ hδ).mem
    exact (m.inductiveModel _ _).ctor (a₁ := a₁) (a₂ := a₂) hη hl hp ha
      (fun f => jf f γ hρ) (fun j => jr j γ hρ)
  | @projDF _ _ _ a₁ _ _ _ f _ _ _ h _ _ _ _ _ _ ip ia im _ =>
    have hp := SemCtx.params (I := (E.get a₁.head).block) (ls := a₁.levels) (ps := a₁.params)
      fun p => (ip p γ hρ).mem
    have ha := SmallInputs.denote (a := a₁) hρ hp fun i δ hδ => (ia i δ hδ).mem
    have hm := im γ hρ
    exact ⟨by simp [Expr.denote, hm.eq],
      (m.inductiveModel _ _).projection_mem (a := a₁) h hp ha hm.mem f⟩
  | @projCtor _ _ _ a s c f fs xs _ h _ _ _ _ _ _ _ ip ia jf jr _ ij _ =>
    have hp := SemCtx.params (I := (E.get a.head).block) (ls := a.levels) (ps := a.params)
      fun p => (ip p γ hρ).mem
    have ha := SmallInputs.denote (a := a) hρ hp fun i δ hδ => (ia i δ hδ).mem
    exact ⟨(m.inductiveModel _ _).projection_iota (a := a) h hp ha
      (fun f => (jf f γ hρ).mem) (fun j => (jr j γ hρ).mem) f, (ij γ hρ).mem⟩
  | @recrDF _ _ _ F₁ F₂ s _ _ _ _ hη hl _ _ _ _ _ _ hr _ _ _ _ _ _ ip ia _ ih im ic iq ii ix _ =>
    have hp := SemCtx.params fun p => (ip p γ hρ).mem
    have ha := SmallInputs.denote (a := F₁.args) hρ hp fun i δ hδ => (ia i δ hδ).mem
    exact (m.inductiveModel _ _).recr (F₁ := F₁) (F₂ := F₂) hρ hη hl hp (funext fun p => (ip p γ hρ).eq)
      ha ih hr (fun s => (im s γ hρ).mem) (fun s c => ic s c γ hρ) iq (funext fun i => (ii i γ hρ).eq)
      (ix γ hρ)
  | quotDF _ _ ihα ihr => exact .quot (ihα γ hρ) (ihr γ hρ)
  | quotMkDF _ _ _ ihα ihr iha => exact .quotMk (ihα γ hρ) (ihr γ hρ) (iha γ hρ)
  | @quotLiftDF _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα _ _ ihf ihh iha =>
    exact .quotLift (hsep η _) (ihf γ hρ) (ihh γ hρ) (iha γ hρ)
  | quotIndDF _ _ _ _ _ _ _ _ ihβ ihf iha _ =>
    exact .quotInd (ihβ γ hρ) (ihf γ hρ) (iha γ hρ)
  | @quotIota _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihα _ _ _ ihh iha ihlift _ =>
    exact ⟨SemDefeq.quotIota (hsep η _) (ihh γ hρ) (iha γ hρ),
      (ihlift γ hρ).mem⟩
  | @iota _ _ _ F s c _ _ hl _ _ _ _ _ _ _ _ _ _ _ _ ip ia _ _ _ _ _ jf jr _ il _ =>
    have hp := SemCtx.params (I := (E.get F.args.head).block) (ls := F.args.levels) (ps := F.args.params)
      fun p => (ip p γ hρ).mem
    have ha := SmallInputs.denote (a := F.args) hρ hp fun i δ hδ => (ia i δ hδ).mem
    exact ⟨(m.inductiveModel _ _).iota (F := F) hl hp ha (fun f => (jf f γ hρ).mem)
      (fun j => (jr j γ hρ).mem), (il γ hρ).mem⟩
  | @etaStruct _ _ _ a s c _ _ h _ _ _ _ ip ia ix _ =>
    have hp := SemCtx.params (I := (E.get a.head).block) (ls := a.levels) (ps := a.params)
      fun p => (ip p γ hρ).mem
    have ha := SmallInputs.denote (a := a) hρ hp fun i δ hδ => (ia i δ hδ).mem
    have he := (m.inductiveModel _ _).etaStruct (a := a) h hp ha (ix γ hρ).mem
    exact ⟨he, he.symm ▸ (ix γ hρ).mem⟩
  | @delta _ _ _ η ls _ _ _ _ _ =>
    exact ⟨by simpa! using m.defEq η ls, by simpa! using m.semDecls η ls⟩
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hl _ _ _ ie im ic iq => exact .nested m.inductiveModel ie hl im ic iq

theorem Env.Model.soundness_inst {ℓ : Nat} (ls : Param ℓ → Level 0) :
    SemSound E (m.interp.instL ls) (Level.eval ![] ∘ ls) := by
  intro n Γ e₁ e₂ t h γ hγ
  have hγ' : m.interp[![]] ⊨ γ : Γ{ls} := by
    simpa [SemCtx, Domains.Fits, ← Ctx.entry_instL] using hγ
  have hs := m.soundness hsep (h.instLevel ls) γ hγ'
  exact ⟨by simpa using hs.eq, by simpa using hs.mem⟩

end

@[simp] theorem Expr.denote_falseTy {ν : Param 0 → Nat}
    {ε : SemEnv ζ 0} {γ : Slots 0} :
    ε[ν; γ]⟦.falseTy⟧ = ∅ :=
  Aczel.pi_truth_id_eq_falsum

end Metalean
