/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Reduction
public import Metalean.Syntax.Structure
public import Metalean.Typing.Defs
public import Metalean.Typing.Env.Defs

import Metalean.Injectivity.Inversion
import Metalean.Syntax.Substitution
import Metalean.Typing.Env
import Metalean.Typing.Inversion
import Metalean.Typing.Structure
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e₁ e₂ v t t₁ t₂ : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}

local notation:65 E "[" Γ "]" " ⊢ " e₁:51 " : " t:51 " ⤳ " e₂:lead =>
  E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t

theorem WHRed.beta_defeq {t e : Expr ζ ℓ n}
    {e' : Expr ζ ℓ (n + 1)} {t₁ : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .app (.lam t e') e : t₁ ⤳ e'.inst e := by
  intro hE hΓ hty
  have ⟨_, _, hf, he, _⟩ := Defeq.app_inv hty
  have ⟨_, _, he', hπ⟩ := hf.lam_inv
  have het := (hπ.forallE_inj hE hΓ).1.conv he
  exact Defeq.retype hE hΓ (he'.beta_inst het) hty

theorem WHRed.zeta_defeq :
    E[Γ] ⊢ .letE t v e' : t₁ ⤳ e'.inst v := by
  intro hty
  have ⟨_, ⟨_, ht⟩, hv, he', hr⟩ := hty.letE_inv
  have ⟨_, ht'⟩ := he'.regular
  exact hr.symm.conv (.zeta ht hv ht' he')

theorem WHRed.delta_defeq {nlevels : Nat} {η : Head ζ (.const .def nlevels)}
    {ls : Fin nlevels → Level ℓ} {t : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ .const η ls : t ⤳ (E.get η).defValue{ls}.wkClosed := by
  intro hE hty
  have ⟨u, htype⟩ := (hE.entryWF η).constType (Γ := Γ) ls
  exact hty.const_inv.symm.conv (.delta htype ((hE.entryWF η).defValue ls))

private theorem Defeq.quotMk_conv {η : Head ζ .quot} {l lq : Level ℓ}
    {α αq r rq a : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quotMk η lq αq rq a : .quot η l α r →
    E[Γ] ⊢ a : α ∧
    E[Γ] ⊢ .quotMk η lq αq rq a ≡ .quotMk η l α r a : .quot η l α r := by
  intro hE hΓ h
  obtain ⟨rfl, hα, hr⟩ := h.quotMk_inv.quot_inj hE hΓ
  have ⟨_, _, ha⟩ := h.quotMk_typed
  have ha' := hα.symm.defeqDF ha
  exact ⟨ha', (Defeq.quotMkDF hα hr ha').symm⟩

theorem WHRed.quotIota_defeq
    {η : Head ζ .quot} {l₁ lq l₂ : Level ℓ}
    {α αq r rq β f h a : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η lq αq rq a) : t ⤳ .app f a := by
  intro hE hΓ hty
  have .quotLift (β₁ := β') (f₁ := f') ht hα hr hβ hf hh hmaj := hty.generation
  have ⟨ha, hmk⟩ := hmaj.right.quotMk_conv hE hΓ
  have hleft := Defeq.quotLiftDF hα hr hβ hf hh hmaj
  have hredex := Defeq.quotLiftDF hα.left hr.left hβ.left hf.left hh.left (hmaj.trans hmk)
  have happ : E[Γ] ⊢ .app f' a ≡ .app f a : β' := by
    simpa using hf.app ha
  have hiota := Defeq.quotIota hα.left hr.left hβ.left hf.left hh.left ha hredex.right happ.left
  exact ht.symm.conv (hleft.symm.trans (hredex.trans (hiota.trans happ)))

theorem WHRed.quotIndIota_defeq {η : Head ζ .quot}
    {l lq : Level ℓ} {α αq r rq β f a : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quotInd η l α r β f (.quotMk η lq αq rq a) : t ⤳ .app f a := by
  intro hE hΓ hty
  have .quotInd (α₁ := α') (r₁ := r') (β₁ := β') (a₁ := maj)
    ht hα hr hβ hf hmaj hresult := hty.generation
  have ⟨haa, hmk⟩ := hmaj.right.quotMk_conv hE hΓ
  have hmaj' := hmaj.trans hmk
  have hmotiveApp : E[Γ] ⊢ .app β' maj ≡ .app β' (.quotMk η l α' r' a) : .prop :=
    hβ.left.app hmaj'
  have hredex := Defeq.quotIndDF hα hr hβ hf hmaj hresult
  have happ : E[Γ] ⊢ .app f a : .app β' (.quotMk η l α' r' a) := by
    simpa using hf.right.app haa
  exact ht.symm.conv (.proofIrrel hresult.left hredex.right (.defeqDF hmotiveApp.symm happ))

private theorem Defeq.ctor_conv
    {ι : IndSig} {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is : Subst ζ ℓ (ι.nindices s) n}
    {fds : Subst ζ ℓ (ι.ctors s c).nfields n} {recFds : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ctor a.head s c ls ps as fds recFds : a.ind s is →
    E[Γ] ⊢ .ctor a.head s c ls ps as fds recFds ≡ a.ctor s c fds recFds : a.ind s is := by
  intro hE hΓ h
  let a₀ : IndArgs ζ ℓ n ι := ⟨a.head, ls, ps, as⟩
  have hc : E[Γ] ⊢ a₀.ctor s c fds recFds : a.ind s is := h
  have hres := hc.ctor_result
  have ⟨hl, hp, ha, _⟩ := hres.symm.ind_inj hE hΓ
  have ⟨_, _, hf, hr⟩ := hc.ctor_typed hE hΓ
  exact hres.symm.conv (Defeq.ctor_congr (a₁ := a₀) (a₂ := a) hE (.id hΓ) rfl hl hp ha hf hr)

theorem WHRed.iota_defeq
    {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is : Subst ζ ℓ (ι.nindices s) n}
    {fds : Subst ζ ℓ (ι.ctors s c).nfields n} {recFds : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ F.apply s is (.ctor F.args.head s c ls ps as fds recFds) : t ⤳
      F.iotaRhs E s c fds recFds := by
  intro hE hΓ hty
  have ⟨hp, ha, hP, hh, hr, hm, hc, hq, _, hmaj⟩ := Defeq.recr_typed (F := F) hE hΓ hty
  have hctor := Defeq.ctor_conv (a := F.args) hE hΓ hmaj
  have ⟨_, _, _, hi⟩ := hctor.right.ctor_result.ind_inj hE hΓ
  have hres := Inductive.motiveResult_congr (F := F) (hm s) hi hctor
  have hrec := Defeq.recr (F₁ := F) (F₂ := F) rfl rfl hp ha rfl hP hh rfl hr hm hc hq hi hctor
  have ⟨_, _, hf, hx⟩ := hctor.right.ctor_typed hE hΓ
  have hrhs := F.iotaRhs_hasType hE hΓ hp ha hP hh hr hm hc hq hf hx
  have hlhs := Defeq.defeqDF hres hrec.right
  have hstep : E[Γ] ⊢ F.iotaLhs E s c fds recFds ≡ F.iotaRhs E s c fds recFds :
      F.iotaType E s c fds recFds := by
    cases hr with
    | inl hlarge => exact .iota hlarge hp ha hP hh hm hc hq hf hx hres.right hlhs hrhs
    | inr hu =>
      exact .proofIrrel (by
        simpa [Eliminator.iotaType, Eliminator.targetIndices, Expr.prop, hu] using hres.right)
        hlhs hrhs
  exact hty.recr_result.symm.conv (hrec.trans (.defeqDF hres.symm hstep))

theorem Inductive.IsStructure.projTerm_ctor_defeq
    {ι : IndSig} {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get a.head).block.IsStructure E s c)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {fds : Subst ζ ℓ (ι.ctors s c).nfields n} {recFds : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (f : Fin (ι.ctors s c).nfields) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ h.projTerm a f (.ctor a.head s c ls ps as fds recFds) : t ⤳ fds f := by
  intro hE hΓ hty
  have hty' := hty
  rw [h.projTerm_eq_recr] at hty'
  have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := hty'.recr_typed hE hΓ
  have he := Defeq.ctor_conv hE hΓ hm
  have ⟨_, _, hf, hx⟩ := he.right.ctor_typed hE hΓ
  have hproj := h.projTerm_congr hE (.id hΓ) f rfl rfl hp ha he
  have hiota := h.projTerm_ctor hE (.id hΓ) f hp ha hf hx
  exact Defeq.retype hE hΓ (hproj.trans (Defeq.retype hE hΓ hiota hproj.right)) hty

theorem Inductive.IsStructure.projTerm_congr_defeq
    {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {c₁ c₂ : Fin (ι.nctors s)}
    (h₁ : (E.get a₁.head).block.IsStructure E s c₁) (h₂ : (E.get a₂.head).block.IsStructure E s c₂)
    (hη : a₁.head = a₂.head) {maj₁ maj₂ : Expr ζ ℓ n}
    (f₁ : Fin (ι.ctors s c₁).nfields) (f₂ : Fin (ι.ctors s c₂).nfields)
    (hf : f₁.val = f₂.val) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ h₁.projTerm a₁ f₁ maj₁ : t₁ →
    E[Γ] ⊢ h₂.projTerm a₂ f₂ maj₂ : t₂ →
    (∀ {T₁ T₂ : Expr ζ ℓ n}, E[Γ] ⊢ maj₁ : T₁ → E[Γ] ⊢ maj₂ : T₂ →
      E[Γ] ⊢ maj₁ ≡ maj₂ : T₁) →
    E[Γ] ⊢ h₁.projTerm a₁ f₁ maj₁ ≡ h₂.projTerm a₂ f₂ maj₂ : t₁ := by
  intro hE hΓ hty₁ hty₂ hmaj
  obtain rfl := h₁.ctor_unique c₂
  obtain rfl := Fin.ext hf
  cases a₂ with
  | mk η ls ps as =>
    change a₁.head = η at hη
    subst η
    have hty₁' := hty₁
    have hty₂' := hty₂
    rw [h₁.projTerm_eq_recr] at hty₁'
    rw [h₂.projTerm_eq_recr] at hty₂'
    have ⟨_, _, _, _, _, _, _, _, _, hm₁⟩ := hty₁'.recr_typed hE hΓ
    have ⟨_, _, _, _, _, _, _, _, _, hm₂⟩ := hty₂'.recr_typed hE hΓ
    have hm := hmaj hm₁ hm₂
    have ⟨hl, hp, ha, _⟩ := (Defeq.uniqTy hE hΓ hm.right hm₂).ind_inj hE hΓ
    exact Defeq.retype hE hΓ (h₁.projTerm_congr hE (.id hΓ) f₁ rfl hl hp ha hm) hty₁

theorem Inductive.IsStructure.projRecursive_ctor_defeq
    {ι : IndSig} {a : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get a.head).block.IsStructure E s c)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {fds : Subst ζ ℓ (ι.ctors s c).nfields n} {recFds : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    (j : Fin (ι.ctors s c).nrecFields) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ h.projRecursive a j (.ctor a.head s c ls ps as fds recFds) : t ⤳ recFds j := by
  intro hE hΓ hty
  have hty' := hty
  simp only [Inductive.IsStructure.projRecursive] at hty'
  have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := hty'.recr_typed hE hΓ
  have he := Defeq.ctor_conv hE hΓ hm
  have ⟨_, _, hf, hx⟩ := he.right.ctor_typed hE hΓ
  have hproj := h.projRecursive_congr hE (.id hΓ) j rfl rfl hp ha he
  have hiota := h.projRecursive_ctor hE (.id hΓ) j hp ha hf hx
  exact Defeq.retype hE hΓ (hproj.trans (Defeq.retype hE hΓ hiota hproj.right)) hty

theorem Inductive.IsStructure.projRecursive_congr_defeq
    {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {c₁ c₂ : Fin (ι.nctors s)}
    (h₁ : (E.get a₁.head).block.IsStructure E s c₁) (h₂ : (E.get a₂.head).block.IsStructure E s c₂)
    (hη : a₁.head = a₂.head) {maj₁ maj₂ : Expr ζ ℓ n}
    (j₁ : Fin (ι.ctors s c₁).nrecFields) (j₂ : Fin (ι.ctors s c₂).nrecFields)
    (hj : j₁.val = j₂.val) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ h₁.projRecursive a₁ j₁ maj₁ : t₁ →
    E[Γ] ⊢ h₂.projRecursive a₂ j₂ maj₂ : t₂ →
    (∀ {T₁ T₂ : Expr ζ ℓ n}, E[Γ] ⊢ maj₁ : T₁ → E[Γ] ⊢ maj₂ : T₂ →
      E[Γ] ⊢ maj₁ ≡ maj₂ : T₁) →
    E[Γ] ⊢ h₁.projRecursive a₁ j₁ maj₁ ≡ h₂.projRecursive a₂ j₂ maj₂ : t₁ := by
  intro hE hΓ hty₁ hty₂ hmaj
  obtain rfl := h₁.ctor_unique c₂
  obtain rfl := Fin.ext hj
  cases a₂ with
  | mk η ls ps as =>
    change a₁.head = η at hη
    subst η
    have hty₁' := hty₁
    have hty₂' := hty₂
    simp only [Inductive.IsStructure.projRecursive] at hty₁' hty₂'
    have ⟨_, _, _, _, _, _, _, _, _, hm₁⟩ := hty₁'.recr_typed hE hΓ
    have ⟨_, _, _, _, _, _, _, _, _, hm₂⟩ := hty₂'.recr_typed hE hΓ
    have hm := hmaj hm₁ hm₂
    have ⟨hl, hp, ha, _⟩ := (Defeq.uniqTy hE hΓ hm.right hm₂).ind_inj hE hΓ
    exact Defeq.retype hE hΓ (h₁.projRecursive_congr hE (.id hΓ) j₁ rfl hl hp ha hm) hty₁

theorem Frame.plug_defeq (K : Frame ζ ℓ n) :
    (∀ {t₁}, E[Γ] ⊢ e₁ : t₁ ⤳ e₂) →
    E[Γ] ⊢ K.plug e₁ : t ⤳ K.plug e₂ := by
  intro hred hty
  cases K with
  | app a =>
    have ⟨_, _, hf, he, ht⟩ := hty.app_inv
    exact ht.symm.conv ((hred hf).app he)
  | recr F s is =>
    cases F with
    | mk a vs preds sections u ms cs qs =>
      cases a with
      | mk η ls ps as =>
        have .recr ht hη hl hp ha hv hP hh hu hr hm hc hq hi hj hres := hty.generation
        have hj' := hj.trans (hred hj.right)
        exact ht.symm.conv ((Defeq.recrDF hη hl hp ha hv hP hh hu hr hm hc hq hi hj hres).symm.trans
          (.recr hη hl hp ha hv hP hh hu hr hm hc hq hi hj'))
  | quotLift η l₁ l₂ α r β f h =>
    have .quotLift ht hα hr hβ hf hh ha := hty.generation
    exact ht.symm.conv
      ((Defeq.quotLiftDF hα hr hβ hf hh ha).symm.trans
        (.quotLiftDF hα hr hβ hf hh (ha.trans (hred ha.right))))
  | quotInd η l α r β f =>
    have .quotInd ht hα hr hβ hf ha hresult := hty.generation
    have ha₂ := ha.trans (hred ha.right)
    exact ht.symm.conv
      ((Defeq.quotIndDF hα hr hβ hf ha hresult).symm.trans
        (.quotIndDF hα hr hβ hf ha₂ (hβ.app ha₂)))

theorem WHRed.defeq :
    EnvWF E →
    E ⊢ e₁ ⤳ e₂ →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e₁ : t ⤳ e₂ := by
  intro hE hred hΔ h
  induction hred generalizing Γ t with
  | @frame _ _ K _ ih => exact K.plug_defeq (ih hΔ) h
  | beta => exact WHRed.beta_defeq hE hΔ h
  | zeta => exact WHRed.zeta_defeq h
  | delta => exact WHRed.delta_defeq hE h
  | iota => exact WHRed.iota_defeq hE hΔ h
  | quotIota => exact WHRed.quotIota_defeq hE hΔ h
  | quotIndIota => exact WHRed.quotIndIota_defeq hE hΔ h

theorem WHRedS.defeq :
    EnvWF E →
    E[Γ] ⊢ ok →
    E ⊢ e₁ ⤳* e₂ →
    E[Γ] ⊢ e₁ : t ⤳ e₂ := by
  intro hE hΓ hred hty
  induction hred generalizing t with
  | refl => exact hty
  | tail _ hstep ih =>
    have h := ih hty
    exact h.trans (hstep.defeq hE hΓ h.right)

theorem WHRed.klike_defeq
    {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {is : Subst ζ ℓ (ι.nindices s) n} {maj t : Expr ζ ℓ n}
    {fds : Subst ζ ℓ (ι.ctors s c).nfields n} {recFds : Subst ζ ℓ (ι.ctors s c).nrecFields n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ F.args.ind s is : .prop →
    E[Γ] ⊢ maj : F.args.ind s is →
    E[Γ] ⊢ F.args.ctor s c fds recFds : F.args.ind s is →
    E[Γ] ⊢ F.apply s is maj : t ⤳ F.iotaRhs E s c fds recFds := by
  intro hE hΓ hprop hmaj hctor hrec
  have hm := Defeq.proofIrrel hprop hmaj hctor
  have hr := (Frame.recr F s is).plug_defeq (hm.retype hE hΓ) hrec
  exact hr.trans (WHRed.iota_defeq (F := F) hE hΓ hr.right)

end Metalean
