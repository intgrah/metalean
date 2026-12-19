/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Reduction
public import Metalean.Typing.Env.Defs

import Metalean.Injectivity.Inversion
import Metalean.Typing.Structure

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

private theorem Defeq.quotMk_conv {η : Head ζ .init_quot} {l lq : Level ℓ}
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
    {η : Head ζ .init_quot} {l₁ lq l₂ : Level ℓ}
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

theorem WHRed.quotIndIota_defeq {η : Head ζ .init_quot}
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

theorem WHRed.proj_defeq
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {xs : Subst ζ ℓ (ι.ctors s c).nrecFields n}
    {f : (ι.ctors s c).Field} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .proj f.index (.ctor η s c ls ps as fs xs) : t ⤳ Sum.elim fs xs f := by
  intro hE hΓ hty
  have ⟨ι', a, s', c', h, f', hf', hp, ha, hm, ht⟩ := hty.proj_typed hE hΓ
  let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
  have hres := Defeq.ctor_result (a₂ := b) hm
  obtain ⟨rfl, hη, hs⟩ := TypeEq.ind_head hE hΓ hres
  obtain rfl := eq_of_heq hs
  obtain rfl := h.ctor_unique c
  have hf : f' = f := CtorSig.Field.index_injective hf'
  subst f'
  have hhead : a.head = η := eq_of_heq hη
  subst η
  have he := Defeq.ctor_conv hE hΓ hm
  have ⟨_, _, hf, hx⟩ := he.right.ctor_typed hE hΓ
  have hproj := h.projection_congr hE (.id hΓ) f rfl rfl hp ha he
  have hiota := h.projection_ctor hE (.id hΓ) f hp ha hf hx
  exact ht.symm.conv (hproj.trans (Defeq.retype hE hΓ hiota hproj.right))

theorem Defeq.proj_congr_defeq
    {idx : Nat} {maj₁ maj₂ : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .proj idx maj₁ : t₁ →
    (∀ {T}, E[Γ] ⊢ maj₁ : T → E[Γ] ⊢ maj₁ ≡ maj₂ : T) →
    E[Γ] ⊢ .proj idx maj₁ ≡ .proj idx maj₂ : t₁ := by
  intro hE hΓ hty hmaj
  obtain ⟨_, _, _, _, h, f, rfl, hp, ha, hm, ht⟩ := hty.proj_typed hE hΓ
  exact ht.symm.conv (h.projection_congr hE (.id hΓ) f rfl rfl hp ha (hmaj hm))

theorem Frame.plug_defeq (K : Frame ζ ℓ n) (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (∀ {t₁}, E[Γ] ⊢ e₁ : t₁ ⤳ e₂) →
    E[Γ] ⊢ K.plug e₁ : t ⤳ K.plug e₂ := by
  intro hred hty
  cases K with
  | app a =>
    have ⟨_, _, hf, he, ht⟩ := hty.app_inv
    exact ht.symm.conv ((hred hf).app he)
  | proj => exact Defeq.proj_congr_defeq hE hΓ hty hred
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
  | @frame _ _ K _ ih => exact K.plug_defeq hE hΔ (ih hΔ) h
  | beta => exact WHRed.beta_defeq hE hΔ h
  | zeta => exact WHRed.zeta_defeq h
  | delta => exact WHRed.delta_defeq hE h
  | proj => exact WHRed.proj_defeq hE hΔ h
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
  have hr := (Frame.recr F s is).plug_defeq hE hΓ (hm.retype hE hΓ) hrec
  exact hr.trans (WHRed.iota_defeq (F := F) hE hΓ hr.right)

end Metalean
