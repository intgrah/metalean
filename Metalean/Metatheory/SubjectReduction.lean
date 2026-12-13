/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Defs
public import Metalean.Typing.Env.Defs
public import Metalean.Syntax.Reduction
public import Metalean.Syntax.Structure
import Metalean.Typing.Inversion
import Metalean.Typing.Env
import Metalean.Typing.Structure
import Metalean.Typing.Substitution
import Metalean.Syntax.Substitution
import Metalean.Metatheory.Unique

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {e₁ e₂ v t t₁ t₂ : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}

local notation:65 E "[" Γ "]" " ⊢ " e₁:51 " : " t:51 " ⤳ " e₂:lead =>
  E[Γ] ⊢ e₁ : t → E[Γ] ⊢ e₁ ≡ e₂ : t

theorem Defeq.retype :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢ e₁ : t₂ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₂ :=
  fun hE hΓ h ht₂ => (Defeq.uniqTy hE hΓ h.left ht₂).conv h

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
  have ⟨α', r', β', f', h', maj, hα, hr, hβ, hf, hh, hmaj, ht⟩ :=
    Defeq.quotLift_prem hty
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
  have ⟨α', r', β', f', maj, hα, hr, hβ, hf, hmaj, hresult, ht⟩ :=
    Defeq.quotInd_prem hty
  have ⟨haa, hmk⟩ := hmaj.right.quotMk_conv hE hΓ
  have hmaj' := hmaj.trans hmk
  have hmotiveApp : E[Γ] ⊢ .app β' maj ≡ .app β' (.quotMk η l α' r' a) : .prop :=
    hβ.left.app hmaj'
  have hredex := Defeq.quotIndDF hα hr hβ hf hmaj hresult
  have happ : E[Γ] ⊢ .app f a : .app β' (.quotMk η l α' r' a) := by
    simpa using hf.right.app haa
  exact ht.symm.conv (.proofIrrel hresult.left hredex.right (.defeqDF hmotiveApp.symm happ))

private theorem Defeq.ctor_conv
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ctor η s c ls₂ ps₂ fds recFds : .ind η s ls₁ ps₁ is →
    E[Γ] ⊢ .ctor η s c ls₂ ps₂ fds recFds ≡ .ctor η s c ls₁ ps₁ fds recFds :
      .ind η s ls₁ ps₁ is := by
  intro hE hΓ h
  have ⟨_, ht⟩ := h.ctor_result.symm.sort_uniq hE hΓ
  obtain ⟨rfl, hps, _⟩ := ht.ind_inj hE hΓ
  have ⟨_, hf, hr⟩ := h.ctor_typed hE
  have hB := (hE.entryWF η).block
  exact h.ctor_result.symm.conv (.ctorDF hps hf hr
    (fun f => (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hps (fun g _ => hf g))
    (fun f => ((hB.ctors s c).recursiveFieldExpr_congr hB.params rfl f hps hf).choose_spec)
    ((hE.entryWF η).ctorType s c hps hf))

theorem WHRed.iota_defeq
    {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .recr η s ls₁ u ps₁ ms mins is (.ctor η s c ls₂ ps₂ fds recFds) : t ⤳
      (E.get η).block.iotaRhs η ls₁ u ps₁ ms mins s c fds recFds := by
  intro hE hΓ hty
  have hB := (hE.entryWF η).block
  have ⟨ha, hp, hm, hc, _, hj⟩ := hty.recr_typed hE hΓ
  have hj' := hj.ctor_conv hE hΓ
  have ⟨_, ht⟩ := hj'.right.ctor_result.sort_uniq hE hΓ
  have ⟨_, _, hi⟩ := ht.ind_inj hE hΓ
  have hres := Inductive.motiveResult_congr (hm s) hi hj'
  have hrec := Defeq.recrDF ha hp hm hc hi hj' hres
  have ⟨_, hf, hr⟩ := hj'.right.ctor_typed hE
  have hiota := Defeq.iota ha hp hm hc hf hr hres.right (.defeqDF hres hrec.right)
    (hB.iotaRhs_hasType ha hΓ hp hm hc hf hr)
  exact hty.recr_result.symm.conv (hrec.trans (.defeqDF hres.symm hiota))

theorem Inductive.IsStructure.projTerm_ctor_defeq
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (h : (E.get η).block.IsStructure s c)
    {ls ls₂ : Fin ι.nlevels → Level ℓ} {ps ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} (f : Fin (ι.ctors s c).nfields) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ h.projTerm η ls ps f (.ctor η s c ls₂ ps₂ fds recFds) : t ⤳ fds f := by
  intro hE hΓ hty
  have hB := (hE.entryWF η).block
  have hty' := hty
  rw [Inductive.IsStructure.projTerm_eq_recr] at hty'
  have ⟨_, hps, _, _, _, hmaj⟩ := hty'.recr_typed hE hΓ
  have hctor := hmaj.ctor_conv hE hΓ
  obtain rfl : recFds = h.recursive := funext h.no_recursive.elim
  have ⟨_, hf, _⟩ := hctor.right.ctor_typed hE
  have hiota := h.projTerm_ctor hB f fds hΓ hps hctor.right hf
  have hcongr := h.projTerm_congr hB f hps hctor
  exact Defeq.retype hE hΓ (hcongr.trans (Defeq.retype hE hΓ hiota hcongr.right)) hty

theorem Inductive.IsStructure.projTerm_congr_defeq
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c₁ c₂ : Fin (ι.nctors s)}
    (h₁ : (E.get η).block.IsStructure s c₁) (h₂ : (E.get η).block.IsStructure s c₂)
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {maj₁ maj₂ : Expr ζ ℓ n} (f₁ : Fin (ι.ctors s c₁).nfields)
    (f₂ : Fin (ι.ctors s c₂).nfields) (hf : f₁.val = f₂.val) :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ h₁.projTerm η ls₁ ps₁ f₁ maj₁ : t₁ →
    E[Γ] ⊢ h₂.projTerm η ls₂ ps₂ f₂ maj₂ : t₂ →
    (∀ {T₁ T₂ : Expr ζ ℓ n}, E[Γ] ⊢ maj₁ : T₁ → E[Γ] ⊢ maj₂ : T₂ →
      E[Γ] ⊢ maj₁ ≡ maj₂ : T₁) →
    E[Γ] ⊢ h₁.projTerm η ls₁ ps₁ f₁ maj₁ ≡ h₂.projTerm η ls₂ ps₂ f₂ maj₂ : t₁ := by
  intro hE hΓ hty₁ hty₂ hmajD
  obtain rfl := h₁.ctor_unique c₂
  obtain rfl := Fin.ext hf
  have hB := (hE.entryWF η).block
  have hty₁' := hty₁
  have hty₂' := hty₂
  rw [Inductive.IsStructure.projTerm_eq_recr] at hty₁' hty₂'
  have ⟨_, _, _, _, _, hmaj₁⟩ := hty₁'.recr_typed hE hΓ
  have ⟨_, _, _, _, _, hmaj₂⟩ := hty₂'.recr_typed hE hΓ
  have hm := hmajD hmaj₁ hmaj₂
  have ⟨_, hindEq⟩ := (Defeq.uniqTy hE hΓ hm.right hmaj₂).sort_uniq hE hΓ
  obtain ⟨rfl, hps, _⟩ := hindEq.ind_inj hE hΓ
  have hcongr := h₁.projTerm_congr hB f₁ hps hm
  exact Defeq.retype hE hΓ hcongr hty₁

theorem Frame.plug_defeq (K : Frame ζ ℓ n) :
    EnvWF E →
    E[Γ] ⊢ ok →
    (∀ {t₁}, E[Γ] ⊢ e₁ : t₁ ⤳ e₂) →
    E[Γ] ⊢ K.plug e₁ : t ⤳ K.plug e₂ := by
  intro hE hΓ hred hty
  cases K with
  | app a =>
    have ⟨_, _, hf, he, ht⟩ := hty.app_inv
    exact ht.symm.conv ((hred hf).app he)
  | recr η s ls l ps ms mins is =>
    have ⟨ha, hp, hm, hc, hi, hj⟩ := hty.recr_typed hE hΓ
    have hj' := hred hj
    exact hty.recr_result.symm.conv
      (.recrDF ha hp hm hc hi hj' (Inductive.motiveResult_congr (hm s) hi hj'))
  | quotLift η l₁ l₂ α r β f h =>
    have ⟨_, _, _, _, _, _, hα, hr, hβ, hf, hh, ha, ht⟩ := hty.quotLift_prem
    exact ht.symm.conv
      ((Defeq.quotLiftDF hα hr hβ hf hh ha).symm.trans
        (.quotLiftDF hα hr hβ hf hh (ha.trans (hred ha.right))))
  | quotInd η l α r β f =>
    have ⟨_, _, _, _, _, hα, hr, hβ, hf, ha, hresult, ht⟩ := hty.quotInd_prem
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
    {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {maj t : Expr ζ ℓ n}
    {fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ind η s ls ps is : .prop →
    E[Γ] ⊢ maj : .ind η s ls ps is →
    E[Γ] ⊢ .ctor η s c ls ps fds recFds : .ind η s ls ps is →
    E[Γ] ⊢ .recr η s ls l ps ms mins is maj : t ⤳
      (E.get η).block.iotaRhs η ls l ps ms mins s c fds recFds := by
  intro hE hΓ hprop hmaj hctor hrec
  have hm := Defeq.proofIrrel hprop hmaj hctor
  have hr := (Frame.recr η s ls l ps ms mins is).plug_defeq hE hΓ (hm.retype hE hΓ) hrec
  exact hr.trans (WHRed.iota_defeq hE hΓ hr.right)

end Metalean
