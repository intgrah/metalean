/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Acceleration.Rule
public import Metalean.Checker.Fast.Conversion.Comparison

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Data.Array
import Metalean.Data.List
import Metalean.Strengthening.Strengthens
import Metalean.Typing.Inductive.PosField
import Metalean.Typing.Env
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.List.OfFn
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean

section

variable {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m}

theorem Ctx.lam_inv {e : Expr ζ ℓ m} {t : Expr ζ ℓ 0} :
    E[.nil] ⊢ Δ.lam e : t →
    E[Δ] ⊢ ok ∧ ∃ u, E[Δ] ⊢ e : u := by
  intro h
  induction Δ generalizing t with
  | nil => exact ⟨.nil, _, h⟩
  | snoc Δ a ih =>
    have ⟨hΔ, _, ht⟩ := ih h
    have ⟨_, ha, he, _⟩ := ht.lam_inv
    exact ⟨hΔ.snoc ha, _, he⟩

theorem Ctx.lam_apps {e t : Expr ζ ℓ m} {σ : Subst ζ ℓ m n} :
    E[Δ] ⊢ ok →
    E[Δ] ⊢ e : t →
    E[Γ] ⊢ σ ⊣ Δ →
    E[Γ] ⊢ (Δ.lam e).wkClosed.apps σ : t.subst σ := by
  intro hΔ he hσ
  induction Δ with
  | nil => simpa [Expr.subst_closed] using he.substitution hσ
  | snoc Δ a ih =>
    have .snoc hΔ ⟨_, ha⟩ := hΔ
    have ⟨_, ht⟩ := he.regular
    have h := ih hΔ (.lamDF ha ht (ha.snocConv ht) he (ha.snocConv he)) hσ.wk_comp
    rw [Expr.subst] at h
    rw [Ctx.lam, Expr.apps_last]
    have hx : E[Γ] ⊢ σ (Fin.last _) : a.subst (Subst.wk.comp σ) := by
      simpa [Expr.wk_subst] using hσ (Fin.last _)
    have h' := h.app hx
    rw [Expr.inst_subst_lift, Subst.extend_wk_comp] at h'
    exact h'

theorem Ctx.lam_apps_inv (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    {e : Expr ζ ℓ m} {t : Expr ζ ℓ n} {σ : Subst ζ ℓ m n} :
    E[Γ] ⊢ (Δ.lam e).wkClosed.apps σ : t →
    E[Γ] ⊢ σ ⊣ Δ := by
  intro h
  induction Δ generalizing t with
  | nil => exact nofun
  | @snoc k Δ a ih =>
    rw [Ctx.lam, Expr.apps_last] at h
    have ⟨_, _, hf, hx, _⟩ := h.app_inv
    have hσ := ih hf
    have hβ := (Checker.Acceleration.Step.lam_apps hE Δ (.lam a e) (Fin.init σ)).eq hΓ hf
    have h' := hβ.right
    rw [Expr.subst] at h'
    have ⟨_, _, _, hp⟩ := h'.lam_inv
    have ha : E[Γ] ⊢ σ (Fin.last k) : a.subst (Subst.wk.comp σ) :=
      (hp.forallE_inj hE hΓ).1.conv hx
    change E[Γ] ⊢ Subst.wk.comp σ ⊣ Δ at hσ
    have hs := SubstEq.extend ha hσ
    rwa [Subst.extend_wk_comp] at hs

end

namespace Checker.Fast

section

variable {ζ : Sigs} {E : Env ζ} {ℓ m n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m}

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {η : Head ζ (.inductive ι)} {π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))}
  {τ : Frontend.FieldPerm (ι.ctors s c)}

theorem subst_fields {a : IndArgs ζ ℓ m ι} {t : Expr ζ ℓ n}
    {ps : Metalean.Subst ζ ℓ m n} {fs : Metalean.Subst ζ ℓ (ι.ctors s c).nfields n}
    {xs : Metalean.Subst ζ ℓ (ι.ctors s c).nposFields n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hps : E[Γ] ⊢ ps ⊣ Δ)
    (h : E[Γ] ⊢ (a.subst ps).ctor s c fs xs : t) :
    E[Γ] ⊢ Fin.append (Fin.append ps fs) xs ⊣
      Δ ++ ((E.get a.head).block.ctors s c).fieldTele a := by
  have ⟨_, _, hf, hx⟩ := h.ctor_typed hE hΓ
  rw [Ctor.fieldTele, ← Tele.append_assoc]
  refine SubstEq.extendFamily (SubstEq.extendFamily hps ?_) ?_
  · intro f
    simpa using hf f
  · intro f
    have hb : Metalean.Subst.comp (Expr.boundVars m (ι.ctors s c).nfields 0)
        (Fin.append ps fs : Metalean.Subst ζ ℓ (m + (ι.ctors s c).nfields) n) = fs := by
      funext i
      simp [Metalean.Subst.comp, Expr.boundVars, Expr.subst]
    simpa [Ctor.positiveFieldTeleAux, Ctx.ofTypes, hb] using hx f

private def fieldOrder (n : Nat) (χ : CtorSig) (τ : Frontend.FieldPerm χ) :
    Fin (n + χ.nfields + χ.nposFields) ≃ Fin (n + (χ.nfields + χ.nposFields)) :=
  (finCongr (Nat.add_assoc ..)).trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Equiv.refl _) τ.symm).trans finSumFinEquiv))

private theorem fields_eq {α : Type} (n : Nat) (χ : CtorSig) (τ : Frontend.FieldPerm χ)
    (ys : Fin (n + (χ.nfields + χ.nposFields)) → α) :
    let (ps, fs, xs) := Frontend.ctorArgs n χ τ ys
    Fin.append (Fin.append ps fs) xs = ys ∘ fieldOrder n χ τ := by
  dsimp [Frontend.ctorArgs, Frontend.splitPermuted]
  rw [Fin.append_assoc]
  funext i
  simp only [Function.comp_apply, fieldOrder, Equiv.trans_apply, finCongr_apply]
  generalize Fin.cast _ i = j
  cases j using Fin.addCases with
  | left => simp [Fin.appendEquiv]
  | right i =>
    simp [Fin.appendEquiv]
    cases i using Fin.addCases <;> simp

theorem FInductive.ctor_subst (ls : Param ι.nlevels → Level ℓ)
    (ys : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) n) :
    let (ps, fs, xs) := Frontend.ctorArgs (ι.nparams + ι.nnestables) (ι.ctors s c) τ ys
    (FInductive.ctor η s c π τ){ls}.subst ys =
      (((FInductive.args η π Expr.var){ls}).subst ps).ctor s c fs xs := by
  simp [FInductive.ctor, FInductive.args, Frontend.ctorArgs, Frontend.splitPermuted,
    Fin.appendEquiv, IndArgs.ctor]
  rfl

private theorem subst_permute {k : Nat} {Θ : Ctx ζ ℓ 0 k} (hE : E ⊢ ok)
    (hΔ : E[Δ] ⊢ ok) (hΘ : E[Θ] ⊢ ok) (p : Fin k ≃ Fin m)
    (h : E[Δ] ⊢ Expr.var ∘ p ⊣ Θ)
    {ys : Metalean.Subst ζ ℓ m n} (hs : E[Γ] ⊢ ys ∘ p ⊣ Θ) :
    E[Γ] ⊢ ys ⊣ Δ := by
  let w : Normalisation.Extension E Θ Δ (Expr.var ∘ p) :=
    ⟨p, p.injective, fun _ => rfl, h, hΔ⟩
  let r : Metalean.Subst ζ ℓ m k := Expr.var ∘ p.symm
  have cancel {l : Nat} (σ : Metalean.Subst ζ ℓ m l) : r.comp (σ ∘ p) = σ := by
    funext i
    simp [r, Metalean.Subst.comp, Expr.subst]
  have hi := SubstWF.id hΔ
  rw [← cancel Metalean.Subst.id] at hi
  have ht := reflectSubst hE hΘ w hΔ (τ := r) (fun i => ⟨_, hΘ.var (p.symm i)⟩) hi
  exact cancel ys ▸ SubstWF.comp ht hs

private theorem subst_ctor {P : Ctx ζ ℓ 0 (ι.nparams + ι.nnestables)}
    {ls : Param ι.nlevels → Level ℓ} {t : Expr ζ ℓ n}
    {ys : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hps : E[Γ] ⊢ (fun i => ys (i.castAdd _)) ⊣ P)
    (h : E[Γ] ⊢ (FInductive.ctor η s c π τ){ls}.subst ys : t) :
    let a := (FInductive.args η π Expr.var){ls}
    E[Γ] ⊢ ys ∘ fieldOrder (ι.nparams + ι.nnestables) (ι.ctors s c) τ ⊣
      P ++ ((E.get a.head).block.ctors s c).fieldTele a := by
  rw [FInductive.ctor_subst] at h
  dsimp only at h ⊢
  rw [← fields_eq]
  exact subst_fields hE hΓ hps h

theorem FInductive.ctor_eq {P : Ctx ζ ℓ 0 (ι.nparams + ι.nnestables)}
    {ls : Param ι.nlevels → Level ℓ}
    {Ξ : Ctx ζ ℓ 0 (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))}
    {u : Expr ζ ℓ 0}
    (hE : E ⊢ ok) (hP : E[P] ⊢ ok)
    (ha : E[P] ⊢ (FInductive.args η π Expr.var){ls} ≡
      (FInductive.args η π Expr.var){ls} args)
    (ht : E[.nil] ⊢ Ξ.lam (FInductive.ctor η s c π τ){ls} : u)
    (hvs : E[Ξ] ⊢ Metalean.Subst.wkN _ ⊣ P)
    {ys : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) n}
    (hΓ : E[Γ] ⊢ ok) (hps : E[Γ] ⊢ (fun i => ys (i.castAdd _)) ⊣ P)
    {t : Expr ζ ℓ n} (h : E[Γ] ⊢ (FInductive.ctor η s c π τ){ls}.subst ys : t) :
    E[Γ] ⊢ (FInductive.ctor η s c π τ){ls}.subst ys ≡
      (Ξ.lam (FInductive.ctor η s c π τ){ls}).wkClosed.apps ys : t := by
  have ⟨hΞ, _, he⟩ := Ctx.lam_inv ht
  have hfields := ((hE.entryWF η).block.ctors s c).fieldTele hE hP ha.params ha.inputs
  have h₁ := subst_ctor (ys := Metalean.Subst.id) (ls := ls)
    (η := η) (s := s) (c := c) (π := π) (τ := τ) hE hΞ hvs (by simpa using he)
  have h₂ := subst_ctor hE hΓ hps h
  have hs := subst_permute hE hΞ (hfields.appendCtxWF hP) _ h₁ h₂
  have hb := Checker.Acceleration.Step.lam_apps hE Ξ (FInductive.ctor η s c π τ){ls} ys
  exact (hb.eq hΓ (Ctx.lam_apps hΞ he hs)).symm.retype hE hΓ h

private theorem sortParams (us : Fin m → Level ℓ) :
    ∃ P : Ctx ζ ℓ 0 m, E[P] ⊢ ok ∧ ∀ i, P.get i = .sort (us i) := by
  induction m with
  | zero => exact ⟨.nil, .nil, nofun⟩
  | succ m ih =>
    have ⟨P, hP, hget⟩ := ih (fun i => us i.castSucc)
    refine ⟨P.snoc (.sort (us (Fin.last m))), hP.snoc ⟨_, .sortDF⟩, ?_⟩
    intro i
    cases i using Fin.lastCases <;> simp [hget, Expr.wk]

private theorem input_zero {k : Nat} (hk : k = 0) (Δ : Ctx ζ ℓ n (n + k))
    (x : Expr ζ ℓ n) (l : Level ℓ) :
    (E[Γ ++ Δ] ⊢ x.applyBound k : .sort l) ↔ E[Γ] ⊢ x : .sort l := by
  subst k
  rw [eq_of_heq (Δ.heq_nil le_rfl)]
  rfl

private theorem inputs_perm {P : Ctx ζ ℓ 0 (ι.nparams + ι.nnestables)}
    {ls : Param ι.nlevels → Level ℓ} (hp : ι.nparams = 0) (ha : ∀ i, ι.arity i = 0)
    (hP : ∀ i : Fin ι.nnestables,
      P.get (π.symm (i.natAdd ι.nparams)) = .sort ((E.get η).block.inputLevels i){ls})
    {ys : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) n}
    {t : Expr ζ ℓ n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ (FInductive.ctor η s c π τ){ls}.subst ys : t) :
    E[Γ] ⊢ (fun i => ys (i.castAdd _)) ⊣ P := by
  rw [FInductive.ctor_subst] at h
  have ⟨_, hin, _, _⟩ := h.ctor_typed hE hΓ
  intro v
  obtain ⟨w, rfl⟩ := π.symm.surjective v
  cases w using Fin.addCases with
  | left i => exact (i.cast hp).elim0
  | right i =>
    rw [hP]
    have hi := hin i
    simp only [FInductive.args, Frontend.splitPermuted, Fin.appendEquiv, Equiv.symm_mk,
      Equiv.coe_fn_mk, Function.comp_apply, IndArgs.head_instL, IndArgs.levels_instL,
      Level.inst_param_tuple, IndArgs.params_instL, Expr.instL_var_tuple, IndArgs.inputs_instL,
      Expr.instL_applyBound, Expr.inst_var, Expr.applyBound_subst, Expr.subst] at hi
    exact (input_zero (ha i) _ _ _).mp hi

theorem Interpretation.Declares.ctor_eq {D : Interpretation ζ} {p : Nat}
    (h : D.Declares p (FInductive.ctor η s c π τ)) (hE : E ⊢ ok)
    (ht : ∀ f, D.code p ι.nlevels = some f → ∃ t, E[.nil] ⊢ f : t)
    (hp : ι.nparams = 0) (ha : ∀ i, ι.arity i = 0)
    (ls : Param ι.nlevels → Level ℓ)
    (ys : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)) n) :
    ∃ f, D.code p ι.nlevels = some f ∧
      Acceleration.Step E ((FInductive.ctor η s c π τ){ls}.subst ys) (f{ls}.wkClosed.apps ys) := by
  have ⟨Ξ, he⟩ := h
  have ⟨_, hu⟩ := ht _ he
  have ht := hu.instLevel ls
  simp only [Ctx.inst_nil, Ctx.lam_instL] at ht
  refine ⟨_, he, ⟨?_⟩⟩
  intro Γ t hΓ h
  let us : Fin (ι.nparams + ι.nnestables) → Level ℓ :=
    Fin.append (fun i => (i.cast hp).elim0) (fun i => ((E.get η).block.inputLevels i){ls}) ∘ π
  have ⟨P, hP, hget⟩ := sortParams (E := E) us
  have hi (i : Fin ι.nnestables) :
      P.get (π.symm (i.natAdd ι.nparams)) = .sort ((E.get η).block.inputLevels i){ls} := by
    simp [hget, us]
  have hargs : E[P] ⊢ (FInductive.args η π Expr.var){ls} ≡
      (FInductive.args η π Expr.var){ls} args := by
    refine ⟨rfl, rfl, fun i => (i.cast hp).elim0, ?_⟩
    intro i
    simp only [FInductive.args, Frontend.splitPermuted, Fin.appendEquiv, Equiv.symm_mk,
      Equiv.coe_fn_mk, Function.comp_apply, IndArgs.head_instL, IndArgs.levels_instL,
      Level.inst_param_tuple, IndArgs.params_instL, Expr.instL_var_tuple, IndArgs.inputs_instL,
      Expr.instL_applyBound, Expr.inst_var]
    apply (input_zero (ha i) _ _ _).mpr
    rw [← hi]
    exact hP.var _
  have ⟨hΞ, _, hc⟩ := Ctx.lam_inv ht
  have hvs := inputs_perm (ys := Metalean.Subst.id) (s := s) (c := c) (τ := τ)
    hp ha hi hE hΞ (by simpa using hc)
  simpa using FInductive.ctor_eq hE hP hargs ht hvs hΓ (inputs_perm hp ha hi hE hΓ h) h

end

section

open Acceleration

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : LocalArena} {ρ : Nat → Option Nat}
  {p q r nf : Nat} {I : FInductive} {decl : FConst}
  {t f : ExprId} {ls : Array LevelId} {ps : Array ExprId}

theorem Interpretation.Valid.inductive (hv : D.Valid F E)
    (hi : F.inductive? p = some I) (s : Fin I.sig.nsorts) (hs : s.val = I.sort) :
    I.numParams = I.sig.nparams + I.sig.nnestables ∧
    I.numIndices = I.sig.nindices s ∧ I.ctors.size = I.sig.nctors s ∧
    I.hasEta = I.sig.hasEta[s] ∧ I.hasProjections = I.sig.hasProjections[s] := by
  have ⟨c, hc, hj⟩ := Option.bind_eq_some_iff.mp hi
  have ⟨_, _, _, _, _, _, _, hd⟩ := hv.entries _ _ hc
  split at hj
  case h_1 i he =>
    rw [he] at hd
    cases hd with
    | @«inductive» _ J ι _ s' hJ hι _ hs' hn hj' hc he hp _ _ =>
      cases Option.some.inj (hJ.symm.trans hj)
      subst ι
      cases Fin.ext (hs.trans hs')
      exact ⟨hn, hj', hc, he, hp⟩
  cases hj

theorem FEnv.Fields.projectible (h : F.Fields D) (hw : D.WF F E)
    (hi : F.inductive? p = some I) (hp : I.hasProjections ∨ I.hasEta)
    (hc : I.ctors[0]? = some q) (hd : F.get? q = some decl) (he : decl.entry = .ctor r nf) :
    ∃ (η : Head ζ (.inductive I.sig)) (s : Fin I.sig.nsorts) (c : Fin (I.sig.nctors s))
      (π : Equiv.Perm (Fin (I.sig.nparams + I.sig.nnestables)))
      (τ : Frontend.FieldPerm (I.sig.ctors s c))
      (Δ : Ctx ζ I.sig.nlevels 0 (I.sig.nparams + I.sig.nnestables))
      (Θ : Ctx ζ I.sig.nlevels (I.sig.nparams + I.sig.nnestables)
        (I.sig.nparams + I.sig.nnestables + I.sig.nindices s))
      (Ξ : Ctx ζ I.sig.nlevels (I.sig.nparams + I.sig.nnestables)
        (I.sig.nparams + I.sig.nnestables +
          ((I.sig.ctors s c).nfields + (I.sig.ctors s c).nposFields))),
      Projectible I.sig s c ∧ (I.hasEta → IsStructure I.sig s c) ∧
      I.numParams = I.sig.nparams + I.sig.nnestables ∧
      nf = (I.sig.ctors s c).nfields + (I.sig.ctors s c).nposFields ∧
      D.code p I.sig.nlevels = some ((Δ ++ Θ).lam (FInductive.ind η s π)) ∧
      D.code q I.sig.nlevels = some ((Δ ++ Ξ).lam (FInductive.ctor η s c π τ)) ∧
      ∀ j, D.field p j.val = some (τ j).val := by
  have ⟨η, s, π, Δ, Θ, _, hs, hd₁, hcs⟩ := h p I hi
  have ⟨hn, _, _, hη, hproj⟩ := hw.valid.inductive hi s hs
  have hflags := (hw.env.entryWF η).block.flags
  have hp' : I.sig.hasProjections[s] := by
    rcases hp with hp | hp
    · exact hproj ▸ hp
    exact (hflags.eta s (hη ▸ hp)).1
  have ⟨_, hnum, hidx⟩ := hflags.projections s hp'
  let c : Fin (I.sig.nctors s) := ⟨0, by omega⟩
  have ⟨q', d, τ, Ξ, hq', hd', he', hd₂, hfield⟩ := hcs c
  have hq : q' = q := Option.some.inj (hq'.symm.trans hc)
  subst q'
  cases Option.some.inj (hd'.symm.trans hd)
  have hn' := (FEntry.ctor.inj (he.symm.trans he')).2
  have hpr : Projectible I.sig s c :=
    ⟨fun i => Fin.ext (by dsimp [c]; omega), ⟨fun i => (i.cast hidx).elim0⟩, hp'⟩
  refine ⟨η, s, c, π, τ, Δ, Θ, Ξ, hpr, ?_, hn, hn', hd₁, hd₂, hfield (hproj.symm ▸ hp')⟩
  intro h
  exact ⟨hpr, (hflags.eta s (hη ▸ h)).2 s c, hη ▸ h⟩

theorem ExprId.Spine.levels {m : Nat} {u : Expr ζ m 0} (hs : Spine a t f ps)
    (hf : a.node? f = some (.const p ls)) (hw : D.WF F E) (hd : D.code p m = some u)
    (h : Caches.Realized a D E t.Typable) :
    ls.size = m := by
  have ⟨_, _, _, _, _, _, _, _, ht, _⟩ := h
  have ⟨_, hc, hl⟩ := hw.supported.code _ _ _ hd
  exact (hs.levels_eq hf ht hw hc).trans hl

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {η : Head ζ (.inductive ι)} {π : Equiv.Perm (Fin (ι.nparams + ι.nnestables))}
  {τ : Frontend.FieldPerm (ι.ctors s c)}
  {Δ : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nnestables)}
  {Θ : Ctx ζ ι.nlevels (ι.nparams + ι.nnestables)
    (ι.nparams + ι.nnestables + ι.nindices s)}
  {Ξ : Ctx ζ ι.nlevels (ι.nparams + ι.nnestables)
    (ι.nparams + ι.nnestables + ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))}

theorem FInductive.ind_subst (us : Param ι.nlevels → Level ℓ)
    (xs : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables) n)
    (is : Metalean.Subst ζ ℓ (ι.nindices s) n) :
    (FInductive.ind η s π){us}.subst (Fin.append xs is) =
      (((FInductive.args η π Expr.var){us}).subst xs).ind s is := by
  simp [FInductive.ind, FInductive.args, Frontend.splitPermuted, Fin.appendEquiv, IndArgs.ind]
  rfl

private theorem wkN_append {k : Nat} {Γ' : Ctx ζ ℓ n (n + k)}
    (h : E[Γ ++ Γ'] ⊢ ok) :
    E[Γ ++ Γ'] ⊢ Metalean.Subst.wkN k ⊣ Γ := by
  intro v
  have cv := h.var (v.castAdd k)
  rw [Ctx.get_append, Expr.wkN_eq_subst] at cv
  exact cv

private theorem args_typed {u : Expr ζ ι.nlevels 0}
    (hE : E ⊢ ok) (h : Projectible ι s c)
    (ht : E[.nil] ⊢ (Δ ++ Θ).lam (FInductive.ind η s π) : u)
    (us : Param ι.nlevels → Level ℓ) :
    E[Δ{us}] ⊢ ok ∧ E[Δ{us}] ⊢ (FInductive.args η π Expr.var){us} ≡
      (FInductive.args η π Expr.var){us} args := by
  have hu := ht.instLevel us
  simp only [Ctx.inst_nil, Ctx.lam_instL, Ctx.instL_append] at hu
  have ⟨hΓ, _, hi⟩ := Ctx.lam_inv hu
  have hΔ := hΓ.teleWF.of_append.1.ctxWF
  have hσ : E[Δ{us}] ⊢ Fin.append Metalean.Subst.id h.indices ⊣ Δ{us} ++ Θ{us} :=
    SubstEq.extendFamily (SubstWF.id hΔ) (fun i => h.no_indices.elim i)
  have he := hi.substitution hσ
  rw [FInductive.ind_subst, IndArgs.subst_id] at he
  have ⟨hp, ha, _⟩ := he.ind_typed hE hΔ
  exact ⟨hΔ, rfl, rfl, hp, ha⟩

theorem FInductive.ind_arity (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hs : ExprId.Spine a t f ps) (hf : a.node? f = some (.const p ls))
    (hc : D.Declares p (FInductive.ind η s π)) (hl : ls.size = ι.nlevels)
    {u : Expr ζ ℓ n} (hd : ExprId.Denotes a D ρ 0 t u) (ht : E[Γ] ⊢ u typ) :
    ps.size = ι.nparams + ι.nnestables + ι.nindices s := by
  have ⟨_, ht⟩ := ht
  apply hc.exact_arity hE hs hf hd hl hΓ ht (Mode.Typed.sort_ne_forallE hE hΓ)
  intro σ xs v w h
  rw [← Fin.append_castAdd_natAdd (f := xs), FInductive.ind_subst] at h
  exact Mode.Typed.sort_ne_forallE hE hΓ _ _ h.ind_result.symm

theorem FInductive.ctor_arity {ι' : IndSig}
    {v : IndArgs ζ ℓ n ι'} {s' : Fin ι'.nsorts} {is : Metalean.Subst ζ ℓ (ι'.nindices s') n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hs : ExprId.Spine a t f ps) (hf : a.node? f = some (.const p ls))
    (hc : D.Declares p (FInductive.ctor η s c π τ)) (hl : ls.size = ι.nlevels)
    {u : Expr ζ ℓ n} (hd : ExprId.Denotes a D ρ 0 t u) (ht : E[Γ] ⊢ u : v.ind s' is) :
    ps.size = ι.nparams + ι.nnestables +
      ((ι.ctors s c).nfields + (ι.ctors s c).nposFields) := by
  apply hc.exact_arity hE hs hf hd hl hΓ ht (Mode.Typed.ind_ne_forallE hE hΓ)
  intro σ xs v w h
  rw [FInductive.ctor_subst] at h
  exact Mode.Typed.ind_ne_forallE hE hΓ _ _ h.ctor_result.symm

theorem ExprId.Spine.ind_params {e : Expr ζ ℓ n}
    (hs : ExprId.Spine a t f ps) (hf : a.node? f = some (.const p ls))
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hc : D.code p ι.nlevels = some ((Δ ++ Θ).lam (FInductive.ind η s π)))
    (hl : ls.size = ι.nlevels) (hd : ExprId.Denotes a D ρ 0 t e) (ht : E[Γ] ⊢ e typ) :
    ∃ (σ : Param ι.nlevels → RawLevel ℓ)
      (xs : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables) n)
      (is : Metalean.Subst ζ ℓ (ι.nindices s) n),
      let us := fun i => (⟦σ i⟧ : Level ℓ)
      let v := ((FInductive.args η π Expr.var){us}).subst xs
      LevelId.Arguments a ls σ ∧ List.Forall₂ (ExprId.Denotes a D ρ 0) ps.toList
        (List.ofFn xs ++ List.ofFn is) ∧ E[Γ] ⊢ xs ⊣ Δ{us} ∧ E[Γ] ⊢ e ≡ v.ind s is typ := by
  have hlen := FInductive.ind_arity hE hΓ hs hf (η := η) (s := s) (π := π) ⟨_, hc⟩ hl hd ht
  obtain ⟨σ, ys, hσ, hy, rfl⟩ := hs.const_denotes hf hd hc hl
  have ⟨l, ht⟩ := ht
  let us := fun i => (⟦σ i⟧ : Level ℓ)
  obtain ⟨zs, rfl⟩ := List.exists_ofFn
    (show ys.length = ι.nparams + ι.nnestables + ι.nindices s by
      simpa [hlen] using hy.length_eq.symm)
  have ⟨⟨xs, is⟩, hz⟩ := (Fin.appendEquiv _ _).surjective zs
  rw [← show Fin.append xs is = zs from hz] at ht hy ⊢
  rw [← Expr.apps_eq_appList, Ctx.lam_instL, Ctx.instL_append] at ht ⊢
  have hargs := Ctx.lam_apps_inv hE hΓ ht
  have hβ := Step.lam_apps hE (Δ{us} ++ Θ{us}) (FInductive.ind η s π){us} (Fin.append xs is)
  rw [FInductive.ind_subst] at hβ
  refine ⟨σ, xs, is, hσ, by simpa using hy, ?_, .ofDefEq (hβ.eq hΓ ht)⟩
  intro i
  simpa using hargs (i.castAdd _)

theorem ExprId.Spine.struct_ext (hs : Spine a t f ps)
    (hw : D.WF F E) (hfields : F.Fields D)
    (hf : a.node? f = some (.const p ls)) (hi : F.inductive? p = some I)
    (hη : I.hasEta) (hc : I.ctors[0]? = some q)
    (hd : F.get? q = some decl) (he : decl.entry = .ctor r nf)
    (ht : Caches.Realized a D E t.IsType) :
    Caches.Stable a D E fun b D' E' Γ ρ => ∀ {u e₁ e₂},
      Denotes b D' ρ 0 t u → E'[Γ] ⊢ e₁ : u → E'[Γ] ⊢ e₂ : u →
      (∀ j < nf, ∀ k, D'.field p j = some k → ∀ v,
        E'[Γ] ⊢ .proj k e₁ : v → E'[Γ] ⊢ .proj k e₂ : v →
        E'[Γ] ⊢ .proj k e₁ ≡ .proj k e₂ : v) →
      E'[Γ] ⊢ e₁ ≡ e₂ : u := by
  have ⟨η, s, c, π, τ, Δ, Θ, Ξ, _, hη', _, hn, hi', _, hfield⟩ :=
    hfields.projectible hw hi (.inr hη) hc hd he
  subst nf
  have hl := hs.levels hf hw hi' ht.typable
  intro ζ' b D' E' pre hb _ hd' hE ℓ n Γ ρ _ hΓ u e₁ e₂ hu h₁ h₂ eq
  have hcode := hd'.code _ _ _ hi'
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ind_map] at hcode
  arena_mono b at hs hf
  have ⟨_, _, _, _, _, _, hv⟩ := hs.ind_params hf hE hΓ hcode hl hu h₁.regular
  have ⟨_, ht⟩ := hv.right
  have ⟨hps, ha, _⟩ := ht.ind_typed hE hΓ
  have hproj (j : Fin ((I.sig.ctors s c).nfields + (I.sig.ctors s c).nposFields)) :=
    eq _ (τ.symm j).isLt j.val
      (by simpa using hd'.field _ _ _ (hfield (τ.symm j)))
  apply hv.symm.conv
  exact (hη' hη).ext hE (.id hΓ) hps ha (hv.conv h₁) (hv.conv h₂)
    (fun f => hproj (f.castAdd _) _) (fun f => hproj (f.natAdd _) _)

theorem ExprId.Spine.rebuild (hs : Spine a t f ps)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hf : a.node? f = some (.const p ls))
    (h : Projectible ι s c) (hc : D.code p ι.nlevels = some ((Δ ++ Θ).lam (FInductive.ind η s π)))
    {v w : Expr ζ ι.nlevels 0} (hv : E[.nil] ⊢ (Δ ++ Θ).lam (FInductive.ind η s π) : v)
    (hw : E[.nil] ⊢ (Δ ++ Ξ).lam (FInductive.ctor η s c π τ) : w)
    (hl : ls.size = ι.nlevels) {d u : Expr ζ ℓ n} (hd : Denotes a D ρ 0 t u)
    (ht : E[Γ] ⊢ d : u) :
    ∃ (σ : Param ι.nlevels → RawLevel ℓ) (xs : Metalean.Subst ζ ℓ (ι.nparams + ι.nnestables) n),
      let us := fun j => (⟦σ j⟧ : Level ℓ)
      let ys := Fin.append xs fun j => Expr.proj (τ j).val d
      let e := ((Δ ++ Ξ).lam (FInductive.ctor η s c π τ)){us}.wkClosed.apps ys
      LevelId.Arguments a ls σ ∧ List.Forall₂ (Denotes a D ρ 0) ps.toList (List.ofFn xs) ∧
      E[Γ] ⊢ e : u ∧ (IsStructure ι s c → E[Γ] ⊢ d ≡ e : u) := by
  have ⟨σ, xs, is, hσ, hx, hxs, hu⟩ := hs.ind_params hf hE hΓ hc hl hd ht.regular
  have hi : List.ofFn is = [] := List.ofFn_eq_nil_iff.mpr (by
    by_contra hn
    exact h.no_indices.elim ⟨0, Nat.pos_of_ne_zero hn⟩)
  rw [hi, List.append_nil] at hx
  rw [h.indices_eq is] at hu
  refine ⟨σ, xs, hσ, hx, ?_⟩
  let us := fun j => (⟦σ j⟧ : Level ℓ)
  let ys := Fin.append xs fun j => Expr.proj (τ j).val d
  let v := ((FInductive.args η π Expr.var){us}).subst xs
  have he : (FInductive.ctor η s c π τ){us}.subst ys = h.rebuildTerm v d := by
    rw [FInductive.ctor_subst]
    simp [ys, v, Projectible.rebuildTerm]
  have ⟨_, hvt⟩ := hu.right
  have ⟨hps, ha, _⟩ := hvt.ind_typed hE hΓ
  have hr := h.rebuildTerm_hasType hE (.id hΓ) h.indices hps ha (hu.conv ht)
  have hΔ := args_typed hE h hv us
  have hw' := hw.instLevel us
  simp only [Ctx.inst_nil, Ctx.lam_instL, Ctx.instL_append] at hw'
  have hvs := wkN_append (Ctx.lam_inv hw').1
  have hb := FInductive.ctor_eq hE hΔ.1 hΔ.2 hw' hvs (ys := ys) hΓ
    (by simpa [ys] using hxs) (t := v.ind s h.indices) (by rw [he]; exact hr)
  rw [he] at hb
  rw [Ctx.lam_instL, Ctx.instL_append]
  exact ⟨hu.symm.conv hb.right, fun hη => hu.symm.conv
    ((hη.rebuildTerm_eta hE (.id hΓ) hps ha (hu.conv ht)).trans hb)⟩

end

open Std.WP

set_option experimental.vcgen true

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ}
  {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {a : LocalArena} {ρ : Nat → Option Nat}
  {p q r nf idx : Nat} {I : FInductive} {decl : FConst}
  {e t f z : ExprId} {ls : Array LevelId} {ps xs : Array ExprId}

def ExprId.Projects (e : ExprId) (j : Nat) (t r : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {d u}, Denotes a D ρ 0 e d → Denotes a D ρ 0 t u → E[Γ] ⊢ d : u →
    ∃ v, Denotes a D ρ 0 r v ∧ E[Γ] ⊢ .proj j d : v

def ExprId.Eta (e t r : ExprId) : Caches.Claim :=
  fun a D E Γ ρ => ∀ {d u}, Denotes a D ρ 0 e d → Denotes a D ρ 0 t u → E[Γ] ⊢ d : u →
    ∃ v, Denotes a D ρ 0 r v ∧ E[Γ] ⊢ d ≡ v : u

theorem ExprId.Denotes.const_of_arguments {k : Nat} {v : Expr ζ m 0}
    {σ : Param m → RawLevel ℓ} (hn : a.node? f = some (.const p ls))
    (hc : D.code p m = some v) (hs : ls.size = m) (hl : LevelId.Arguments a ls σ) :
    Denotes a D ρ k f (v{fun j => (⟦σ j⟧ : Level ℓ)}.wkClosed : Expr ζ ℓ n) := by
  apply const_of_size hn hc hs
  intro j
  cases hl with
  | nil => exact (j.cast hs.symm).elim0
  | inst h =>
    have ⟨_, hx, hd⟩ := h j
    rw [Array.getElem?_eq_getElem (by omega)] at hx
    cases Option.some.inj hx
    exact hd

private def Projections (a : LocalArena) (p : Nat) (e : ExprId) (n : Nat) (xs : Array ExprId) :
    Prop :=
  List.Forall₂ (fun j x => a.node? x = some (.proj p j e)) (Array.range n).toList xs.toList

private theorem Projections.mono {b : LocalArena} (h : Projections a p e nf xs)
    (hb : b.Extends a) : Projections b p e nf xs :=
  h.imp fun _ _ hn => hb.node hn

private theorem Projections.denotes {d : Expr ζ ℓ n} {ys : Metalean.Subst ζ ℓ m n}
    (h : Projections a p e nf xs)
    (hy : List.Forall₂ (ExprId.Denotes a D ρ 0) ps.toList (List.ofFn ys))
    (hd : ExprId.Denotes a D ρ 0 e d) {js : Fin nf → Nat}
    (hj : ∀ i, D.field p i.val = some (js i)) :
    List.Forall₂ (ExprId.Denotes a D ρ 0) (ps ++ xs).toList
      (List.ofFn (Fin.append ys fun i => .proj (js i) d)) := by
  rw [Array.toList_append, List.ofFn_fin_append]
  refine List.rel_append hy ?_
  have ⟨he, hh⟩ := Array.forall₂_toList.mp h
  refine Array.forall₂_ofFn.mpr ⟨by simpa using he, ?_⟩
  intro j
  refine .proj ?_ (hj j) hd
  simpa using hh ⟨j.val, by simp⟩

private theorem projections_spec (p : Nat) (e : ExprId) (n : Nat)
    (post : Array ExprId → Caches → Prop) :
    ⦃ fun s => s.ValidReplacements ∧ ∀ xs s', Subst.Extends s' s →
      Projections s'.arena p e n xs → post xs s' ⦄
    projections p e n
    ⦃ post; fun _ _ => True ⦄ := by
  apply Subst.mapM_spec _ _ (fun a i x => a.node? x = some (.proj p i e))
    (fun h he => he.node h)
  intro i post
  vcgen
  case vc1 hv hp _ _ he hn => exact hp _ _ (.of_caches he hv) hn

private theorem etaStruct_eq {b : LocalArena} {i : ExprId}
    (hw : D.WF F E) (hfields : F.Fields D) (ht : Caches.Realized a D E t.IsType)
    (hs : ExprId.Spine a t f ps) (hf : a.node? f = some (.const p ls))
    (hi : F.inductive? p = some I) (hη : I.hasEta)
    (hq : I.ctors[0]? = some q) (hd : F.get? q = some decl) (he : decl.entry = .ctor r nf)
    (hb : b.Extends a) (hc : b.node? i = some (.const q ls))
    (hx : Projections b p e nf xs)
    (hz : ExprId.Apps b i (ps ++ xs) z) :
    Caches.Stable b D E (e.Eta t z) := by
  have ⟨η, s, c, π, τ, Δ, Θ, Ξ, hp, hη', _, hn, hi', hc', hfield⟩ :=
    hfields.projectible hw hi (.inr hη) hq hd he
  subst nf
  have hl := hs.levels hf hw hi' ht.typable
  have ⟨_, hty⟩ := hw.typed hi'
  have ⟨_, hct⟩ := hw.typed hc'
  intro ζ' b' D' E' pre _ _ hd hE ℓ n Γ ρ _ hΓ d u h₁ h₂ h
  arena_mono b' at hs hf hc hz hx
  have hcode := hd.code _ _ _ hi'
  have hctor := hd.code _ _ _ hc'
  have hty' := hty.map pre
  have hct' := hct.map pre
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ind_map] at hcode hty'
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ctor_map] at hctor hct'
  have ⟨σ, ys, hσ, hy, _, het⟩ := hs.rebuild hE hΓ hf hp hcode hty' hct' hl h₂ h
  refine ⟨_, ?_, het (hη' hη)⟩
  rw [Expr.apps_eq_appList]
  apply ExprId.Denotes.apps_list (xs := ps ++ xs) (.const_of_arguments hc hctor hl hσ) hz
  exact hx.denotes hy h₁ (js := fun j => (τ j).val) (fun j => hd.field _ _ _ (hfield j))

theorem etaStruct_spec (hw : D.WF F E) (hfields : F.Fields D) (t e : ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E t.IsType)
      (fun v a => ∀ r, v = some r → Caches.Stable a D E (e.Eta t r)) (etaStruct F t e) := by
  intro post
  constructor
  intro s ⟨hv, ht, hp⟩
  vcgen [etaStruct, projections_spec, apps_result_spec]
  all_goals try exact hp _ _ hv (.refl _) (by simp)
  case vc2 he _ => exact (hv.mono he).translations.replacements
  case vc3 hs _ _ hf _ hi hη hq _ hd _ _ he _ _ hb hc _ _ ha hx _ s' ha' hr =>
    arena_mono s' at hc hx
    apply hp _ _ (((hv.mono hb).of_subst ha).mono ha') (by arena_mono)
    rintro z ⟨⟩
    exact etaStruct_eq hw hfields ht hs hf hi (Bool.and_eq_true _ _ |>.mp hη).1 hq hd he
      (by arena_mono) hc hx hr

theorem FCtx.Denotes.of_list {ys : Metalean.Subst ζ ℓ m n}
    (h : List.Forall₂ (ExprId.Denotes a D ρ 0) xs.toList (List.ofFn ys)) :
    FCtx.Denotes a D ρ xs ys := by
  obtain ⟨rfl, hp⟩ := Array.forall₂_ofFn.mp h
  simpa using FCtx.Denotes.ofFn hp

private inductive Foralls (s : Export.Source) (i : Export.ExprRef) :
    Nat → Export.ExprRef → Prop where
  | nil : Foralls s i 0 i
  | snoc {n j d b} {h : (Export.ExprNode.forallE d b).Below j.idx} :
    Foralls s i n j →
    s.view j = some ⟨.forallE d b, h⟩ →
    Foralls s i (n + 1) b

theorem FEnv.Reads.forallE_view {lps : List Lean.Name} {i d b : Export.ExprRef}
    {hn : (Export.ExprNode.forallE d b).Below i.idx} {v : Expr ζ lps.length n}
    (ht : F.Reads D lps i v) (h : F.source.view i = some ⟨.forallE d b, hn⟩) :
    ∃ u w, F.Reads D lps d u ∧ F.Reads D lps b w ∧ v = Expr.forallE u w := by
  have ⟨j, hj, hv⟩ := FEnv.Reads.view (e := v) (D := D) h
  cases hv.mp ht with
  | forallE h hd hb =>
    cases Option.some.inj (h.symm.trans hj)
    exact ⟨_, _, hd, hb, rfl⟩
  | _ => grind

private theorem Foralls.applied {lps : List Lean.Name} {i j : Export.ExprRef}
    {u : Expr ζ lps.length 0} {us : Param lps.length → Level ℓ} {f t : Expr ζ ℓ n}
    {ys : Metalean.Subst ζ ℓ m n}
    (h : Foralls F.source i m j) (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hu : F.Reads D lps i u) (hf : E[Γ] ⊢ f : u{us}.wkClosed)
    (ht : E[Γ] ⊢ f.apps ys : t) :
    ∃ v, F.Reads D lps j v ∧ E[Γ] ⊢ f.apps ys : v{us}.subst ys := by
  induction h generalizing t with
  | nil => exact ⟨u, hu, by simpa [Expr.subst_closed] using hf⟩
  | @snoc m j d b h h₁ h₂ ih =>
    rw [Expr.apps_last] at ht ⊢
    have ⟨_, _, hfx, hx, _⟩ := ht.app_inv
    have ⟨_, hv, hty⟩ := ih (ys := Metalean.Subst.wk.comp ys) hfx
    obtain ⟨_, _, _, hb, rfl⟩ := hv.forallE_view h₂
    rw [Expr.inst_forallE, Expr.subst] at hty
    have hd := (Defeq.uniqTy hE hΓ hfx hty).forallE_inj hE hΓ
    have he := hty.app (hd.1.conv hx)
    rw [Expr.inst_subst_lift, Metalean.Subst.extend_wk_comp] at he
    exact ⟨_, hb, he⟩

private theorem Foralls.domain {lps : List Lean.Name} {i j d b : Export.ExprRef}
    {hn : (Export.ExprNode.forallE d b).Below j.idx}
    {u : Expr ζ lps.length 0} {us : Param lps.length → Level ℓ} {f x t : Expr ζ ℓ n}
    {ys : Metalean.Subst ζ ℓ m n} {zs : List (Expr ζ ℓ n)}
    (h : Foralls F.source i m j) (hd : F.source.view j = some ⟨.forallE d b, hn⟩)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hu : F.Reads D lps i u) (hf : E[Γ] ⊢ f : u{us}.wkClosed)
    (ht : E[Γ] ⊢ f.appList (List.ofFn ys ++ x :: zs) : t) :
    ∃ v, F.Reads D lps d v ∧ E[Γ] ⊢ x : v{us}.subst ys := by
  rw [Expr.appList_append, ← Expr.apps_eq_appList] at ht
  have ⟨⟨_, happ⟩, _⟩ := Defeq.appList_inv (f := (f.apps ys).app x) (xs := zs) ht
  have ⟨_, _, hfx, hx, _⟩ := happ.app_inv
  have ⟨_, hv, hty⟩ := h.applied hE hΓ hu hf hfx
  obtain ⟨_, _, hd, _, rfl⟩ := hv.forallE_view hd
  rw [Expr.inst_forallE, Expr.subst] at hty
  exact ⟨_, hd, ((Defeq.uniqTy hE hΓ hfx hty).forallE_inj hE hΓ).1.conv hx⟩

private theorem Foralls.translate {ζ' : Sigs} {E' : Env ζ'} {D' : Interpretation ζ'}
    {Γ : Ctx ζ' ℓ 0 n} {k : Nat} {u : Expr ζ k 0} {σ : Param k → RawLevel ℓ}
    {j d b : Export.ExprRef} {hn : (Export.ExprNode.forallE d b).Below j.idx}
    {G : FCtx} {v : Translation} {ys : Metalean.Subst ζ' ℓ m n}
    {x t : Expr ζ' ℓ n} {zs : List (Expr ζ' ℓ n)}
    (h : Foralls F.source decl.type m j) (hd : F.source.view j = some ⟨.forallE d b, hn⟩)
    (hw : D.WF F E) (hc : F.get? q = some decl) (hu : D.code q k = some u)
    (pre : E.Prefix E') (hD : D'.Extends pre.sigs D) (hE : E' ⊢ ok) (hΓ : E'[Γ] ⊢ ok)
    (ha : a.WF) (hv : Translation.Valid F a decl.levelParams ls G 0 d v)
    (hl : LevelId.Arguments a ls σ) (hy : FCtx.Denotes a D' ρ G ys)
    (ht : E'[Γ] ⊢ ((u.map pre.sigs){fun j => (⟦σ j⟧ : Level ℓ)}.wkClosed).appList
      (List.ofFn ys ++ x :: zs) : t) :
    ∃ w, ExprId.Denotes a D' ρ 0 v.value w ∧ E'[Γ] ⊢ x : w := by
  obtain rfl := hw.supported.code_levels hc hu
  have ⟨_, _, _, _, hcode, hr, hf, _⟩ := hw.valid.entries _ _ hc
  cases Option.some.inj (hcode.symm.trans hu)
  have ⟨_, hr', hty⟩ := h.domain hd hE hΓ (hr.map hD)
    (((hf.map pre).instLevel (fun j => (⟦σ j⟧ : Level ℓ))).wkClosed) ht
  exact ⟨_, hv.closed ha hl hy hr', hty⟩

private theorem proj_args {α : Type} {m n j : Nat} (xs : Fin m → α) (ys : Fin n → α)
    (hj : j < n) :
    List.ofFn (Fin.append xs ys) =
      List.ofFn (Fin.append xs fun i : Fin j => ys (i.castLE hj.le)) ++
        ys ⟨j, hj⟩ :: (List.ofFn ys).drop (j + 1) := by
  have hdrop := List.drop_eq_getElem_cons (by simpa using hj : j < (List.ofFn ys).length)
  have h := List.take_append_drop j (List.ofFn ys)
  rw [← Fin.ofFn_take_eq_take_ofFn hj.le ys, hdrop] at h
  simpa using! h.symm

private theorem projType_eq {a' : LocalArena} {j d b : Export.ExprRef}
    {hn : (Export.ExprNode.forallE d b).Below j.idx} {v : Translation}
    (hw : D.WF F E) (hfields : F.Fields D) (ht : Caches.Realized a D E t.IsType)
    (hs : ExprId.Spine a t f ps) (hf : a.node? f = some (.const p ls))
    (hi : F.inductive? p = some I) (hp : I.hasProjections) (hps : ps.size = I.numParams)
    (hq : I.ctors[0]? = some q) (hd : F.get? q = some decl) (he : decl.entry = .ctor r nf)
    (hj : idx < nf) (hb : Foralls F.source decl.type (ps.size + idx) j)
    (hview : F.source.view j = some ⟨.forallE d b, hn⟩)
    (ha' : a'.Extends a) (hx : Projections a' p e idx xs)
    (hv : Translation.Valid F a' decl.levelParams ls (ps ++ xs) 0 d v) :
    ∃ k, D.field p idx = some k ∧ Caches.Stable a' D E (e.Projects k t v.value) := by
  have ⟨η, s, c, π, τ, Δ, Θ, Ξ, hpr, _, hnp, hn, hi', hc', hfield⟩ :=
    hfields.projectible hw hi (.inl hp) hq hd he
  subst nf
  refine ⟨_, hfield ⟨idx, hj⟩, ?_⟩
  have hl := hs.levels hf hw hi' ht.typable
  have ⟨_, hty⟩ := hw.typed hi'
  have ⟨_, hct⟩ := hw.typed hc'
  rw [hps, hnp] at hb
  intro ζ' a'' D' E' pre he ha hd' hE ℓ n Γ ρ _ hΓ x u h₁ h₂ h
  arena_mono a'' at hs hf hx
  have hcode := hd'.code _ _ _ hi'
  have hty' := hty.map pre
  have hct' := hct.map pre
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ind_map] at hcode hty'
  simp only [Ctx.map_lam, Ctx.map_append, FInductive.ctor_map] at hct'
  have ⟨σ, ys, hσ, hy, heq, _⟩ := hs.rebuild hE hΓ hf hpr hcode hty' hct' hl h₂ h
  let js := fun i : Fin idx => (τ (i.castLE hj.le)).val
  have hg := FCtx.Denotes.of_list (hx.denotes hy h₁ (js := js)
    (fun i => hd'.field _ _ _ (hfield (i.castLE hj.le))))
  rw [Expr.apps_eq_appList, proj_args _ _ hj] at heq
  apply hb.translate hview hw hd hc' pre hd' hE hΓ ha (hv.arena he) hσ hg
    (zs := (List.ofFn fun i => Expr.proj (τ i).val x).drop (idx + 1)) (t := u)
  simpa using heq

theorem projType_spec (hw : D.WF F E) (hfields : F.Fields D) (p idx : Nat) (e t : ExprId) :
    CheckM.Spec F D E (fun a => Caches.Realized a D E t.IsType)
      (fun r a => ∃ j, D.field p idx = some j ∧ Caches.Stable a D E (e.Projects j t r))
      (projType F p idx e t) := by
  intro post
  constructor
  intro s ⟨hv, ht, hp⟩
  vcgen [projType, projections_spec] invariants
  | inv1 => fun pref _ v s' => s' = s ∧ Foralls F.source ctor.type pref.length v
  case vc1 => exact .nil
  case vc2 => exact hv.translations.replacements
  case vc3 he _ => exact (hv.of_subst he).translations
  case vc4 ps hs _ _ hf hq hi hpr _ hc hd _ _ he hj _ _ _ hforalls v hview _ _ hu
      _ _ ha hx _ _ ha' _ _ ht' _ _ _ =>
    cases v
    cases hu
    rw [show (ForIn.toList [:ps.size + idx]).length = ps.size + idx by simp] at hforalls
    rw [eq_of_beq hq] at hf
    have ⟨hproj, hps⟩ := Bool.and_eq_true _ _ |>.mp hpr
    apply hp _ _ ((hv.of_subst ha).extend ha') (by arena_mono)
    exact projType_eq hw hfields ht hs hf hi hproj (eq_of_beq hps) hc hd he hj hforalls
      hview (by arena_mono) (hx.mono ha'.caches.arena) ht'
  case vc5 hforalls v hview _ _ hu =>
    cases v
    cases hu
    simpa using Foralls.snoc hforalls hview

end Checker.Fast

end Metalean
