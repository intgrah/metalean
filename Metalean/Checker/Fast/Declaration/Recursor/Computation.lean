/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Reduction.Projection
public import Metalean.Checker.Fast.Declaration.Recursor.Install
public import Metalean.Checker.Fast.Declaration.Recursor.Telescope

import Metalean.Checker.Fast.Arena.Preservation
import Metalean.Syntax.Inductive.Iota.Naturality
import Metalean.Typing.Env
import Metalean.Typing.Inductive.PosField
import Metalean.Checker.Fast.Reduction.Recursor
import Metalean.Data.Array
import Metalean.Data.List

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP Acceleration

set_option experimental.vcgen true

section

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ m n k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {s : Fin ι.nsorts}

def FRecursor.minor (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  (Γ.lam e).wkClosed.apps Metalean.Subst.id

theorem FRecursor.minor_eq {e t : Expr ζ ℓ n} (hE : E ⊢ ok)
    (hΓ : E[Γ] ⊢ ok) (hj : E[Γ] ⊢ e : t) :
    E[Γ] ⊢ minor Γ e ≡ e : t := by
  have ht := Ctx.lam_apps hΓ hj (.id hΓ)
  have he := (Step.lam_apps hE Γ e Metalean.Subst.id).eq hΓ ht
  rw [Expr.subst_id, Expr.subst_id] at he
  exact he

theorem FRecursor.minor_inv {R : Eliminator ζ m k ι} {Θ : Ctx ζ m 0 k}
    {c : Fin (ι.nctors s)} {e : Expr ζ m k} (hm : R.minor s c = minor Θ e)
    (pre : E.Prefix E') (hE : E' ⊢ ok)
    {Γ : Ctx ζ' ℓ 0 n} (hΓ : E'[Γ] ⊢ ok) (us : Param m → Level ℓ)
    (σ : Metalean.Subst ζ' ℓ k n) {is : Metalean.Subst ζ' ℓ (ι.nindices s) n}
    {x t : Expr ζ' ℓ n} (ht : E'[Γ] ⊢ (((R.map pre.sigs){us}).subst σ).apply s is x : t) :
    E'[Γ] ⊢ σ ⊣ (Θ.map pre.sigs){us} := by
  have ⟨_, _, _, _, _, _, h, _⟩ := ht.recr_typed hE hΓ
  have he := h s c
  change E'[Γ] ⊢ ((R.minor s c).map pre.sigs){us}.subst σ : _ at he
  simp only [hm, minor, Expr.map_apps, Expr.map_wkClosed, Ctx.map_lam, Expr.instL_apps,
    Expr.instL_wkClosed, Ctx.lam_instL, Expr.subst_apps, Expr.wkClosed_subst] at he
  exact Ctx.lam_apps_inv hE hΓ he

end

namespace FRule

section

variable {ζ ζ' : Sigs} {E : Env ζ} {E' : Env ζ'} {ℓ m n k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {s : Fin ι.nsorts}

variable {χ : CtorSig}

def rhsTerm (τ : Frontend.FieldPerm χ) (j : Fin k)
    (hs : Fin m → Expr ζ ℓ (k + (χ.nfields + χ.nposFields))) :
    Expr ζ ℓ (k + χ.nfields + χ.nposFields) :=
  let args : Metalean.Subst ζ ℓ k (k + χ.nfields + χ.nposFields) :=
    (Metalean.Subst.wkN χ.nfields).comp (Metalean.Subst.wkN χ.nposFields)
  let fields := Fin.append (Expr.boundVars k χ.nfields χ.nposFields)
    (Expr.boundVars (k + χ.nfields) χ.nposFields 0) ∘ τ
  ((args j).apps fields).apps fun i => (hs i).subst (Fin.append args fields)

private theorem rhsTerm_subst {ℓ' : Nat} {τ : Frontend.FieldPerm χ} (j : Fin k)
    (hs : Fin m → Expr ζ ℓ' (k + (χ.nfields + χ.nposFields)))
    (pre : ζ ≤ ζ') (ls : Param ℓ' → Level ℓ)
    (args : Metalean.Subst ζ' ℓ k n)
    (fields : Metalean.Subst ζ' ℓ (χ.nfields + χ.nposFields) n) :
    let (fs, xs) := Frontend.splitPermuted τ fields
    ((rhsTerm τ j hs).map pre){ls}.subst (Fin.append (Fin.append args fs) xs) =
      (args j).appList (List.ofFn fields ++
        List.ofFn fun i => ((hs i).map pre){ls}.subst (Fin.append args fields)) := by
  let fs := (Frontend.splitPermuted τ fields).1
  let xs := (Frontend.splitPermuted τ fields).2
  have hfields : Fin.append fs xs ∘ τ = fields :=
    (τ.eq_comp_symm _ _).mp
      ((Fin.appendEquiv χ.nfields χ.nposFields).apply_symm_apply (fields ∘ τ.symm))
  let σ := Fin.append (Fin.append args fs) xs
  let vs : Metalean.Subst ζ ℓ' k (k + χ.nfields + χ.nposFields) :=
    (Metalean.Subst.wkN χ.nfields).comp (Metalean.Subst.wkN χ.nposFields)
  let ys : Metalean.Subst ζ ℓ' (χ.nfields + χ.nposFields) (k + χ.nfields + χ.nposFields) :=
    Fin.append (Expr.boundVars k χ.nfields χ.nposFields)
      (Expr.boundVars (k + χ.nfields) χ.nposFields 0) ∘ τ
  have hv : Metalean.Subst.comp (vs.map pre){ls} σ = args := by
    funext i
    change σ ((i.castAdd χ.nfields).castAdd χ.nposFields) = _
    simp [σ]
  have hy : Metalean.Subst.comp (ys.map pre){ls} σ = fields := by
    funext i
    rw [← congrFun hfields i]
    simp only [ys, Metalean.Subst.comp, InstLevel.inst_tuple, Metalean.Subst.map_apply,
      Function.comp_apply]
    generalize τ i = j
    cases j using Fin.addCases <;> simp [σ, Expr.boundVars]
  change (((((vs j).apps ys).apps fun i => (hs i).subst (Fin.append vs ys)).map pre){ls}).subst
      σ = _
  simp only [Expr.map_apps, Expr.instL_apps, Expr.subst_apps, InstLevel.inst_tuple,
    Expr.map_subst, Expr.instL_subst, Expr.subst_subst, Metalean.Subst.map_append]
  change (((Metalean.Subst.comp (vs.map pre){ls} σ j).apps
    (Metalean.Subst.comp (ys.map pre){ls} σ)).apps fun i => ((hs i).map pre){ls}.subst
      (Metalean.Subst.comp (Fin.append (vs.map pre) (ys.map pre)){ls} σ)) = _
  rw [Metalean.Subst.instL_append, Metalean.Subst.append_comp, hv, hy]
  simp [Expr.apps_eq_appList, Expr.appList]

private theorem subst_iota {Θ : Ctx ζ ℓ 0 k} {Q : Eliminator ζ ℓ k ι}
    {args : Metalean.Subst ζ ℓ k n} {is : Metalean.Subst ζ ℓ (ι.nindices s) n}
    {a : IndArgs ζ ℓ n ι} {c : Fin (ι.nctors s)}
    {fs : Metalean.Subst ζ ℓ (ι.ctors s c).nfields n}
    {xs : Metalean.Subst ζ ℓ (ι.ctors s c).nposFields n} {t : Expr ζ ℓ n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ args ⊣ Θ)
    (ht : E[Γ] ⊢ (Q.subst args).apply s is (a.ctor s c fs xs) : t) :
    E[Γ] ⊢ Fin.append (Fin.append args fs) xs ⊣
      Θ ++ ((E.get Q.args.head).block.ctors s c).fieldTele Q.args ∧
    E[Γ] ⊢ (Q.subst args).apply s is (a.ctor s c fs xs) ≡
      (Q.subst args).iotaRhs E s c fs xs : t := by
  have ⟨_, _, _, _, _, _, _, _, _, hc⟩ := ht.recr_typed hE hΓ
  have hhead : a.head = Q.args.head :=
    eq_of_heq (TypeEq.ind_head hE hΓ hc.ctor_result).2.1.symm
  cases a with
  | mk η ls ps as =>
    change η = _ at hhead
    subst η
    have ⟨hl, hp, hi, _⟩ := hc.ctor_result.symm.ind_inj hE hΓ
    have ⟨_, _, hf, hx⟩ := hc.ctor_typed hE hΓ
    have hctor := Defeq.ctor_congr (a₁ := ⟨Q.args.head, ls, ps, as⟩)
      (a₂ := Q.args.subst args) hE (.id hΓ) ⟨rfl, hl, hp, hi⟩ hf hx
    exact ⟨subst_fields hE hΓ ha hctor.right, WHRed.iota_defeq hE hΓ ht⟩

def Equation (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (R : Eliminator ζ ℓ n ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (τ : Frontend.FieldPerm (ι.ctors s c))
    (j : Fin n) (hs : Fin m → Expr ζ ℓ (n + ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))) :
    Prop :=
  let f := (ι.ctors s c).nfields
  let p := (ι.ctors s c).nposFields
  let σ := (Metalean.Subst.wkN f).comp (Metalean.Subst.wkN p)
  ∃ ty, Rule E (Γ ++ ((E.get R.args.head).block.ctors s c).fieldTele R.args)
    ((R.subst σ).iotaRhs E s c (Expr.boundVars n f p) (Expr.boundVars (n + f) p 0))
    (rhsTerm τ j hs) ty

theorem denotes {F : FEnv} {D : Interpretation ζ} {r : FRecursor} {rule : FRule}
    {Γ : Ctx ζ r.levelParams.length 0 r.common}
    {R : Eliminator ζ r.levelParams.length r.common ι}
    {c : Fin (ι.nctors s)} {τ : Frontend.FieldPerm (ι.ctors s c)}
    {e : Expr ζ r.levelParams.length r.common} (hm : R.minor s c = FRecursor.minor Γ e)
    (hn : rule.minor < r.common)
    {hs : Fin rule.hypotheses.size → Expr ζ r.levelParams.length
      (r.common + ((ι.ctors s c).nfields + (ι.ctors s c).nposFields))}
    (hr : ∀ i, F.Reads D r.levelParams rule.hypotheses[i] (hs i))
    (he : Equation E Γ R s c τ ⟨rule.minor, hn⟩ hs) :
    rule.Denotes F D E r R s c τ := by
  refine ⟨hn, hs, hr, ?_⟩
  intro ζ' E' pre hE ℓ n ls args is a fields
  let fs := (Frontend.splitPermuted τ fields).1
  let xs := (Frontend.splitPermuted τ fields).2
  let Q := (R.map pre.sigs){ls}
  constructor
  intro Δ t hΔ ht
  have ha := FRecursor.minor_inv hm pre hE hΔ ls args ht
  have ⟨hp, hι⟩ := subst_iota (Q := Q) (fs := fs) (xs := xs) hE hΔ ha ht
  have ⟨u, h⟩ := he
  have h' := (h.map pre).instLevel ls
  rw [Ctx.map_append, Ctor.fieldTele_map, Ctx.instL_append, Ctor.fieldTele_instL,
    Eliminator.iotaRhs_map (pre := pre), Eliminator.iotaRhs_instL] at h'
  simp only [Q, Eliminator.args_instL, Eliminator.map_args, IndArgs.head_instL,
    IndArgs.map_head, Env.get_map pre, Entry.block_map, Inductive.map] at hp
  have he' := h'.inst hp
  rw [← rhsTerm_subst (τ := τ) ⟨rule.minor, hn⟩ hs pre.sigs ls args fields]
  rw [Eliminator.iotaRhs_subst,
    Eliminator.map_subst, Eliminator.instL_subst, Eliminator.subst_subst] at he'
  let σ := Fin.append (Fin.append args fs) xs
  refine hι.trans (Defeq.retype (t₁ := ((u.map pre.sigs){ls}).subst σ) hE hΔ ?_ hι.right)
  convert he' using 1
  · congr 2 <;> funext i <;> simp [Metalean.Subst.comp, Metalean.Subst.wkN, Expr.boundVars]
  · rfl

end

variable {ζ : Sigs} {F : FEnv} {D : Interpretation ζ} {E : Env ζ} {lps : List Lean.Name}
  {k m : Nat} {χ : CtorSig} {r : FRule}

private theorem decompose {args : Array Export.ExprRef}
    {ys : List (Expr ζ lps.length (k + m))} (hn : m ≤ args.size)
    (hh : r.hypotheses = args.extract m args.size)
    (hx : ∀ j, j < m → ∃ x, args[j]? = some x ∧
      F.source.view x = some ⟨.bvar (m - 1 - j), trivial⟩)
    (hy : List.Forall₂ (F.Reads D lps) args.toList ys) :
    ∃ hs : Fin r.hypotheses.size → Expr ζ lps.length (k + m),
      (∀ i, F.Reads D lps r.hypotheses[i] (hs i)) ∧
      ys = List.ofFn (Expr.boundVars k m 0) ++ List.ofFn hs := by
  obtain ⟨xs, zs, rfl⟩ := List.exists_ofFn_append (show m ≤ ys.length by
    simpa [← hy.length_eq] using hn)
  have hz : List.Forall₂ (F.Reads D lps) r.hypotheses.toList zs := by
    rw [hh]
    exact hy.extract (m := m) (by simp)
  obtain ⟨hs, rfl⟩ := List.exists_ofFn (show zs.length = r.hypotheses.size by
    simpa using hz.length_eq.symm)
  have ⟨_, hz⟩ := Array.forall₂_ofFn.mp hz
  refine ⟨hs, hz, ?_⟩
  suffices xs = Expr.boundVars k m 0 by rw [this]
  funext j
  have ⟨_, he, hv⟩ := hx _ j.isLt
  exact (hy.get_ofFn_append he j.isLt).bvar_eq hv (j.natAdd k) (by simp; omega)

private theorem source {v : Expr ζ lps.length 0}
    (h : r.Valid F.source k) (hn : r.nfields = m) (hv : F.Reads D lps r.rhs v) :
    ∃ (Δ : Ctx ζ lps.length 0 (k + m))
      (hs : Fin r.hypotheses.size → Expr ζ lps.length (k + m)),
      (∀ i, F.Reads D lps r.hypotheses[i] (hs i)) ∧
      v = Δ.lam (((Expr.var ((⟨r.minor, h.minor⟩ : Fin k).castAdd m)).apps
        (Expr.boundVars k m 0)).apps hs) := by
  subst m
  have ⟨b, args, hl, hs, hle, hh, hx⟩ := h.spine
  obtain ⟨Δ, _, hb, rfl⟩ := hv.lambdas hl (Nat.zero_add _)
  obtain ⟨_, _, _, hj, hf, hy, rfl⟩ := hb.spine hs
  obtain ⟨zs, hz, rfl⟩ := decompose hle hh hx hy
  have hm := h.minor
  rw [hf.unique (.bvar ((⟨r.minor, hm⟩ : Fin k).castAdd r.nfields) (by simp; omega) hj)]
  exact ⟨Δ, zs, hz, by simp [Expr.apps_eq_appList, Expr.appList]⟩

def applied (k : Nat) (τ : Frontend.FieldPerm χ) (e : EExpr) : EExpr :=
  let vs := fun i : Fin k => EExpr.bvar (k + χ.nfields + χ.nposFields - 1 - i.val)
  let fs := fun i => EExpr.bvar (χ.nfields + χ.nposFields - 1 - (τ i).val)
  Frontend.applyArgs (Frontend.applyArgs e (List.ofFn vs)) (List.ofFn fs)

theorem applied_step {e : EExpr} {τ : Frontend.FieldPerm χ}
    {t : Expr ζ lps.length (k + χ.nfields + χ.nposFields)}
    (hE : E ⊢ ok) (h : r.Valid F.source k) (hn : r.nfields = χ.nfields + χ.nposFields)
    (hx : F.SameExpr lps e r.rhs) (ht : F.Generates D lps (applied k τ e) t) :
    ∃ (v : Expr ζ lps.length 0)
      (hs : Fin r.hypotheses.size → Expr ζ lps.length (k + (χ.nfields + χ.nposFields))),
      F.Reads D lps r.rhs v ∧ (∀ i, F.Reads D lps r.hypotheses[i] (hs i)) ∧
      Step E t (rhsTerm τ ⟨r.minor, h.minor⟩ hs) := by
  let vs : Metalean.Subst ζ lps.length k (k + χ.nfields + χ.nposFields) :=
    (Metalean.Subst.wkN χ.nfields).comp (Metalean.Subst.wkN χ.nposFields)
  let fs : Metalean.Subst ζ lps.length (χ.nfields + χ.nposFields) (k + χ.nfields + χ.nposFields) :=
    Fin.append (Expr.boundVars k χ.nfields χ.nposFields)
      (Expr.boundVars (k + χ.nfields) χ.nposFields 0) ∘ τ
  obtain ⟨_, hf, rfl⟩ := ht.of_apps (ys := fs) (by
    intro i
    dsimp only [fs, Function.comp_apply]
    generalize τ i = j
    cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Expr.boundVars] <;>
      exact .bvar _ (by simp; omega))
  obtain ⟨_, he, rfl⟩ := hf.of_apps (ys := vs)
    (fun i => .bvar ((i.castAdd χ.nfields).castAdd χ.nposFields) (by simp; omega))
  obtain ⟨_, hv, rfl⟩ := hx he
  obtain ⟨Δ, zs, hz, rfl⟩ := source h hn hv
  refine ⟨_, zs, hv, hz, ?_⟩
  rw [← Expr.apps_append]
  have hb := Step.lam_apps hE Δ
    (((Expr.var ((⟨r.minor, h.minor⟩ : Fin k).castAdd (χ.nfields + χ.nposFields))).apps
      (Expr.boundVars k (χ.nfields + χ.nposFields) 0)).apps zs) (Fin.append vs fs)
  simp only [Expr.subst_apps, Expr.subst, Expr.boundVars, Fin.append_left, Fin.castAdd_zero,
    Fin.cast_refl, id_eq, Fin.append_right] at hb
  exact hb

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {P : Caches → Prop}

def verify (F : FEnv) (lps : List Lean.Name) (G : FCtx) (k : Nat)
    (τ : Frontend.FieldPerm χ) (fields : List EExpr) (lhs rhs ty : EExpr) :
    CheckM Unit :=
  FRecursor.checkEquation F lps G (fields.foldr .lam lhs)
    (fields.foldr .lam (applied k τ rhs)) (fields.foldr .forallE ty)

def Verifies (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (Γ : Ctx ζ lps.length 0 k) (R : Eliminator ζ lps.length k ι) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) (τ : Frontend.FieldPerm (ι.ctors s c)) (rhs : EExpr) : Prop :=
  ∀ (r : FRule) (h : r.Valid F.source k),
    r.nfields = (ι.ctors s c).nfields + (ι.ctors s c).nposFields →
    F.SameExpr lps rhs r.rhs → (∃ v : Expr ζ lps.length 0, F.Reads D lps r.rhs v) ∧
    ∃ hs : Fin r.hypotheses.size → Expr ζ lps.length
      (k + ((ι.ctors s c).nfields + (ι.ctors s c).nposFields)),
      (∀ i, F.Reads D lps r.hypotheses[i] (hs i)) ∧
      Equation E Γ R s c τ ⟨r.minor, h.minor⟩ hs

theorem Verifies.denotes {q : FRecursor} {Γ : Ctx ζ q.levelParams.length 0 q.common}
    {R : Eliminator ζ q.levelParams.length q.common ι} {τ : Frontend.FieldPerm (ι.ctors s c)}
    {e : Expr ζ q.levelParams.length q.common} {rhs : EExpr}
    (h : Verifies F D E q.levelParams Γ R s c τ rhs)
    (hm : R.minor s c = FRecursor.minor Γ e) (hr : r.Valid F.source q.common)
    (hn : r.nfields = (ι.ctors s c).nfields + (ι.ctors s c).nposFields)
    (hs : F.SameExpr q.levelParams rhs r.rhs) :
    (∃ v : Expr ζ q.levelParams.length 0, F.Reads D q.levelParams r.rhs v) ∧
    r.Denotes F D E q R s c τ := by
  have ⟨hv, _, hreads, he⟩ := h r hr hn hs
  exact ⟨hv, FRule.denotes hm hr.minor hreads he⟩

theorem verifyEquation_spec {Γ : Ctx ζ lps.length 0 k}
    {R : Eliminator ζ lps.length k ι} {τ : Frontend.FieldPerm (ι.ctors s c)}
    {fields : List EExpr} {lhs rhs ty : EExpr}
    {t : Expr ζ lps.length (k + (ι.ctors s c).nfields + (ι.ctors s c).nposFields)}
    (h : Inference F D E P) (hc : Conversion F D E P)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64)
    (hΔ : F.GeneratesTele D E lps fields
      (((E.get R.args.head).block.ctors s c).fieldTele R.args))
    (hx : F.GeneratesUniform D E lps lhs
      ((R.subst ((Metalean.Subst.wkN (ι.ctors s c).nfields).comp
        (Metalean.Subst.wkN (ι.ctors s c).nposFields))).iotaRhs E s c
          (Expr.boundVars k (ι.ctors s c).nfields (ι.ctors s c).nposFields)
          (Expr.boundVars (k + (ι.ctors s c).nfields) (ι.ctors s c).nposFields 0)))
    (ht : F.GeneratesUniform D E lps ty t)
    (post : Unit → Caches → Prop) :
    ⦃ fun a => P a ∧ G.Binders a.arena D Γ ρ used ∧
      ∀ b, P b → b.arena.Extends a.arena →
        Verifies F D E lps Γ R s c τ rhs → post () b ⦄
    verify F lps G k τ fields lhs rhs ty
    ⦃ post; fun _ _ => True ⦄ := by
  have he := FRecursor.checkEquation_spec h hc hΓ ρ G used (hΔ.lam hx)
    (fields.foldr .lam (applied k τ rhs)) (hΔ.pi ht)
  vcgen [verify, he]
  all_goals try assumption
  case vc3 hp _ hb ha _ hv hxy =>
    have ⟨_, ht, hstep⟩ := hΔ.of_lam hv
    refine hp _ hb ha ?_
    intro r hr hn hs
    have ⟨v, _, hv, hrhs, heq⟩ := applied_step hE hr hn hs ht
    have h' := hxy.trans ((hstep _ heq).eq hΓ hxy.right)
    have ⟨hctx, hd⟩ := FRecursor.lam_defeq_inv hE hΓ h'
    exact ⟨⟨v, hv⟩, _, hrhs, _, hctx, hd⟩

end FRule

namespace FRecursor

open Frontend (Declaration)

section

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {P : Caches → Prop} {n m start p : Nat} {S : Declaration m} {a : Arguments S}
  {motive : EExpr} {Γ : Ctx ζ lps.length 0 n} {R : Eliminator ζ lps.length n S.sig}

def verifyRule (F : FEnv) (lps : List Lean.Name) (G : FCtx) (n : Nat) (S : Declaration m)
    (a : Arguments S) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s)) (motive minor : EExpr)
    (ls : Fin (S.sig.ctors s c).nposFields → Lift) (x : ERecursorRule) : CheckM Unit := do
  let χ := S.sig.ctors s c
  let d := (Template.shape S s c).decl
  guard (x.ctor == d.name && x.nfields == χ.nfields + χ.nposFields)
  let τ ← d.order.perm (χ.nfields + χ.nposFields)
  let t ← iotaType S a s c motive
  FRule.verify F lps G n τ (fieldTele S a s c ls) (iotaRhs S s c ls minor) x.rhs t

def verifyRules (F : FEnv) (lps : List Lean.Name) (S : Declaration m) (a : Arguments S)
    (s : Fin S.sig.nsorts) (common : Array EExpr) (motive : EExpr)
    (minors : Fin (S.sig.nctors s) → EExpr)
    (ls : (c : Fin (S.sig.nctors s)) → Fin (S.sig.ctors s c).nposFields → Lift)
    (e : ERecursor) : CheckM Unit := do
  if e.rules.isEmpty then return ()
  let xs := e.rules.toArray
  if h : xs.size = S.sig.nctors s then
    let G ← Template.context F lps fun i : Fin common.size => some common[i]
    Template.checkAll fun c =>
      verifyRule F lps G common.size S a s c motive (minors c) (ls c)
        (xs[c.val]'(Nat.lt_of_lt_of_eq c.isLt h.symm))
  else failure

def VerifiedAt (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (Γ : Ctx ζ lps.length 0 n) (S : Declaration m) (R : Eliminator ζ lps.length n S.sig)
    (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s)) (x : ERecursorRule) : Prop :=
  x.ctor = (Template.shape S s c).decl.name ∧
  x.nfields = (S.sig.ctors s c).nfields + (S.sig.ctors s c).nposFields ∧
  ∃ τ : Frontend.FieldPerm (S.sig.ctors s c), (Template.shape S s c).decl.order.perm _ = some τ ∧
    FRule.Verifies F D E lps Γ R s c τ x.rhs

theorem verifyRule_spec (h : Inference F D E P) (hc : Conversion F D E P)
    (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts) (c : Fin (S.sig.nctors s))
    (hΓ : E[Γ] ⊢ ok) (ρ : Nat → Option Nat) (G : FCtx) (used : UInt64) {minor : EExpr}
    {ls : Fin (S.sig.ctors s c).nposFields → Lift}
    (hm : F.GeneratesUniform D E lps motive (R.motive s))
    (hminor : F.GeneratesUniform D E lps minor (R.minor s c))
    (hls : ∀ i, (ls i).Generates F D E lps (R.field E s c i))
    (hvals : ∀ i, F.GeneratesUniform D E lps (ls i).value (R.field E s c i).value)
    (x : ERecursorRule) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ G.Binders t.arena D Γ ρ used ∧
      ∀ t', P t' → t'.arena.Extends t.arena → VerifiedAt F D E lps Γ S R s c x → post () t' ⦄
    verifyRule F lps G n S a s c motive minor ls x
    ⦃ post; fun _ _ => True ⦄ := by
  have ⟨_, _, _, _, _, τ, _, _, _, _, _, _, hτ, _⟩ := hb.ctor s c
  have ⟨ty, hy, ht⟩ := iotaType_spec hE hb ha s c hm
  have hΔ := fieldTele_spec hb ha s c hls
  have hx := iotaRhs_spec s c hvals hminor
  have hv := FRule.verifyEquation_spec (rhs := x.rhs) (τ := τ) h hc hE hΓ ρ G used hΔ hx ht
  constructor
  intro t ⟨h₁, hg, hp⟩
  rw [verifyRule, MonadicWP.wp_bind_eq]
  apply (guard_spec _ _).le_wp t
  intro hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  rw [hτ, hy]
  exact (hv post).le_wp t ⟨h₁, hg, fun t' h₂ he hv =>
    hp t' h₂ he ⟨hd.1, hd.2, τ, hτ, hv⟩⟩

private theorem verified (hb : F.DeclaresBlock D E start S R.args.head)
    (s : Fin S.sig.nsorts) (hwrap : ∀ c, ∃ u, R.minor s c = minor Γ u)
    (e : ERecursor) (hl : e.levelParams = lps)
    (hk : e.numParams + e.numMotives + e.numMinors = n) (hi : e.numIndices = S.sig.nindices s)
    (hK : e.k → S.sig.isK) (hp : F.lookup e.name = some p) (hd : D.Declares p (term R s))
    (h : ∀ x ∈ e.rules, ∃ c, VerifiedAt F D E lps Γ S R s c x) :
    Verified F D E #[e] := by
  rw [Verified, Array.forall_mem_singleton]
  intro y q p' hs hq hy
  have hn : q.common = n := by
    rw [common, hq.numParams, hq.numMotives, hq.numMinors, ← hs.numParams,
      ← hs.numMotives, ← hs.numMinors, hk]
  have hq' : q.levelParams = lps := hq.levelParams.trans hs.levels.symm |>.trans hl
  subst hn
  subst hq'
  cases Option.some.inj ((hp.symm.trans (congrArg F.lookup hs.name)).trans hy)
  refine And.imp_right (fun h => ⟨S.sig, s, R, hq.numIndices.trans hs.numIndices.symm |>.trans hi,
    hq.k.trans hs.k.symm ▸ hK, hd, h⟩) ?_
  simp only [← forall_and, ← Array.mem_toList_iff]
  refine hq.rules.forall_mem (P := fun z => ∃ x, F.SameRule e.levelParams x z ∧
    ∃ c, VerifiedAt F D E q.levelParams Γ S R s c x)
    (hs.rules.forall_mem h (fun hs hv => ⟨_, hs, hv⟩)) ?_
  rintro _ r ⟨hlookup, hn, hrhs, hvalid⟩ ⟨_, ⟨hctor, hnf, hsame⟩, c, hc, hm, τ, hτ, hv⟩
  have ⟨j, cs, k, d, π, τ', hj, hk, ht, hg, he, _, hτ', hd⟩ := hb.ctor s c
  cases Option.some.inj (hτ.symm.trans hτ')
  have hk' := Option.some.inj (hlookup.symm.trans (congrArg F.lookup (hctor.symm.trans hc))
    |>.trans hk)
  rw [hl, ← hrhs] at hsame
  have hn := hn.trans hnf.symm |>.trans hm
  have ⟨u, hu⟩ := hwrap c
  have ⟨hr, hden⟩ := hv.denotes (q := q) hu hvalid hn hsame
  subst k
  exact ⟨hr, hvalid, j, _, d, c, π, τ, hj, ht, hg, hn ▸ he, hn, hd, hden⟩

theorem verifyRules_spec {common : Array EExpr} {Γ : Ctx ζ lps.length 0 common.size}
    {R : Eliminator ζ lps.length common.size S.sig}
    (h : Inference F D E P) (hc : Conversion F D E P)
    (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts)
    {minors : Fin (S.sig.nctors s) → EExpr}
    {ls : (c : Fin (S.sig.nctors s)) → Fin (S.sig.ctors s c).nposFields → Lift}
    (hΓ : E[Γ] ⊢ ok)
    (hg : ∀ i : Fin common.size, F.Generates D lps common[i]
      (Γ.entry (Nat.zero_le i.val) i.isLt))
    (hm : F.GeneratesUniform D E lps motive (R.motive s))
    (hminor : ∀ c, F.GeneratesUniform D E lps (minors c) (R.minor s c))
    (hls : ∀ c i, (ls c i).Generates F D E lps (R.field E s c i))
    (hvals : ∀ c i, F.GeneratesUniform D E lps (ls c i).value (R.field E s c i).value)
    (hwrap : ∀ c, ∃ u, R.minor s c = minor Γ u)
    (e : ERecursor) (hl : e.levelParams = lps)
    (hk : e.numParams + e.numMotives + e.numMinors = common.size)
    (hi : e.numIndices = S.sig.nindices s)
    (hK : e.k → S.sig.isK) (hp : F.lookup e.name = some p)
    (hd : D.Declares p (term R s)) (post : Unit → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ t', P t' → t'.arena.Extends t.arena → Verified F D E #[e] → post () t' ⦄
    verifyRules F lps S a s common motive minors ls e
    ⦃ post; fun _ _ => True ⦄ := by
  have hv := verified hb s hwrap e hl hk hi hK hp hd
  constructor
  intro t ⟨ht, hpost⟩
  rw [verifyRules]
  split
  next he =>
    rw [MonadicWP.wp_pure_eq]
    exact hpost t ht (.refl _) (hv (by simp [List.isEmpty_iff.mp he]))
  dsimp only
  split
  next hs =>
    rw [MonadicWP.wp_bind_eq]
    refine (Template.context_spec h _ _ _).le_wp t ⟨ht, ?_⟩
    intro G t₁ ht₁ _ Δ _ hg' ρ used hb₁
    have he (Γ₁ Γ₂ : Ctx ζ lps.length 0 (0 + common.size))
        (h₁ : ∀ i : Fin common.size, F.Generates D lps common[i] (Γ₁.proj i))
        (h₂ : ∀ i : Fin common.size, F.Generates D lps common[i] (Γ₂.proj i)) : Γ₁ = Γ₂ :=
      Ctx.ext _ _ fun i => (h₁ i).unique (h₂ i)
    simp only [generates_proj_iff] at he
    rw [Nat.zero_add] at he
    cases he Γ Δ (fun i _ => hg i) (fun i _ => by simpa using hg' i)
    let x := fun c : Fin (S.sig.nctors s) =>
      e.rules.toArray[c.val]'(Nat.lt_of_lt_of_eq c.isLt hs.symm)
    refine (Template.checkBinders_spec (lps := lps) Γ ρ G used _ P
      (fun c => VerifiedAt F D E lps Γ S R s c (x c))
      (fun c => verifyRule_spec h hc hE hb ha s c hΓ ρ G used hm (hminor c)
        (hls c) (hvals c) (x c)) post).le_wp t₁ ⟨ht₁, hb₁, ?_⟩
    intro t₂ ht₂ _ hxs
    refine hpost t₂ ht₂ (by arena_mono) (hv ?_)
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi' : i < S.sig.nctors s := Nat.lt_of_lt_of_eq hi (by simpa using hs)
    exact ⟨⟨i, hi'⟩, by simpa [x] using hxs ⟨i, hi'⟩⟩
  exact (failure_spec _).le_wp t trivial

end

variable {ζ : Sigs} {E : Env ζ} {F : FEnv} {D : Interpretation ζ} {lps : List Lean.Name}
  {P : Caches → Prop} {n m start : Nat} {ι : IndSig} {S : Declaration m} {a : Arguments S}
  {motive : EExpr} {blocks : Array Frontend.Specialization} {generated : Array ERecursor}

def Certificate.restrict (R : Eliminator ζ lps.length n ι) (s : Fin ι.nsorts) : Certificate ζ :=
  fun _ _ s' R' => ∀ {D' : Interpretation ζ} {p},
    D'.Declares p (term R' s') → D'.Declares p (term R s)

def Candidate.For (F : FEnv) (D : Interpretation ζ) (E : Env ζ) (lps : List Lean.Name)
    (r : Assignment ζ lps.length n) (blocks : Array Frontend.Specialization)
    (generated : Array ERecursor) (c : Candidate generated) (R : Eliminator ζ lps.length n ι)
    (s : Fin ι.nsorts) : Prop :=
  (Certificate.restrict R s).Valid F D E generated[c.index] ι s ∧
  ∀ (G : FEnv) (D' : Interpretation ζ), G.Extends F → D'.Extends le_rfl D → G.Valid D' E →
    Declared G D' r blocks generated →
    ∀ p, G.lookup generated[c.index].name = some p →
    D'.Declares p (term R s) → Checks G D' E #[generated[c.index]] c.action

def candidate (F : FEnv) (lps : List Lean.Name) (S : Declaration m) (a : Arguments S)
    (s : Fin S.sig.nsorts) (common : Array EExpr) (motive : EExpr)
    (minors : Fin (S.sig.nctors s) → EExpr)
    (ls : (c : Fin (S.sig.nctors s)) → Fin (S.sig.ctors s c).nposFields → Lift)
    (generated : Array ERecursor) (index : Nat) : CheckM (Candidate generated) := do
  if hi : index < generated.size then
    let e := generated[index]
    guard (e.levelParams == lps && e.numParams + e.numMotives + e.numMinors == common.size &&
      e.numIndices == S.sig.nindices s && (!e.k || S.sig.isK))
    checkResult F lps S a s common.toList motive e.type
    return ⟨⟨index, hi⟩, fun G => verifyRules G lps S a s common motive minors ls e⟩
  failure

private theorem entry {R : Eliminator ζ lps.length n ι} (s : Fin ι.nsorts)
    (e : ERecursor) (hl : e.levelParams = lps)
    (hk : e.numParams + e.numMotives + e.numMinors = n)
    (hi : e.numIndices = ι.nindices s) (hK : e.k → ι.isK)
    {Δ : Ctx ζ lps.length 0 (n + ι.nindices s + 1)} {ty : Expr ζ lps.length 0}
    (hg : F.Generates D lps e.type ty) (ht : E[.nil] ⊢ Δ.lam (term R s) : ty) :
    (Certificate.restrict R s).Valid F D E e ι s := by
  subst lps n
  exact ⟨R, Δ, ty, hi, hK, hg, ht, id⟩

theorem candidate_spec {common : Array EExpr} {Γ : Ctx ζ lps.length 0 common.size}
    {R : Eliminator ζ lps.length common.size S.sig} {r : Assignment ζ lps.length common.size}
    (h : Inference F D E P) (hc : Conversion F D E P)
    (hE : E ⊢ ok) (hb : F.DeclaresBlock D E start S R.args.head)
    (ha : a.Generates F D E lps R.args) (s : Fin S.sig.nsorts)
    {minors : Fin (S.sig.nctors s) → EExpr}
    {ls : (c : Fin (S.sig.nctors s)) → Fin (S.sig.ctors s c).nposFields → Lift}
    (hΓ : E[Γ] ⊢ ok) (hR : Typed E Γ R)
    (hg : ∀ i : Fin common.size, F.Generates D lps common[i]
      (Γ.entry (Nat.zero_le i.val) i.isLt))
    (ht : F.GeneratesTele D E lps common.toList Γ)
    (hm : F.GeneratesUniform D E lps motive (R.motive s))
    (hminor : ∀ c, F.GeneratesUniform D E lps (minors c) (R.minor s c))
    (hls : ∀ c i, (ls c i).Generates F D E lps (R.field E s c i))
    (hvals : ∀ {G : FEnv} {D' : Interpretation ζ}, G.Extends F → D'.Extends le_rfl D →
      Declared G D' r blocks generated → ∀ c i,
      G.GeneratesUniform D' E lps (ls c i).value (R.field E s c i).value)
    (hwrap : ∀ c, ∃ u, R.minor s c = minor Γ u)
    (index : Nat) (post : Candidate generated → Caches → Prop) :
    ⦃ fun t => P t ∧ ∀ c t', P t' → t'.arena.Extends t.arena → c.index.val = index →
      c.For F D E lps r blocks generated R s → post c t' ⦄
    candidate F lps S a s common motive minors ls generated index
    ⦃ post; fun _ _ => True ⦄ := by
  constructor
  intro t ⟨ht₁, hp⟩
  rw [candidate]
  split
  case isFalse => exact (failure_spec _).le_wp t trivial
  case' isTrue hidx => let e := generated[index]'hidx
  rw [MonadicWP.wp_bind_eq]
  apply (guard_spec _ _).le_wp t
  intro hx
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hx
  have ⟨⟨⟨hl, hk⟩, hi⟩, hK⟩ := hx
  have hK : e.k → S.sig.isK := by
    intro h
    unfold e at h
    simpa [h] using hK
  rw [MonadicWP.wp_bind_eq]
  refine (checkResult_spec h hc hE hb ha s hm ht hΓ hR e.type _).le_wp t ⟨ht₁, ?_⟩
  intro t' ht' he' Δ ty hty ht
  rw [MonadicWP.wp_pure_eq]
  refine hp _ t' ht' he' rfl ⟨entry s e hl hk hi hK hty ht, ?_⟩
  intro G D' hf hd hv hdcl p hp hd' P' h' hc' post
  have hb' : G.DeclaresBlock D' E start S R.args.head := by simpa using hb.map .refl hd hf
  have ha' : a.Generates G D' E lps R.args :=
    ⟨ha.levels, fun i => by simpa using (ha.params i).map hd hf,
      fun i => (ha.inputs i).mono hd hf⟩
  exact verifyRules_spec h' hc' hE hb' ha' s hΓ
    (fun i => by simpa using (hg i).map hd hf)
    (hm.mono hd hf) (fun c => (hminor c).mono hd hf)
    (fun c i => ⟨(hls c i).type.mono hd hf, (hls c i).predicate.mono hd hf⟩)
    (hvals hf hd hdcl) hwrap e hl hk hi hK hp hd' post

end FRecursor

end Metalean.Checker.Fast
