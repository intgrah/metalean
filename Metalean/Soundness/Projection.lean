/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Structure
public import Metalean.Soundness.Telescope
import Metalean.Typing.Structure
import Metalean.Syntax.Structure.Projection

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}

theorem Block.fields (j : Block E Δ (E.get η).block)
    {ps qs : Fin ι.nparams → Expr ζ ℓ n} {xs : Val ζ ℓ n ι.nparams}
    {fs gs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {ys : Val ζ ℓ n (ι.ctors s c).nfields}
    (v : Related E Δ (E.get η).block.params{ls} ps qs xs)
    (hf : ∀ i, E[Δ] ⊢ fs i ≡ gs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    (hx : ∀ i, let C := (E.get η).block.ctors s c
      project E Δ (name E Δ (C.ordinaryFieldExpr ls ps fs i) (fs i))
        (eval E Δ (C.ordinary i).type{ls}
          (Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le))
          (Fin.append xs fun k : Fin i.val => ys (k.castLE i.isLt.le)), ys i) = ys i)
    (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) :
    Related E Δ ((E.get η).block.params ++
        ((E.get η).block.ctors s c).ordinaryTeleAux k hk){ls}
      (Fin.append ps fun i : Fin k => fs (i.castLE hk))
      (Fin.append qs fun i : Fin k => gs (i.castLE hk))
      (Fin.append xs fun i : Fin k => ys (i.castLE hk)) := by
  induction k with
  | zero => simpa [Ctor.ordinaryTeleAux]
  | succ k ih =>
    let i : Fin (ι.ctors s c).nfields := ⟨k, hk⟩
    have e := (ih i.isLt.le).extend (j.ordinary ls i).2 (hf i) (hx i)
    have a {α : Type} (f : Fin (ι.ctors s c).nfields → α) :
        (fun b : Fin (k + 1) => f (b.castLE hk)) =
          Fin.snoc (fun b : Fin k => f (b.castLE i.isLt.le)) (f i) := by
      funext b
      cases b using Fin.lastCases <;> simp [i]
      rfl
    rw [a fs, a gs, a ys, Fin.append_snoc, Fin.append_snoc, Fin.append_snoc]
    exact e

theorem record_component (h : (E.get η).block.IsStructure s c)
    (hl : (E.get η).block.level{ls}.rel)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    {xs : Val ζ ℓ n ι.nparams} {t : Expr ζ ℓ n} {x : V ζ ℓ n}
    (hx : project E Δ t (inductiveCode E Δ η s ls ps is (fun _ => eval E Δ) xs, x) = x)
    (i : Fin (ι.ctors s c).nfields) :
    let qs := parameterNames E Δ η ls ps
    let fs := fun k => h.projTerm η ls qs k t
    let C := (E.get η).block.ctors s c
    project E Δ (name E Δ (C.ordinaryFieldExpr ls qs fs i) (fs i))
      (eval E Δ (C.ordinary i).type{ls}
        (Fin.append qs fun k : Fin i.val => fs (k.castLE i.isLt.le))
        (Fin.append xs fun k : Fin i.val => field x (k.castLE i.isLt.le)), field x i) = field x i := by
  rw [project_record h hl] at hx
  have e (k : Fin (ι.ctors s c).nfields) := congrArg (fun z => field z k) hx
  simp only [field_ctor, h.projType_eq] at e
  have q := e i
  rw [projectField] at q
  simp only [e, OmegaCompletePartialOrder.ContinuousHom.ofFun_apply] at q
  exact q

open IndSig

theorem record_eliminate (h : (E.get η).block.IsStructure s c)
    (hl : (E.get η).block.level{ls}.rel) (l : Level ℓ)
    (σ : Args ζ ℓ n s) (ρ : Val ζ ℓ n (ι.recrEnd s))
    {ps : Fin ι.nparams → Expr ζ ℓ n} {xs : Val ζ ℓ n ι.nparams} {t : Expr ζ ℓ n} {x : V ζ ℓ n}
    (hx : project E Δ t (inductiveCode E Δ η s ls ps h.indices (fun _ => eval E Δ) xs, x) = x)
    (hy : ρ RecrBinder.major.resolve = x) :
    let qs := parameterNames E Δ η ls ps
    eliminate E Δ η s ls l σ (fun _ => eval E Δ) ρ =
      apps (ρ (RecrBinder.case s c).resolve)
        (fun i => name E Δ (h.projType η ls qs i t) (h.projTerm η ls qs i t)) (field x) := by
  rw [project_record h hl] at hx
  dsimp only
  rw [eliminate, ite_eq_left hl, hy, ← hx, unpack_pack]
  simp only [dataCase, runAt, dite_true, show (field _ : Fin (ι.ctors s c).nfields → V ζ ℓ n) = _
    from funext (field_ctor η s c ls _ _ _ _ _)]
  have hz := Fin.eq_zero_of_isEmpty h.no_recursive
  simp only [runCase, caseBody, Inductive.iotaRhs, Expr.apps_eq_self_of_zero hz, eval_apps,
    CtorSig.fieldOrdinary, Expr.wkN_subst_append, eval_wkN, Expr.subst, Fin.append_right,
    eval_eq E Δ (.var _), evaluate]

theorem canonical_at (l : Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ m)
    (ms : Fin ι.nsorts → Expr ζ ℓ m)
    (cs : (i : Fin ι.nsorts) → Fin (ι.nctors i) → Expr ζ ℓ m)
    (is : Fin (ι.nindices s) → Expr ζ ℓ m) (a : Expr ζ ℓ m)
    (σ : Subst ζ ℓ m n) (b : RecrBinder ι s) :
    canonical E Δ η s ls l ((Inductive.recrSubst ps ms cs is a).comp σ) b.resolve =
      name E Δ (((E.get η).block.recrBinderType η ls l ps ms is b).subst σ)
        ((Inductive.recrSubst ps ms cs is a b.resolve).subst σ) := by
  rw [canonical, ← Expr.subst_subst, Inductive.recrTele_get_subst]

theorem projection_case (hE : EnvWF E) (j : Block E Δ (E.get η).block)
    (h : (E.get η).block.IsStructure s c) (hl : (E.get η).block.level{ls}.rel)
    {ps : Fin ι.nparams → Expr ζ ℓ m} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
    {t : Expr ζ ℓ n} {x : V ζ ℓ n}
    (v : Admissible E Δ (E.get η).block.params{ls} (Subst.comp ps σ)
      (fun i => eval E Δ (ps i) σ ρ))
    (ht : E[Δ] ⊢ t : .ind η s ls (Subst.comp ps σ) h.indices)
    (hx : project E Δ t (inductiveCode E Δ η s ls (Subst.comp ps σ) h.indices
      (fun _ => eval E Δ) (fun i => eval E Δ (ps i) σ ρ), x) = x)
    (f : Fin (ι.ctors s c).nfields)
    (ih : ∀ i < f, eval E Δ (h.projTerm η ls (fun k => (ps k).wk) i (.var (Fin.last m)))
      (σ.extend t) (Fin.snoc ρ x) = field x i) :
    apps (eval E Δ (Ctx.lam (Expr.boundVars m (ι.ctors s c).nfields 0 f)
        (((E.get η).block.ctors s c).ordinaryFieldTele η ls ps)) σ ρ)
      (fun i => name E Δ (h.projType η ls (parameterNames E Δ η ls (Subst.comp ps σ)) i t)
        (h.projTerm η ls (parameterNames E Δ η ls (Subst.comp ps σ)) i t))
      (field x) = field x f ∧
    project E Δ (name E Δ (h.projType η ls (Subst.comp ps σ) f t)
      (h.projTerm η ls (Subst.comp ps σ) f t))
      (eval E Δ (h.projType η ls (fun k => (ps k).wk) f (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x), field x f) = field x f := by
  let I := (E.get η).block
  let C := I.ctors s c
  let qs := parameterNames E Δ η ls (Subst.comp ps σ)
  let fs := fun i => h.projTerm η ls qs i t
  let us := fun i => name E Δ (C.ordinaryFieldExpr ls qs fs i) (fs i)
  have hb := (hE.entryWF η).block
  have ep (i) : E[Δ] ⊢ Subst.comp ps σ i ≡ qs i : I.paramType ls (Subst.comp ps σ) i := by
    apply eq_name
    rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL]
    exact v.typed i
  have w := ((j.params ls).related v (Inductive.paramSubstEq ep)).symm
  have p (i) := w.eq i
  simp only [← Ctx.get_instL, Inductive.paramType_eq_get_subst] at p
  have eq (i) := (h.projType_congr hb i ep ht).conv (h.projTerm_congr hb i ep ht).symm
  simp only [h.projType_eq] at eq
  have q := record_component h hl hx
  constructor
  · simp only [h.projType_eq]
    rw [apps_lam _ _ _ us]
    · simp [Expr.boundVars, eval_eq E Δ (.var _), evaluate]
    intro i
    have ef (k) := eq_name (eq k).left
    have d := (j.ordinary ls i).2.agrees (j.fields w ef q i.val i.isLt.le)
    have e := TypeEq.ofDefEq ((hb.ctors s c).ordinaryFieldExpr_congr hb.params i p
      (fun k _ => ef k))
    dsimp only [Ctor.ordinaryFieldTele]
    rw [Ctor.ordinaryFieldTeleAux_entry, Expr.subst_subst, Subst.liftN_comp_append, eval_liftN]
    exact ⟨e.conv (ef i).right, (name_eq e (ef i)).symm, d ▸ q i⟩
  have r := j.fields w eq q f.val f.isLt.le
  have d := (j.ordinary ls f).2.agrees r
  rw [name_eq (h.projType_congr hb f ep ht) (h.projTerm_congr hb f ep ht),
    h.projType_eq, h.projType_eq_projTypeWith, Inductive.IsStructure.projTypeWith, eval_subst]
  simp only [Subst.append_comp, h.projTerm_subst, Expr.wk_subst_extend, Expr.subst,
    Subst.extend_last, Fin.append_comp _ _ (fun e => eval E Δ e (σ.extend t) (Fin.snoc ρ x)),
    eval_wk, fun k : Fin f.val => ih (k.castLE f.isLt.le) k.isLt]
  exact d ▸ q f

theorem eval_projection (hE : EnvWF E) (j : Block E Δ (E.get η).block)
    (h : (E.get η).block.IsStructure s c) (hl : (E.get η).block.level{ls}.rel)
    {ps : Fin ι.nparams → Expr ζ ℓ m} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
    {a : Expr ζ ℓ m}
    (v : Admissible E Δ (E.get η).block.params{ls} (Subst.comp ps σ)
      (fun i => eval E Δ (ps i) σ ρ))
    (ha : E[Δ] ⊢ a.subst σ : .ind η s ls (Subst.comp ps σ) h.indices)
    (hx : project E Δ (name E Δ (.ind η s ls (Subst.comp ps σ) h.indices) (a.subst σ))
      (inductiveCode E Δ η s ls (Subst.comp ps σ) h.indices
        (fun _ => eval E Δ) (fun i => eval E Δ (ps i) σ ρ), eval E Δ a σ ρ) = eval E Δ a σ ρ)
    (f : Fin (ι.ctors s c).nfields) :
    eval E Δ (h.projTerm η ls ps f a) σ ρ = field (eval E Δ a σ ρ) f := by
  induction f using Fin.strong_induction_on generalizing m with
  | h f ih =>
    let t := name E Δ (.ind η s ls (Subst.comp ps σ) h.indices) (a.subst σ)
    let x := eval E Δ a σ ρ
    have hp (i) : E[Δ] ⊢ Subst.comp ps σ i : (E.get η).block.paramType ls (Subst.comp ps σ) i := by
      rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL]
      exact v.typed i
    have ht := eq_name ha
    have hb := (hE.entryWF η).block
    have u := h.projection_spec hb v.target hp ha f
    have e := name_eq ((TypeEq.ofDefEq u.result).trans (h.projType_congr hb f hp ht))
      (.defeqDF u.result.symm (h.projTerm_congr hb f hp ht))
    have d := eq_typeName (TypeEq.ofDefEq (h.indType hp)).left
    have ⟨b, q⟩ := projection_case hE j h hl v ht.right hx f (by
      intro i hi
      have hv : eval E Δ (.var (Fin.last m)) (σ.extend t) (Fin.snoc ρ x) = eval E Δ a σ ρ := by
        simp [eval_eq E Δ (.var _), evaluate, x]
      conv => rhs; rw [← hv]
      have eq : Subst.comp (fun k => (ps k).wk) (σ.extend t) = Subst.comp ps σ :=
        funext fun k => Expr.wk_subst_extend σ _ _
      apply ih i hi
      · rw [eq]
        simpa [eval_wk] using v
      · rw [eq, Expr.subst, Subst.extend_last]
        exact ht.right
      · rw [eq, hv, Expr.subst, Subst.extend_last, ← name_eq (IsType.typeEq ha.regular) ht]
        simp only [eval_wk]
        exact hx)
    have ni := Fin.eq_zero_of_isEmpty h.no_indices
    rw [h.projTerm_eq_recr, eval_eq, evaluate]
    simp only [recursor]
    rw [← eval_subst, ← Expr.subst_subst, IndSig.recrBody_subst, ← h.projTerm_eq_recr,
      h.projTerm_subst, record_eliminate h hl _ _ _ hx (by simp)]
    simp only [Inductive.recrSubst_case,
      h.indices_eq (fun i => (h.indices i : Expr ζ ℓ m).subst σ),
      Inductive.motiveResult_subst, h.projectionMotives_subst]
    rw [e, h.projectionCases_self]
    refine Eq.trans (congrArg (fun y => project E Δ
      (name E Δ (h.projType η ls (Subst.comp ps σ) f t) (h.projTerm η ls (Subst.comp ps σ) f t))
      (eval E Δ (Inductive.motiveResult (h.projectionMotives η ls ps f s) h.indices a) σ ρ, y)) b) ?_
    rw [Inductive.motiveResult, Expr.apps_eq_self_of_zero ni, h.projectionMotives_self,
      eval_app, eval_lam, app_lam]
    simp only [body, family, Expr.subst, h.indices_eq (fun i => (h.indices i : Expr ζ ℓ m).subst σ),
      bind_typed _ (d.conv ha), ← name_eq d ha, OmegaCompletePartialOrder.ContinuousHom.ofFun_apply,
      eval_eq E Δ (.ind ..), evaluate, hx]
    exact q

theorem Judgment.etaStruct (hE : EnvWF E) (j : Block E Δ (E.get η).block)
    (h : (E.get η).block.IsStructure s c) {Γ : Ctx ζ ℓ 0 m}
    {ps : Fin ι.nparams → Expr ζ ℓ m} {is : Fin (ι.nindices s) → Expr ζ ℓ m}
    {a : Expr ζ ℓ m}
    (hp : ∀ p, Judgment E Δ Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (ha : Judgment E Δ Γ a a (.ind η s ls ps is))
    (hr : E[Γ] ⊢ h.rebuildTerm η ls ps a : .ind η s ls ps is) :
    Judgment E Δ Γ (h.rebuildTerm η ls ps a) a (.ind η s ls ps is) := by
  apply ofRight (.etaStruct h (fun i => (hp i).eq) ha.eq hr) ha
  intro σ ρ w
  have hx := ha.fixed w
  have ht := w.refl.sub ha.eq
  rw [eval_eq E Δ (.ind ..), evaluate] at hx
  simp only [Expr.subst, h.indices_eq (fun i => (is i).subst σ)] at ht hx
  rw [Inductive.IsStructure.rebuildTerm, eval_eq, evaluate]
  simp only [constructorValue]
  split
  · rename_i hl
    have v := w.comp (ψ := ps) (j.params ls).wf (fun i => by
      rw [← Ctx.get_instL, Inductive.paramType_eq_get_subst]
      exact hp i)
    have p := eval_projection hE j h hl v ht hx
    have ep (i) := eq_name (w.refl.sub (hp i).eq)
    simp only [Inductive.paramType_subst] at ep
    have hn := eq_name ht
    have hb := (hE.entryWF η).block
    have en (i) := name_eq (h.projType_congr hb i ep hn) (h.projTerm_congr hb i ep hn)
    simp only [h.projType_eq] at en
    rw [project_record h hl] at hx
    have ex (i : Fin (ι.ctors s c).nfields) := congrArg (fun z => field z i) hx
    simp only [field_ctor] at ex
    refine Eq.trans ?_ hx
    simp only [h.projTerm_subst, h.projType_eq, funext p, ← funext ex]
    congr 2
    · exact funext en
    · exact h.recursive_eq _
    · exact h.recursive_eq _
  · rename_i hl
    rw [project_unfold, next, inductiveCode, unpack_pack, reflect, ite_eq_right hl] at hx
    exact hx

end Metalean
