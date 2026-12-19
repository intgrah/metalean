/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Projection
public import Metalean.Typing.Structure

import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Env

@[expose] public noncomputable section

namespace Metalean

open Inductive OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

private theorem name_major (h : (E.get b.head).block.IsStructure E s c)
    (w : Admissible E Δ Γ σ ρ)
    {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices) :
    E[Δ] ⊢ maj.subst σ ≡ name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ) :
      (b.subst σ).ind s h.indices := by
  have ht := eq_name (w.refl.sub hm)
  have he : (b.ind s h.indices).subst σ = (b.subst σ).ind s h.indices :=
    congrArg ((b.subst σ).ind s) (h.indices_eq (Subst.comp h.indices σ))
  rw [← he]
  exact ht

theorem projection_names (hE : EnvWF E)
    (h : (E.get b.head).block.IsStructure E s c)
    (w : Admissible E Δ Γ σ ρ)
    {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices) :
    let t := name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)
    let a := indArgsName E Δ (b.subst σ)
    (∀ f, name E Δ ((h.projType b f maj).subst σ) ((h.projTerm b f maj).subst σ) =
      name E Δ (h.projType a f t) (h.projTerm a f t)) ∧
    ∀ j, name E Δ ((h.projRecursiveType b j maj).subst σ) ((h.projRecursive b j maj).subst σ) =
      name E Δ (h.projRecursiveType a j t) (h.projRecursive a j t) := by
  intro t a
  let B := b.subst σ
  have hn := name_major h w hm
  have ⟨_, hT⟩ := hn.regular
  have ⟨hp, ha, _⟩ := hT.ind_typed hE w.target
  have ep p : E[Δ] ⊢ B.params p ≡ a.params p : (E.get B.head).block.paramType B.levels B.params p :=
    eq_name (hp p)
  have ea := inputs_eq_indArgsName hE w.target hp ha
  have hB : (E.get B.head).block.IsStructure E s c := h
  exact ⟨fun f => by
    rw [h.projType_subst, h.projTerm_subst]
    exact name_eq (hB.projType_congr (a₂ := a) hE (.id w.target) f rfl rfl ep ea hn)
      (hB.projTerm_congr (a₂ := a) hE (.id w.target) f rfl rfl ep ea hn), fun i => by
    rw [h.projRecursiveType_subst, h.projRecursive_subst]
    exact name_eq (hB.projRecursiveType_congr (a₂ := a) hE (.id w.target) i rfl rfl ep ea hn)
      (hB.projRecursive_congr (a₂ := a) hE (.id w.target) i rfl rfl ep ea hn)⟩

namespace Block

variable (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
  (h : (E.get b.head).block.IsStructure E s c)
  (hl : (E.get b.head).block.level{b.levels}.rel)
  (w : Admissible E Δ Γ σ ρ)
  (hp : ∀ p, Judgment E Δ Γ (b.params p) (b.params p)
    ((E.get b.head).block.paramType b.levels b.params p))
  (ha : ∀ i, Judgment E Δ (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
    (b.inputs i) (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}))
  {maj : Expr ζ ℓ m} (hm : Judgment E Δ Γ maj maj (b.ind s h.indices))

include hE j hl w hp ha hm

private theorem projection_step :
    let t := name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)
    let x := eval E Δ maj σ ρ
    let prev i := eval E Δ (h.projTerm (b.subst Subst.wk) i (.var (Fin.last m)))
      (σ.extend t) (Fin.snoc ρ x) = field x i
    (∀ f, (∀ i < f, prev i) → eval E Δ (h.projTerm b f maj) σ ρ = field x f) ∧
    ∀ i, (∀ f, prev f) → eval E Δ (h.projRecursive b i maj) σ ρ = Metalean.recField x i := by
  intro t x prev
  let A := b.ind s h.indices
  let a := indArgsName E Δ (b.subst σ)
  let ts := fun f => name E Δ (h.projType a f t) (h.projTerm a f t)
  let us := fun i => name E Δ (h.projRecursiveType a i t) (h.projRecursive a i t)
  have hx := hm.fixed w
  have ⟨ex, happ, hf, hr⟩ := j.projection_arguments hE h hl w hp ha (name_major h w hm.eq).right hx
  have proj {u : Level ℓ} {D : Expr ζ ℓ (m + 1)}
      {e : Expr ζ ℓ (m + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)}
      (p : IsStructure.Projection E Γ b b h u D D e) :
      let F := h.projection b u D e
      eval E Δ (F.apply s h.indices maj) σ ρ =
        project E Δ (name E Δ ((D.inst maj).subst σ) ((F.apply s h.indices maj).subst σ))
          (eval E Δ D (σ.extend t) (Fin.snoc ρ x),
            eval E Δ e (Fin.append (Fin.append σ ts) (Fin.interleave us us))
              (Fin.append (Fin.append ρ (field x))
                (Fin.interleave (Metalean.recField x) (Metalean.recField x)))) := by
    intro F
    let G := F.subst σ
    let is := Subst.comp h.indices σ
    let cs := fun c => eval E Δ (caseBody E F s c) σ ρ
    have ht := w.refl.sub hm.eq
    have he : eliminate E Δ s cs (canonical E Δ G) (indexNames E Δ G.args s is)
        (name E Δ (G.args.ind s is) (maj.subst σ)) x =
        eval E Δ e (Fin.append (Fin.append σ ts) (Fin.interleave us us))
          (Fin.append (Fin.append ρ (field x))
            (Fin.interleave (Metalean.recField x) (Metalean.recField x))) := by
      have hl' : (E.get (canonical E Δ G).args.head).block.level{(canonical E Δ G).args.levels}.rel := hl
      rw [eliminate, ite_eq_left hl']
      conv =>
        lhs
        rw [← (show _ = x from ex), unpack_pack, dataCase]
      simpa [runAt, cs, F, t, ts, us, a, x] using happ u D e
    have hname : name E Δ (motiveResult (G.motive s) is (maj.subst σ)) (G.apply s is (maj.subst σ)) =
        name E Δ ((D.inst maj).subst σ) ((F.apply s h.indices maj).subst σ) := by
      have hresult := w.refl.sub (p.result hm.eq)
      have hterm := w.refl.sub (p.term hm.eq)
      rw [Inductive.motiveResult_subst] at hresult
      exact name_eq (.ofDefEq hresult) (.defeqDF hresult.symm hterm)
    have hmotive : eval E Δ (motiveResult (F.motive s) h.indices maj) σ ρ =
        eval E Δ D (σ.extend t) (Fin.snoc ρ x) := by
      rw [motiveResult, Expr.apps_eq_self_of_zero (Fin.eq_zero_of_isEmpty h.no_indices), eval_app]
      simp only [F, IsStructure.projection]
      rw [eval_lam, app_lam, body, family]
      have hT := eq_typeName ht.regular
      have hnom : name E Δ (typeName E Δ (A.subst σ)) (maj.subst σ) = t :=
        (name_eq hT ht).symm
      rw [bind_typed _ (hT.conv ht), hnom]
      exact congr(eval E Δ D (σ.extend t) (Fin.snoc ρ $hx))
    conv =>
      lhs
      rw [eval_eq, Eliminator.apply, Eliminator.blockElim, evaluate, recursor]
    dsimp only
    rw [hname, hmotive, he]
  have ⟨hn, hk⟩ := projection_names hE h w hm.eq
  have hps p := (hp p).eq
  have has i := (ha i).eq
  constructor
  · intro f ih
    have he := proj (h.projection_spec hE (.id w.source) rfl rfl hps has f)
    dsimp only at he
    rw [← h.projTerm_eq_recr] at he
    have hfield := hf f ih
    simp only [← hn f] at hfield
    apply he.trans
    simpa [t, Expr.inst, CtorSig.caseOrdinary, Expr.boundVars, eval_eq E Δ (.var _), evaluate] using hfield
  · intro i ih
    have he := proj (h.recursive_projection_spec hE (.id w.source) rfl rfl hps has i)
    dsimp only at he
    rw [CtorSig.caseRecursive, eval_eq E Δ (.var _), evaluate, Fin.append_right,
      Fin.interleave_left] at he
    have hfield := hr i ih
    simp only [← hk i] at hfield
    apply he.trans
    simpa [t, Expr.inst, IsStructure.projRecursive, CtorSig.caseRecursive] using hfield

theorem eval_projections :
    let x := eval E Δ maj σ ρ
    (∀ f, eval E Δ (h.projTerm b f maj) σ ρ = field x f) ∧
    ∀ i, eval E Δ (h.projRecursive b i maj) σ ρ = Metalean.recField x i := by
  have prev (f : Fin (ι.ctors s c).nfields) :
      let t := name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)
      let x := eval E Δ maj σ ρ
      eval E Δ (h.projTerm (b.subst Subst.wk) f (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x) = field x f := by
    induction f using Fin.strong_induction_on generalizing m with
    | h f ih =>
      let A := b.ind s h.indices
      have ht := eq_name (w.refl.sub hm.eq)
      have wt := w.extend hm.eq.regular ht.right (by
        rw [← name_eq (IsType.typeEq ht.regular) ht]
        exact hm.fixed w)
      have hv := Judgment.id (Δ := Δ) wt.source (Fin.last m)
      rw [Expr.subst_id, Ctx.get_last, ← Expr.subst_wk, IndArgs.ind_subst,
        h.indices_eq (Subst.comp h.indices Subst.wk)] at hv
      have hp' := Judgment.params_wkN (Ξ := .snoc .nil A) hp
      have ha' := Judgment.inputs_wkN (Ξ := .snoc .nil A) hE w.source (fun p => (hp p).eq) ha
      have ⟨hf, _⟩ := j.projection_step hE (b := b.subst Subst.wk) h hl wt hp' ha' hv
      have he := hf f fun i hi => ih i hi (b := b.subst Subst.wk) j h hl wt hp' ha' hv
      rw [Subst.id, eval_eq E Δ (.var _), evaluate, Fin.snoc_last] at he
      exact he
  have ⟨hf, hr⟩ := j.projection_step hE h hl w hp ha hm
  exact ⟨fun f => hf f fun i _ => prev i, fun i => hr i prev⟩

end Block

theorem Judgment.etaStruct
    (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : (E.get b.head).block.IsStructure E s c)
    {maj : Expr ζ ℓ m} {is : Subst ζ ℓ (ι.nindices s) m}
    (hp : ∀ p, Judgment E Δ Γ (b.params p) (b.params p)
      ((E.get b.head).block.paramType b.levels b.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}))
    (hm : Judgment E Δ Γ maj maj (b.ind s is))
    (hr : E[Γ] ⊢ h.rebuildTerm b maj : b.ind s is) :
    Judgment E Δ Γ (h.rebuildTerm b maj) maj (b.ind s is) := by
  apply Judgment.ofRight (Defeq.etaStruct h (fun p => (hp p).eq) (fun i => (ha i).eq) hm.eq hr) hm
  intro σ ρ w
  rw [h.indices_eq is] at hm
  let B := b.subst σ
  let a := indArgsName E Δ B
  let x := eval E Δ maj σ ρ
  let fs := fun f => h.projTerm b f maj
  let gs := fun i => h.projRecursive b i maj
  have hx := hm.fixed w
  rw [show h.rebuildTerm b maj = b.ctor s c fs gs from rfl, IndArgs.ctor,
    eval_eq E Δ (.ctor ..), evaluate]
  by_cases hl : (E.get b.head).block.level{b.levels}.rel
  · have ⟨he, _⟩ := j.projection_arguments hE h hl w hp ha (name_major h w hm.eq).right hx
    have ⟨hn, hk⟩ := projection_names hE h w hm.eq
    simp only [h.projType_subst, h.projTerm_subst] at hn
    simp only [h.projRecursiveType_subst, h.projRecursive_subst] at hk
    have ⟨hf, hg⟩ := j.eval_projections hE h hl w hp ha hm
    have ef : Subst.comp fs σ = (fun i => h.projTerm B i (maj.subst σ)) :=
      funext fun i => h.projTerm_subst b σ i maj
    have eg : Subst.comp gs σ = (fun i => h.projRecursive B i (maj.subst σ)) :=
      funext fun i => h.projRecursive_subst b σ i maj
    have hl' : (E.get B.head).block.level{B.levels}.rel := hl
    rw [constructorValue, ite_eq_left hl', ef, eg]
    exact (congr(pack (Layer.ctor a s c $(funext hn) $(funext hk) $(funext hf) $(funext hg)))).trans he
  · have hl' : ¬ (E.get B.head).block.level{B.levels}.rel := hl
    have hl'' : ¬ (E.get a.head).block.level{a.levels}.rel := hl
    rw [eval_eq E Δ (b.ind s h.indices), IndArgs.ind, evaluate] at hx
    rw [project_unfold, next, inductiveCode, unpack_pack, reflect, ite_eq_right hl''] at hx
    rw [constructorValue, ite_eq_right hl']
    exact hx

end Metalean
