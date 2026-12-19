/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Record
public import Metalean.Injectivity.Structure

import Metalean.Syntax.Inductive.Iota.Substitution
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}
  {x : V ζ ℓ n} {t : Expr ζ ℓ n}
  {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {us : Subst ζ ℓ (ι.ctors s c).nrecFields n}
  {xs : Val ζ ℓ n (ι.ctors s c).nfields} {ys : Val ζ ℓ n (ι.ctors s c).nrecFields}

theorem apps_projection
    (h : (E.get b.head).block.IsStructure E s c)
    (u : Level ℓ) (D : Expr ζ ℓ (m + 1))
    (e : Expr ζ ℓ (m + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields))
    (ho : ∀ z, apps (eval E Δ
      ((((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params).lam z) σ ρ) ts xs =
      eval E Δ z (Fin.append σ ts) (Fin.append ρ xs))
    (ht : ∀ j, E[Δ] ⊢ us j : ((b.recField E s c j).type (b.subst (Subst.wkN _))).subst (Fin.append σ ts))
    (hn : ∀ j, name E Δ (((b.recField E s c j).type (b.subst (Subst.wkN _))).subst
      (Fin.append σ ts)) (us j) = us j)
    (hx : ∀ j, project E Δ (us j) (eval E Δ ((b.recField E s c j).type (b.subst (Subst.wkN _)))
      (Fin.append σ ts) (Fin.append ρ xs), ys j) = ys j) :
    apps (apps (eval E Δ (caseBody E (h.projection b u D e) s c) σ ρ) ts xs) us ys =
      eval E Δ e (Fin.append (Fin.append σ ts) (Fin.interleave us us))
        (Fin.append (Fin.append ρ xs) (Fin.interleave ys ys)) := by
  let χ := ι.ctors s c
  let C := (E.get b.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele b.levels b.params
  let b' := b.subst (Subst.wkN χ.nfields)
  let A (j : Fin χ.nrecFields) := (b.recField E s c j).type b'
  let F := h.projection b u D e
  let G := (F.subst (Subst.wkN χ.nfields)).subst (Subst.wkN χ.nrecFields)
  let fs : Subst ζ ℓ χ.nfields (m + χ.nfields + χ.nrecFields) := χ.fieldOrdinary
  let rs : Subst ζ ℓ χ.nrecFields (m + χ.nfields + χ.nrecFields) := χ.fieldRecursive
  let σ' := Fin.append σ ts
  let ρ' := Fin.append ρ xs
  let σ'' := Fin.append σ' us
  let ρ'' := Fin.append ρ' ys
  have hlam {k : Nat} (Φ : Ctx ζ ℓ (m + χ.nfields) k) (z : Expr ζ ℓ k) :
      (Ξ ++ Φ).lam z = Ξ.lam (Φ.lam z) :=
    Tele.foldr_append Expr.lam z Ξ Φ
  have hbody : caseBody E F s c = Ξ.lam ((Ctx.ofTypes A).lam (G.iotaRhs E s c fs rs)) := by
    simp only [caseBody, F, IsStructure.projection]
    rw [b.fieldTele_eq E s c, hlam, ← Eliminator.subst_subst]
    rfl
  have hih : G.iotaIH E s c fs rs = rs := by
    funext j
    have hj : G.choices s c j = .skip := rfl
    simp [Eliminator.iotaIH, Eliminator.field, hj, RecField.skip, Lifting.const, Lifting.subst, Expr.inst]
  have hm : eval E Δ (G.minor s c) σ'' ρ'' = eval E Δ (F.minor s c) σ ρ := by
    have h₁ := eval_wkN (E := E) (Δ := Δ) (σ := σ') (ρ := ρ') ((F.minor s c).wkN χ.nfields) us ys
    have h₂ := eval_wkN (E := E) (Δ := Δ) (σ := σ) (ρ := ρ) (F.minor s c) ts xs
    rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst] at h₁
    rw [Expr.wkN_eq_subst] at h₂
    exact h₁.trans h₂
  have hf : (fun i => (fs i).subst σ'') = ts :=
    funext fun i => (Fin.append_left σ' us (i.natAdd m)).trans (Fin.append_right σ ts i)
  have hf' : (fun i => eval E Δ (fs i) σ'' ρ'') = xs := by
    funext i
    simp [fs, ρ'', ρ', χ, CtorSig.fieldOrdinary, Expr.boundVars, eval_eq, evaluate]
  have hr : (fun i => (rs i).subst σ'') = us :=
    funext fun i => Fin.append_right σ' us i
  have hr' : (fun i => eval E Δ (rs i) σ'' ρ'') = ys := by
    funext i
    exact (eval_eq E Δ _ _ _).trans (Fin.append_right ρ' ys i)
  have hg : (fun i => ((Fin.interleave rs rs) i).subst σ'') = Fin.interleave us us := by
    rw [Fin.interleave_comp, hr]
  have hg' : (fun i => eval E Δ (Fin.interleave rs rs i) σ'' ρ'') = Fin.interleave ys ys := by
    rw [Fin.interleave_comp rs rs (fun t => eval E Δ t σ'' ρ''), hr']
  rw [hbody, ho, apps_lam_ofTypes A us ys ht hn hx]
  rw [Eliminator.iotaRhs, hih, eval_apps, eval_apps, hm, hf, hf', hg, hg']
  let ls (j : Fin χ.nrecFields) := (b.recField E s c j).level E (E.get b.head).block b.levels
  have hconst : F.field E s c = fun j => Lifting.const (A j) (ls j) := by
    funext j
    have hj : F.choices s c j = .skip := rfl
    rw [Eliminator.field, hj, RecField.interpret_skip]
    rfl
  have hminor : F.minor s c = (Ξ ++ Lifting.tele (F.field E s c)).lam e :=
    h.projectionCases_self b u D e
  rw [hminor, hlam, ho, hconst]
  exact apps_lam_const A us ys ht hn hx ls e

theorem Block.projection_arguments
    (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : (E.get b.head).block.IsStructure E s c)
    (hl : (E.get b.head).block.level{b.levels}.rel)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ p, Judgment E Δ Γ (b.params p) (b.params p)
      ((E.get b.head).block.paramType b.levels b.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}))
    (ht : E[Δ] ⊢ t : (b.subst σ).ind s h.indices)
    (hx : project E Δ t (eval E Δ (b.ind s h.indices) σ ρ, x) = x) :
    let B := b.subst σ
    let a := indArgsName E Δ B
    let ts := fun f => name E Δ (h.projType a f t) (h.projTerm a f t)
    let us := fun j => name E Δ (h.projRecursiveType a j t) (h.projRecursive a j t)
    pack (.ctor a s c ts us (field x) (Metalean.recField x)) = x ∧
    (∀ u D e, apps (apps (eval E Δ (caseBody E (h.projection b u D e) s c) σ ρ) ts (field x))
        us (Metalean.recField x) =
      eval E Δ e (Fin.append (Fin.append σ ts) (Fin.interleave us us))
        (Fin.append (Fin.append ρ (field x)) (Fin.interleave (Metalean.recField x) (Metalean.recField x)))) ∧
    (∀ f, (∀ i < f, eval E Δ (h.projTerm (b.subst Subst.wk) i (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x) = field x i) →
      project E Δ (ts f) (eval E Δ (h.projType (b.subst Subst.wk) f (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x), field x f) = field x f) ∧
    ∀ j, (∀ i, eval E Δ (h.projTerm (b.subst Subst.wk) i (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x) = field x i) →
      project E Δ (us j) (eval E Δ (h.projRecursiveType (b.subst Subst.wk) j (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x), Metalean.recField x j) = Metalean.recField x j := by
  intro B a ts us
  let fs := fun f => h.projTerm B f t
  let C := (E.get b.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele b.levels b.params
  let qs := fun i => h.projTerm a i t
  let A := fun i => (b.recField E s c i).type (b.subst (Subst.wkN _))
  have ⟨_, hT⟩ := ht.regular
  have ⟨hp', ha', _⟩ := hT.ind_typed hE w.target
  have ep p : E[Δ] ⊢ B.params p ≡ a.params p : (E.get B.head).block.paramType B.levels B.params p :=
    eq_name (hp' p)
  have ea := inputs_eq_indArgsName hE w.target hp' ha'
  have hB : (E.get B.head).block.IsStructure E s c := h
  have ef f := hB.projTerm_congr (a₂ := a) hE (.id w.target) f rfl rfl ep ea ht
  have et f := hB.projType_congr (a₂ := a) hE (.id w.target) f rfl rfl ep ea ht
  have eg i := hB.projRecursive_congr (a₂ := a) hE (.id w.target) i rfl rfl ep ea ht
  have er i := hB.projRecursiveType_congr (a₂ := a) hE (.id w.target) i rfl rfl ep ea ht
  have eq f : E[Δ] ⊢ qs f ≡ fs f : C.ordinaryFieldExpr b.levels a.params qs f :=
    (et f).conv (ef f).symm
  have ⟨jp, _, _, _, _, _, jo⟩ := j
  have wp := w.comp (jp b.levels).wf (((E.get b.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hp)
  have v := ((jp b.levels).related wp (paramSubstEq ep)).symm
  have ⟨hΞ, _⟩ := j.fieldTele hE w.source hp ha s c
  rw [IndArgs.ind, eval_eq, evaluate] at hx
  have ⟨ex, q, r⟩ := record_components hB hl hx
  have ⟨vt, ho⟩ := j.ordinary_arguments (fs := qs)
    hE w hΞ v (fun i => (eq i).left) q
  have ed f : E[Δ] ⊢ fs f ≡ ts f : C.ordinaryFieldExpr B.levels B.params fs f :=
    (ef f).trans ((et f).symm.conv (eq_name (eq f).left))
  have ew : E[Δ] ⊢ Fin.append σ fs ≡ Fin.append σ ts ⊣ Γ ++ Ξ :=
    SubstEq.extendFamily w.typed fun i => by simpa [Ξ] using! ed i
  have vt' := hΞ.related vt (ew.symm (hΞ.wf.appendCtxWF w.source)) (by simpa using w.refl)
  have hI := (hE.entryWF b.head).block
  have hu i :
      E[Δ] ⊢ us i : (A i).subst (Fin.append σ ts) ∧
      name E Δ ((A i).subst (Fin.append σ ts)) (us i) = us i := by
    have harg : (A i).subst (Fin.append σ ts) = C.recursiveFieldExpr B ts i := by
      simp [A, IndArgs.recField, C, B, Ctor.recursiveFieldExpr, RecField.instantiatedType]
      rfl
    have hj := TypeEq.ofDefEq ((hI.ctors s c).recursiveFieldExpr_congr (a₂ := B)
      hE (.id w.target) i rfl rfl hp' ha' ed)
    have he := (er i).symm.trans hj
    have hu := eq_name ((er i).conv (eg i).right)
    rw [harg]
    exact ⟨he.conv hu.right, (name_eq he hu).symm⟩
  have hz i : project E Δ (us i) (eval E Δ (A i) (Fin.append σ ts) (Fin.append ρ (field x)),
      Metalean.recField x i) = Metalean.recField x i :=
    (congrArg (fun y => project E Δ (us i) (y, Metalean.recField x i))
      (ho (A i)).2.symm).trans (r i)
  have hf (f : Fin (ι.ctors s c).nfields)
      (ih : ∀ i < f, eval E Δ (h.projTerm (b.subst Subst.wk) i (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x) = field x i) :
      project E Δ (ts f) (eval E Δ (h.projType (b.subst Subst.wk) f (.var (Fin.last m)))
        (σ.extend t) (Fin.snoc ρ x), field x f) = field x f := by
    have d := (jo b.levels f).2.agrees (j.fields v eq q f.val f.isLt.le)
    rw [h.projType_eq, Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst, Subst.append_comp]
    simp only [funext (Subst.comp.eq_def _ (σ.extend t)),
      Fin.append_comp _ _ (fun e => eval E Δ e (σ.extend t) (Fin.snoc ρ x)),
      fun k : Fin f.val => ih (k.castLE f.isLt.le) k.isLt]
    simp only [h.projTerm_subst, IndArgs.subst_subst, Subst.wk_comp_extend, Expr.subst, Subst.extend_last]
    simp only [IndArgs.subst, Subst.comp, Expr.subst_wk, Expr.wk_subst_extend, eval_wk]
    exact (congrArg (fun y => project E Δ (ts f) (y, field x f)) d.symm).trans (q f)
  refine ⟨ex, fun u D e => apps_projection h u D e (fun z => (ho z).1)
    (fun i => (hu i).1) (fun i => (hu i).2) hz, hf, ?_⟩
  intro i ih
  rw [eval_projRecursiveType h i ih, ← (j.recField hE w.source rfl rfl hp ha c i).agrees vt']
  exact hz i

end Metalean
