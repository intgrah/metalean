/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Projection

import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields m}
  {gs₁ gs₂ : Subst ζ ℓ (ι.ctors s c).nrecFields m}

theorem Judgment.ctor {us : Fin (ι.ctors s c).nfields → Level ℓ}
    {vs : Fin (ι.ctors s c).nrecFields → Level ℓ}
    (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hf : ∀ f, Judgment E Δ Γ (fs₁ f) (fs₂ f)
      (((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ f))
    (hg : ∀ f, Judgment E Δ Γ (gs₁ f) (gs₂ f)
      (((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fs₁ f))
    (ht : ∀ f, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ f ≡
      ((E.get a₂.head).block.ctors s c).ordinaryFieldExpr a₂.levels a₂.params fs₂ f : .sort (us f))
    (hu : ∀ f, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fs₁ f ≡
      ((E.get a₂.head).block.ctors s c).recursiveFieldExpr a₂ fs₂ f : .sort (vs f))
    (hi : E[Γ] ⊢ a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs₁) ≡
      a₂.ind s (((E.get a₂.head).block.ctors s c).targetIndex a₂.levels a₂.params fs₂) :
      .sort (E.get a₁.head).block.level{a₁.levels}) :
    Judgment E Δ Γ (a₁.ctor s c fs₁ gs₁) (a₂.ctor s c fs₂ gs₂)
      (a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs₁)) := by
  have h := Defeq.ctorDF (a₁ := a₁) (a₂ := a₂) hη hl (fun p => (hp p).eq) (fun i => (ha i).eq)
    (fun f => (hf f).eq) (fun f => (hg f).eq) ht hu hi
  refine ⟨h, ?_, ?_⟩
  · intro σ τ ρ w
    let b₁ := a₁.subst σ
    let b₂ := a₂.subst τ
    let C₁ := (E.get b₁.head).block.ctors s c
    let C₂ := (E.get b₂.head).block.ctors s c
    have hη' : b₁.head = b₂.head := hη
    have hl' : b₁.levels = b₂.levels := hl
    have hb := indArgsName_subst_eq (a₁ := a₁) (a₂ := a₂) hE w.left.source w.left.target
      w.eq hη hl (fun p => (hp p).eq) (fun i => (ha i).eq)
    have ef f : name E Δ (C₁.ordinaryFieldExpr b₁.levels b₁.params (fs₁.comp σ) f) (fs₁.comp σ f) =
        name E Δ (C₂.ordinaryFieldExpr b₂.levels b₂.params (fs₂.comp τ) f) (fs₂.comp τ f) := by
      have h := name_eq (w.type (ht f)) (w.sub (hf f).eq)
      rw [Ctor.ordinaryFieldExpr_subst, Ctor.ordinaryFieldExpr_subst] at h
      exact h
    have eg f : name E Δ (C₁.recursiveFieldExpr b₁ (fs₁.comp σ) f) (gs₁.comp σ f) =
        name E Δ (C₂.recursiveFieldExpr b₂ (fs₂.comp τ) f) (gs₂.comp τ f) := by
      have h := name_eq (w.type (hu f)) (w.sub (hg f).eq)
      rw [Ctor.recursiveFieldExpr_subst, Ctor.recursiveFieldExpr_subst] at h
      exact h
    have hlev : (E.get b₁.head).block.level{b₁.levels} = (E.get b₂.head).block.level{b₂.levels} := by
      rw [hη', hl']
    simp only [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue]
    rw [hlev]
    split
    · have heq := congr(pack (Layer.ctor $hb s c $(funext ef) $(funext eg)
        $(funext fun i => (hf i).agrees w) $(funext fun i => (hg i).agrees w)))
      exact congr(withFields E $hη' s c $heq $heq)
    · rfl
  · intro σ ρ w
    let b := a₁.subst σ
    let d := indArgsName E Δ b
    by_cases hs : (E.get a₁.head).block.level{a₁.levels}.rel ∧ (E.get a₁.head).block.Projection E s c
    · exact record_fixed hE j hs.2 hs.1 w (fun p => (hp p).left) (fun i => (ha i).left)
        (fun f => (hf f).left) (fun f => (hg f).left) h.left
    rw [IndArgs.ind, IndArgs.ctor, eval_eq E Δ (.ind ..), evaluate,
      eval_eq E Δ (.ctor ..), evaluate, project_unfold, next, inductiveCode, unpack_pack, reflect]
    by_cases hl : (E.get a₁.head).block.level{a₁.levels}.rel
    · have hn : ¬ ∃ c, (E.get d.head).block.Projection E s c :=
        fun hd => hd.elim fun _ hd => hs ⟨hl, (hd.ctor_unique c).symm ▸ hd⟩
      have hl' : (E.get d.head).block.level{d.levels}.rel := hl
      rw [ite_eq_left hl', dite_eq_right hn]
    · have hl' : ¬ (E.get d.head).block.level{d.levels}.rel := hl
      have hl'' : ¬ (E.get b.head).block.level{b.levels}.rel := hl
      rw [ite_eq_right hl', constructorValue, ite_eq_right hl'']

private theorem inst_eq_zero_of_le {u v : Level k} (h : u ≤ v)
    (ls : Param k → Level ℓ) (hz : v{ls} = .zero) : u{ls} = .zero := by
  apply Level.ext
  intro ν
  simp only [Level.eval_zero]
  apply Nat.eq_zero_of_le_zero
  calc
    u{ls}.eval ν ≤ v{ls}.eval ν := by
      rw [Level.eval_inst, Level.eval_inst]
      exact h _
    _ = 0 := by simp [hz]

private theorem erasedProjection {A maj : Expr ζ ℓ m} {idx : Nat}
    (ht : Judgment E Δ Γ A A .prop) (hp : E[Γ] ⊢ .proj idx maj : A)
    (hm : ∀ {σ ρ}, Admissible E Δ Γ σ ρ → eval E Δ maj σ ρ = ⊥) :
    Judgment E Δ Γ (.proj idx maj) (.proj idx maj) A := by
  refine ⟨hp, fun w => by simp [eval_proj, hm w.left, hm w.right], ?_⟩
  intro σ ρ w
  have e := ht.fixed w
  rw [eval_eq E Δ .prop, evaluate, project_unfold] at e
  have hd : decodeProp E (eval E Δ A σ ρ) = eval E Δ A σ ρ := by simpa [next, reflect] using e
  have hk := project_decodeProp E Δ (name E Δ (A.subst σ) ((.proj idx maj : Expr ζ ℓ m).subst σ))
    (eval E Δ A σ ρ) ⊥
  simpa [hd, eval_proj, hm w] using hk

private theorem Block.erasedProjections {a : IndArgs ζ ℓ m ι} {maj : Expr ζ ℓ m}
    (hE : EnvWF E) (j : Block E Δ (E.get a.head).block) (hΓ : E[Γ] ⊢ ok)
    (h : (E.get a.head).block.Projection E s c) (hz : (E.get a.head).block.level{a.levels} = .zero)
    (hp : ∀ p, Judgment E Δ Γ (a.params p) (a.params p)
      ((E.get a.head).block.paramType a.levels a.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a.head).block.inputTele a.levels a.params i)
      (a.inputs i) (a.inputs i) (.sort ((E.get a.head).block.inputLevels i){a.levels}))
    (hm : Judgment E Δ Γ maj maj (a.ind s h.indices))
    (f : (ι.ctors s c).Field) :
    Judgment E Δ Γ (.proj f.index maj) (.proj f.index maj) (h.projectionType E a f maj) := by
  have hm₀ {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} (w : Admissible E Δ Γ σ ρ) :
      eval E Δ maj σ ρ = ⊥ := by
    have hd := hm.fixed w
    rw [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate, project_unfold, next,
      inductiveCode, unpack_pack, reflect] at hd
    have hl : ¬ (E.get (indArgsName E Δ (a.subst σ)).head).block.level{
        (indArgsName E Δ (a.subst σ)).levels}.rel := by
      simp [indArgsName, IndArgs.subst, hz]
    rwa [ite_eq_right hl, eq_comm] at hd
  have hI := (hE.entryWF a.head).block
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have hf (i : Fin (ι.ctors s c).nfields) :
      Judgment E Δ Γ (.proj i.val maj) (.proj i.val maj) (h.projType E a i maj) := by
    induction i using Fin.strong_induction_on with
    | ind i ih =>
      have ⟨hΘ, q⟩ := ho a.levels i
      have ht := q.substitution hΘ.wf (Ctor.forall_ordinarySubst i.isLt.le hp
        (fun k => ih (k.castLE i.isLt.le) k.isLt))
      rw [inst_eq_zero_of_le (hI.projection_field_level h i) a.levels hz] at ht
      exact erasedProjection ht (h.projTerm_hasType hE (.id hΓ) i
        (fun p => (hp p).eq) (fun j => (ha j).eq) hm.eq) hm₀
  cases f with
  | inl i => exact hf i
  | inr i =>
    have ht := j.recursiveFieldExpr hE hΓ rfl rfl hp ha hf i
    dsimp only at ht
    rw [inst_eq_zero_of_le (hI.projection_recursive_level h i) a.levels hz] at ht
    exact erasedProjection ht (h.projRecursive_hasType hE (.id hΓ) i
      (fun p => (hp p).eq) (fun j => (ha j).eq) hm.eq) hm₀

theorem Judgment.projDF {maj₁ maj₂ : Expr ζ ℓ m} {f : (ι.ctors s c).Field} {u : Level ℓ}
    (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (h : (E.get a₁.head).block.Projection E s c) (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
      (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels}))
    (hm : Judgment E Δ Γ maj₁ maj₂ (a₁.ind s h.indices))
    (ht : Judgment E Δ Γ (h.projectionType E a₁ f maj₁) (h.projectionType E a₂ f maj₂) (.sort u)) :
    Judgment E Δ Γ (.proj f.index maj₁) (.proj f.index maj₂) (h.projectionType E a₁ f maj₁) := by
  have he := Defeq.projDF h hη hl (fun p => (hp p).eq) (fun i => (ha i).eq) hm.eq ht.eq
  refine ⟨he, fun w => ?_, ?_⟩
  · rw [eval_proj, eval_proj, hm.agrees w]
  · intro σ ρ w
    by_cases hrel : (E.get a₁.head).block.level{a₁.levels}.rel
    · have ⟨hc, hf, hr⟩ := j.projection_arguments hE h hrel w (fun p => (hp p).left)
        (fun i => (ha i).left) (h.toProjectible.name_major w hm.eq.left) (hm.fixed w)
      have ⟨hn, hk⟩ := projection_names hE h w hm.eq.left
      have hfield (i : Fin (ι.ctors s c).nfields) :
          eval E Δ (.proj i.val maj₁) σ ρ = field (unpack (eval E Δ maj₁ σ ρ)).components i := by
        rw [eval_proj]
        exact projectionValue_of_components hc (.inl i)
      cases f with
      | inl i =>
        rw [eval_proj, projectionValue_of_components hc (.inl i)]
        simp only [Projectible.projectionType, CtorSig.Field.index, Sum.elim_inl, hn i]
        exact hf i fun k _ => hfield k
      | inr i =>
        rw [eval_proj, projectionValue_of_components hc (.inr i)]
        simp only [Projectible.projectionType, CtorSig.Field.index, Sum.elim_inr, hk i]
        exact hr i hfield
    · have hz : (E.get a₁.head).block.level{a₁.levels} = .zero := by simpa using hrel
      exact (j.erasedProjections hE w.source h hz (fun p => (hp p).left) (fun i => (ha i).left)
        hm.left f).fixed w

theorem Judgment.projCtor {a : IndArgs ζ ℓ m ι}
    {fs : Subst ζ ℓ (ι.ctors s c).nfields m} {gs : Subst ζ ℓ (ι.ctors s c).nrecFields m}
    {f : (ι.ctors s c).Field} {u : Level ℓ}
    (hE : EnvWF E) (j : Block E Δ (E.get a.head).block) (h : (E.get a.head).block.Projection E s c)
    (hp : ∀ p, Judgment E Δ Γ (a.params p) (a.params p)
      ((E.get a.head).block.paramType a.levels a.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get a.head).block.inputTele a.levels a.params i)
      (a.inputs i) (a.inputs i) (.sort ((E.get a.head).block.inputLevels i){a.levels}))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs i))
    (hg : ∀ i, Judgment E Δ Γ (gs i) (gs i)
      (((E.get a.head).block.ctors s c).recursiveFieldExpr a fs i))
    (ht : E[Γ] ⊢ h.projectionType E a f (a.ctor s c fs gs) : .sort u)
    (hl : E[Γ] ⊢ .proj f.index (a.ctor s c fs gs) : h.projectionType E a f (a.ctor s c fs gs))
    (hr : Judgment E Δ Γ (Sum.elim fs gs f) (Sum.elim fs gs f)
      (h.projectionType E a f (a.ctor s c fs gs))) :
    Judgment E Δ Γ (.proj f.index (a.ctor s c fs gs)) (Sum.elim fs gs f)
      (h.projectionType E a f (a.ctor s c fs gs)) := by
  have he := Defeq.projCtor h (fun p => (hp p).eq) (fun i => (ha i).eq)
    (fun i => (hf i).eq) (fun i => (hg i).eq) ht hl hr.eq
  apply ofRight he hr
  intro σ ρ w
  have hv :
      projectionValue f.index (eval E Δ (a.ctor s c fs gs) σ ρ) =
        eval E Δ (Sum.elim fs gs f) σ ρ := by
    simp only [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue]
    by_cases hrel : (E.get (a.subst σ).head).block.level{(a.subst σ).levels}.rel
    · rw [ite_eq_left hrel, projectionValue, components_withFields_ctor, unpack_pack, Layer.projection_ctor]
      cases f <;> rfl
    rw [ite_eq_right hrel, projectionValue_bot]
    have hz : (E.get a.head).block.level{a.levels} = .zero := by
      simpa using (show ¬ (E.get a.head).block.level{a.levels}.rel from hrel)
    have hI := (hE.entryWF a.head).block
    cases f with
    | inl i =>
      have ⟨_, _, _, _, _, _, ho⟩ := j
      have ⟨hΘ, q⟩ := ho a.levels i
      have ht := q.substitution hΘ.wf (Ctor.forall_ordinarySubst i.isLt.le hp
        (fun k => hf (k.castLE i.isLt.le)))
      rw [inst_eq_zero_of_le (hI.projection_field_level h i) a.levels hz] at ht
      exact ((hf i).empty ht w).symm
    | inr i =>
      have ht := j.recursiveFieldExpr hE w.source rfl rfl hp ha hf i
      dsimp only at ht
      rw [inst_eq_zero_of_le (hI.projection_recursive_level h i) a.levels hz] at ht
      exact ((hg i).empty ht w).symm
  rw [eval_proj, hv]

end Metalean
