/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Formation

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {rs : Subst ζ ℓ (ι.ctors s c).nrecFields n}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n}

theorem ValidBlock.target (hb : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : (I.ctors s c).ordinaryFieldExpr ls ps fs f)
    (i : Fin (ι.nindices s)) :
    let is := (I.ctors s c).targetIndex ls ps fs
    E[Γ] ⊩ is i : I.indexType ls s ps is i := by
  have .intro _ _ _ ht _ _ _ := hb
  have w := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs) I hΓ hp hf
  have h := (ht ls s c i).subst w
  simpa [Ctor.targetIndex, Subst.wkN] using! h

theorem ValidBlock.recursive (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (r : Fin (ι.ctors s c).nrecFields) :
    let C := (E.get a.head).block.ctors s c
    E[Γ] ⊩ C.recursiveFieldExpr a fs r :
      .sort ((C.recursive r).level E (E.get a.head).block Level.param){a.levels} := by
  have .intro _ _ _ _ _ hr _ := hb
  have w := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs) _ hΓ ha.params hf
  simp only [RecField.level_instL, Level.inst_param_tuple]
  apply (hr a.levels r).computable hE w rfl rfl (by simp) ha
  intro _ n Γ b s is he hΓ h hi
  rw [← he] at hi ⊢
  exact .ind hE hΓ (he.symm ▸ hb) h hi

theorem Computable.ctor (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (hr : ∀ r, E[Γ] ⊩ rs r : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs r) :
    E[Γ] ⊩ a.ctor s c fs rs :
      a.ind s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) := by
  have hi := hb.target (s := s) (c := c) (fs := fs) hΓ ha.params hf
  have ht := Defeq.ctor_congr (a₁ := a) (a₂ := a) (s := s) (c := c)
    (fds₁ := fs) (fds₂ := fs) (recFds₁ := rs) (recFds₂ := rs) hE (.id hΓ) rfl rfl
    (fun p => (ha.params p).typed) (fun i => (ha.input hE hΓ hb i).typed)
    (fun f => (hf f).typed) (fun r => (hr r).typed)
  by_cases hz : (E.get a.head).block.level{a.levels} = .zero
  · have hd := Computable.ind hE hΓ hb ha hi
    rw [hz] at hd
    exact .of_proof hE hΓ hd ht
  have ⟨_, _, hn, hm⟩ := ha.reify hE hΓ hb
  have ⟨_, hf'⟩ := Fin.exists_forall fun f => (hf f).reify hE hΓ
  have ⟨_, hr'⟩ := Fin.exists_forall fun r => (hr r).reify hE hΓ
  rw [Computable.ind_eq hE hΓ hb ha hi hz hn hm]
  refine ⟨ht, .ctor (b := a) (fs := fs) (rs := rs) (.refl .ctor) hn hm hf' hr' ?_ ?_⟩
  · intro m Δ σ hσ f
    have h := (hf f).map hσ
    exact ComputableAt.intro (eq_typeName h.typed.regular).symm h
  intro m Δ σ hσ r
  have h := (hr r).map hσ
  have .intro hd hx := h
  exact ((hd.fieldAccessible hE (Computes.computable hE _) hσ.target le_rfl).mp hx).2

theorem Valid.ctor (hE : EnvWF E) (hb : ValidBlock E ℓ (E.get a.head).block)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels})
    (hf : ∀ f, E[Γ] ⊨ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (hr : ∀ r, E[Γ] ⊨ rs r : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs r) :
    E[Γ] ⊨ a.ctor s c fs rs :
      a.ind s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) := by
  constructor
  intro m Δ σ w
  rw [IndArgs.ctor_subst, IndArgs.ind_subst, Ctor.targetIndex_tuple_subst]
  exact .ctor hE w.target hb (.of_valid w hp ha)
    (fun f => by simpa [IndArgs.subst, Subst.comp] using (hf f).subst w)
    (fun r => by simpa [Subst.comp] using! (hr r).subst w)

theorem Computable.projection {maj : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (h : (E.get a.head).block.Projection E s c) (f : (ι.ctors s c).Field)
    (hm : E[Γ] ⊩ maj : a.ind s h.indices)
    (ht : E[Γ] ⊩ h.projectionType E a f maj : .sort u) :
    E[Γ] ⊩ .proj f.index maj : h.projectionType E a f maj := by
  have hp p := (ha.params p).typed
  have hi i := (ha.input hE hΓ hb i).typed
  have hproj {x y} (he : E[Γ] ⊢ x ≡ y : a.ind s h.indices) :=
    h.projection_congr (a₂ := a) hE (.id hΓ) f rfl rfl hp hi he
  by_cases hz : (E.get a.head).block.level{a.levels} = .zero
  · have hB := (hE.entryWF a.head).block
    have hl {v : Level ι.nlevels} (hv : v ≤ (E.get a.head).block.level) :
        v{a.levels} = .zero := Level.ext fun ν => by
      apply Nat.eq_zero_of_le_zero
      rw [← Level.eval_zero ν, ← hz, Level.eval_inst, Level.eval_inst]
      exact hv _
    apply Computable.of_proof hE hΓ _ (hproj hm.typed).left
    cases f with
    | inl f =>
      have he := h.projection_spec hE (.id hΓ) rfl rfl hp hi f hm.typed
      rw [(Defeq.uniqTy hE hΓ ht.typed he.left).sort_inj hE hΓ,
        hl (hB.projection_field_level h f)] at ht
      exact ht
    | inr j =>
      have he := h.recursive_projection_spec hE (.id hΓ) rfl rfl hp hi j hm.typed
      rw [(Defeq.uniqTy hE hΓ ht.typed he.left).sort_inj hE hΓ,
        hl (hB.projection_recursive_level h j)] at ht
      exact ht
  have ⟨_, _, hn, hs⟩ := ha.reify hE hΓ hb
  have hd := hm.typed
  rw [Computable.ind_eq hE hΓ hb ha h.no_indices.elim hz hn hs] at hm
  have ⟨b, hh⟩ := hm.rel.head
  have he := (hh.here hE hΓ hd).defeq
  have ⟨hf, hr⟩ := (hm.rel.heads hh).projections hE hΓ hb hz ha.params hn hs
    (fun hf j => hb.recursive hE hΓ ha hf j) h he.right hh.reduct.2
  apply Computable.expandHeads hE hΓ (Expr.proj f.index) hh hd
  · intro x y hs hxy hyb
    exact ⟨.proj hs, (hproj hxy).retype hE hΓ (hproj (he.trans (hxy.trans hyb).symm)).right⟩
  have he' := (hproj he).right
  cases f with
  | inl f => exact (hf f).conv hE hΓ ht he'
  | inr j => exact (hr j).conv hE hΓ ht he'

theorem Valid.projection {maj : Expr ζ ℓ n} {u : Level ℓ}
    (hE : EnvWF E) (hb : ValidBlock E ℓ (E.get a.head).block)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels})
    (h : (E.get a.head).block.Projection E s c) (f : (ι.ctors s c).Field)
    (hm : E[Γ] ⊨ maj : a.ind s h.indices)
    (ht : E[Γ] ⊨ h.projectionType E a f maj : .sort u) :
    E[Γ] ⊨ .proj f.index maj : h.projectionType E a f maj := by
  refine ⟨fun w => ?_⟩
  simpa using Computable.projection hE w.target hb (.of_valid w hp ha) h f
    (by simpa using hm.subst w) (by simpa using ht.subst w)

end Metalean.Normalisation
