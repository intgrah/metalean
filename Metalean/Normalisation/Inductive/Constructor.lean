/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Formation

import Metalean.Typing.Inductive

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

end Metalean.Normalisation
