/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Block
public import Metalean.Normalisation.Inductive.Field

import Metalean.Typing.Inductive
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps qs : Subst ζ ℓ ι.nparams n}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields n}

theorem Normalises.inputs_defeq
    {as bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {xs : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
    (hE : EnvWF E) (hI : InductiveWF E I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ qs p : I.paramType ls ps p)
    (ha : ∀ i, E[Γ ++ I.inputTele ls ps i] ⊢ as i ⇓ xs i : .sort (I.inputLevels i){ls})
    (hb : ∀ i, E[Γ ++ I.inputTele ls qs i] ⊢ bs i ⇓ xs i : .sort (I.inputLevels i){ls})
    (i : Fin ι.nnestables) :
    E[Γ ++ I.inputTele ls ps i] ⊢ as i ≡ bs i : .sort (I.inputLevels i){ls} := by
  have hΓ₁ := (hI.inputTele i (fun p => (hp p).left)).appendCtxWF hΓ
  have hΓ₂ := (hI.inputTele i (fun p => Inductive.paramType_conv hI p hp)).appendCtxWF hΓ
  have hσ := hI.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
  have w := (Extension.id hΓ₂).conv hΓ₁ hσ.1
  exact ((ha i).represents hE hΓ₁).defeq hΓ₁ (by simpa using (((hb i).read hE).atExt w).2)

theorem ValidBlock.fieldTypeAt (h : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p) (f : Fin (ι.ctors s c).nfields)
    (hf : ∀ g < f, E[Γ] ⊩ fs g : (I.ctors s c).ordinaryFieldExpr ls ps fs g) :
    let C := I.ctors s c
    E[Γ] ⊩ C.ordinaryFieldExpr ls ps fs f : .sort (C.ordinary f).level{ls} := by
  have .intro _ _ _ _ _ _ ht := h
  exact (ht ls f).subst ⟨hΓ, Ctor.forall_ordinarySubst (motive := fun a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (fds₁ := fun g => fs (g.castLE f.isLt.le))
    (fds₂ := fun g => fs (g.castLE f.isLt.le))
    f.isLt.le hp (fun g => hf (g.castLE f.isLt.le) g.isLt)⟩

theorem Computes.ordinary {P Q : CandidateFamily ζ ℓ}
    (hI : InductiveWF E I) (h : ValidBlock E ℓ I) (hΓ : E[Γ] ⊢ ok)
    (hz : I.level{ls} ≠ .zero) (hu : rank I.level{ls} ≤ k)
    (hP : Computes E P k) (hQ : Computes E Q k)
    (hp : ∀ p, E[Γ] ⊩ ps p : I.paramType ls ps p)
    (he : ∀ p, E[Γ] ⊢ ps p ≡ qs p : I.paramType ls ps p)
    (hf : ∀ f, P.atType E Γ ((I.ctors s c).ordinaryFieldExpr ls qs fs f) (fs f))
    (f : Fin (ι.ctors s c).nfields) :
    E[Γ] ⊩ fs f : (I.ctors s c).ordinaryFieldExpr ls ps fs f ∧
    Q.atType E Γ ((I.ctors s c).ordinaryFieldExpr ls qs fs f) (fs f) := by
  induction f using WellFoundedLT.induction with
  | ind f ih =>
    have hC := hI.ctors s c
    have hr : rank ((I.ctors s c).ordinary f).level{ls} ≤ rank I.level{ls} := by
      rcases (hC.ordinary f).levelOK with h₀ | hr
      · simp [h₀] at hz
      unfold rank
      rw [Level.eval_inst, Level.eval_inst]
      exact hr _
    have ht := h.fieldTypeAt (s := s) (c := c) (fs := fs) hΓ hp f fun g hg => (ih g hg).1
    have he' := TypeEq.ofDefEq (hC.ordinaryFieldExpr_congr hI.params f he
      (fds₁ := fs) (fds₂ := fs) fun g hg => (ih g hg).1.typed)
    have ep := (P.conv he').symm.trans (hP.eq hΓ (hr.trans hu) ht)
    have eq := (Q.conv he').symm.trans (hQ.eq hΓ (hr.trans hu) ht)
    have hf' := ep ▸ hf f
    exact ⟨hf', eq.symm ▸ hf'⟩

end Metalean.Normalisation
