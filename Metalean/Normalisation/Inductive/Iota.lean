/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Telescope
public import Metalean.NormalForm.Denotation
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
  {xs : Fin (ι.nindices s) → Form E ℓ n .normal}

theorem Represents.indices
    (hΓ : E[Γ] ⊢ ok) (hI : InductiveWF E (E.get η).block)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hi₁ : ∀ i, Represents Γ (is₁ i) ((E.get η).block.indexType ls s ps is₁ i) (xs i))
    (hi₂ : ∀ i, Represents Γ (is₂ i) ((E.get η).block.indexType ls s ps is₂ i) (xs i))
    (i : Fin (ι.nindices s)) :
    E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps is₁ i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ht := Inductive.indexType_congrLt hI i hp
      (fun j => ((hi₁ j).sound (.id hΓ)).left) ih
    exact (hi₁ i).defeq hΓ ((hi₂ i).conv ht.symm)

variable {u : Level ℓ} {c : Fin (ι.nctors s)}
  {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {a : Expr ζ ℓ n}

theorem iota
    (hΓ : E[Γ] ⊢ ok) (hI : InductiveWF E (E.get η).block)
    (hl : (E.get η).block.LargeElim)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hm : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hc : ∀ t j, E[Γ] ⊢ cs t j : (E.get η).block.caseFnType η ls ps ms t j)
    (hf : ∀ f, E[Γ] ⊢ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊢ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ ((E.get η).block.ctors s c).targetIndex ls ps fs i :
      (E.get η).block.indexType ls s ps is₁ i)
    (ha : E[Γ] ⊢ a ≡ .ctor η s c ls ps fs rs : .ind η s ls ps is₁) :
    E[Γ] ⊢ .recr η s ls u ps ms cs is₁ a ≡
      (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs : Inductive.motiveResult (ms s) is₁ a := by
  have ht := Inductive.motiveResult_congr (hm s) hi ha
  have lhs := Inductive.iotaLhs_hasType (hI.ctors s c) (.inl hl) hΓ hp hm hc hf hr
  have rhs := hI.iotaRhs_hasType (.inl hl) hΓ hp hm hc hf hr
  have he := Defeq.iota hl hp hm hc hf hr ht.right lhs rhs
  exact (Defeq.recr (.inl hl) hp hm hc hi ha).trans (.defeqDF ht.symm he)

theorem transport
    (hΓ : E[Γ] ⊢ ok) (hI : InductiveWF E (E.get η).block)
    (hl : (E.get η).block.LargeElim) (hz : (E.get η).block.level{ls} = .zero)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hm : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps u t)
    (hc : ∀ t j, E[Γ] ⊢ cs t j : (E.get η).block.caseFnType η ls ps ms t j)
    (hi : ∀ i, Represents Γ (is₁ i) ((E.get η).block.indexType ls s ps is₁ i) (xs i))
    (ht : ∀ i, Represents Γ (((E.get η).block.ctors s c).targetIndex ls ps fs i)
      ((E.get η).block.indexType ls s ps (((E.get η).block.ctors s c).targetIndex ls ps fs) i)
      (xs i))
    (ha : E[Γ] ⊢ a : .ind η s ls ps is₁)
    (hf : ∀ f, E[Γ] ⊢ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊢ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r) :
    E[Γ] ⊢ .recr η s ls u ps ms cs is₁ a ≡
      (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs : Inductive.motiveResult (ms s) is₁ a := by
  have he := Represents.indices hΓ hI hp hi ht
  have h := Defeq.indDF hp he
  have hp' := h.left
  rw [hz] at hp'
  have hb := Defeq.ctor_congr hI hp hf hr
  exact iota hΓ hI hl hp hm hc hf hr he (.proofIrrel hp' ha (.defeqDF h.symm hb))

theorem Computable.iotaRhs (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : DataType E Γ ((E.get η).block.caseFnType η ls ps ms s c))
    (hc : E[Γ] ⊩ cs s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hf : ∀ f, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ fs f : C.ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ rs r : C.recursiveFieldExpr η ls ps fs r)
    (hi : ∀ r, let D := (E.get η).block
      let C := D.ctors s c
      E[Γ] ⊩ D.iotaIHs η ls u ps ms cs s c fs rs r : C.ihTypeWith ls ms ps fs rs r) :
    E[Γ] ⊩ (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs :
      (E.get η).block.iotaType η ls ps ms s c fs rs := by
  unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele Ctx.pi at ht hc
  simp only [Tele.foldr_append] at ht hc
  rw [← Expr.subst_id (Tele.foldr ..)] at ht hc
  have ⟨ht, hfs⟩ := ht.apps (xs := fs) hE hΓ fun f => by
    simp only [Ctor.ordinaryFieldTele]
    simpa [Expr.boundVars, Ctor.ordinaryFieldExpr, Ctor.fieldType] using hf f
  have ⟨ht, hrs⟩ := ht.apps (xs := rs) hE hΓ fun r => by
    simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes, Expr.wkN_subst_append]
    simpa [Expr.boundVars, Ctor.recursiveFieldExpr] using hr r
  let ihs := (E.get η).block.iotaIHs η ls u ps ms cs s c fs rs
  have ⟨_, hihs⟩ := ht.apps (xs := ihs) hE hΓ fun r => by
    simp only [Ctor.ihTele, Ctx.entry_ofTypes, Expr.wkN_subst_append, Ctor.ihType]
    simpa [ihs, Ctor.ihTypeWith, CtorSig.fieldParams, CtorSig.fieldOrdinary,
      CtorSig.fieldRecursive] using hi r
  have he := hihs (hrs (hfs hc))
  change E[Γ] ⊩ (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs :
    ((E.get η).block.caseType η ls ps ms s c).subst ((ι.ctors s c).caseSubst fs rs ihs) at he
  simpa! [Inductive.caseType, Inductive.iotaType] using he

end Metalean.Normalisation
