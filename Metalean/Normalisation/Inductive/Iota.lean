/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Denotation
public import Metalean.NormalForm.Evaluation
public import Metalean.Typing.Env.Defs

import Metalean.SubjectReduction
import Metalean.Typing.Env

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

variable {F : Eliminator ζ ℓ n ι} {c : Fin (ι.nctors s)}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
  {a : Expr ζ ℓ n}

theorem iota {A : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ F.apply s is₁ a : A)
    (ha : E[Γ] ⊢ a ≡ F.args.ctor s c fs rs : F.args.ind s is₁) :
    E[Γ] ⊢ F.apply s is₁ a ≡ F.iotaRhs E s c fs rs : A := by
  have ⟨hp, hi, hP, hh, hr, hm, hc, hq, hj, _⟩ := Defeq.recr_typed (F := F) hE hΓ ht
  have he := Defeq.recr (F₁ := F) (F₂ := F) rfl rfl hp hi rfl hP hh rfl hr hm hc hq hj ha
  have he' := ht.recr_result.symm.conv he
  exact he'.trans (WHRed.iota_defeq (F := F) hE hΓ he'.right)

theorem transport {A : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hz : (E.get F.args.head).block.level{F.args.levels} = .zero)
    (ht : E[Γ] ⊢ F.apply s is₁ a : A)
    (hi : ∀ i, Represents Γ (is₁ i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params is₁ i) (xs i))
    (hj : ∀ i, Represents Γ (F.targetIndices E s c fs i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params
        (F.targetIndices E s c fs) i) (xs i))
    (hc : E[Γ] ⊢ F.args.ctor s c fs rs : F.args.ind s (F.targetIndices E s c fs)) :
    E[Γ] ⊢ F.apply s is₁ a ≡ F.iotaRhs E s c fs rs : A := by
  have ⟨hp, ha, _, _, _, _, _, _, _, hm⟩ := Defeq.recr_typed (F := F) hE hΓ ht
  have he := Represents.indices hΓ (hE.entryWF F.args.head).block hp hi hj
  have h := Defeq.indDF (a₁ := F.args) (a₂ := F.args) rfl rfl hp ha he
  have hp' := h.left
  rw [hz] at hp'
  exact iota (F := F) hE hΓ ht (.proofIrrel hp' hm (.defeqDF h.symm hc))

end Metalean.Normalisation
