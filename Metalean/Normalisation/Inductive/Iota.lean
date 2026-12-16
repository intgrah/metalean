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
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inductive
import Metalean.Typing.Inversion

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

structure TypedStep (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A a b : Expr ζ ℓ n) : Prop where
  step : E[Γ] ⊢ a ↝ b
  defeq : E[Γ] ⊢ a ≡ b : A

private theorem TypedStep.lamApps {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    {e : Expr ζ ℓ (n + k)} {xs : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ (Δ.lam e).apps xs : T) :
    let b := e.subst (Fin.append Subst.id xs)
    Relation.ReflTransGen (TypedStep E Γ T) ((Δ.lam e).apps xs) b ∧ E[Γ] ⊢ b : T := by
  induction Δ using Tele.addInduction generalizing T with
  | nil => simpa using And.intro (Relation.ReflTransGen.refl (r := TypedStep E Γ T) (a := e)) ht
  | snoc k Δ A ih =>
    rw [Expr.apps_last] at ht ⊢
    have ⟨_, _, hf, hx, he⟩ := ht.app_inv
    have ⟨hs, hg⟩ := ih (e := .lam A e) (xs := Fin.init xs) hf
    have hp := hs.lift (p := TypedStep E Γ T) (fun g => Expr.app g (xs (Fin.last k)))
      (fun _ _ h => ⟨.app h.step, he.symm.conv (h.defeq.app hx)⟩)
    rw [Expr.subst] at hg hp
    have hb := WHRed.beta_defeq hE hΓ (he.symm.conv (hg.app hx))
    simpa! [Ctx.lam, Expr.inst_subst_lift, Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using
      And.intro (hp.tail ⟨.beta, hb⟩) hb.right

theorem TypedStep.projCtor {qs : Fin ι.nparams → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get η).block.IsStructure s c)
    (hz : (E.get η).block.level{ls} ≠ .zero) (f : Fin (ι.ctors s c).nfields)
    (ht : E[Γ] ⊢ h.projTerm η ls qs f (.ctor η s c ls ps fs rs) : T) :
    Relation.TransGen (TypedStep E Γ T) (h.projTerm η ls qs f (.ctor η s c ls ps fs rs)) (fs f) := by
  rw [h.projTerm_eq_recr] at ht ⊢
  have he := WHRed.iota_defeq hE hΓ ht
  refine .head' ⟨.iota hz, he⟩ ?_
  have hb := he.right
  have hr := Fin.eq_zero_of_isEmpty h.no_recursive
  rw [Inductive.iotaRhs, h.projectionCases_self,
    Expr.apps_eq_self_of_zero hr, Expr.apps_eq_self_of_zero hr] at hb ⊢
  simpa [Expr.boundVars] using (TypedStep.lamApps hE hΓ hb).1

end Metalean.Normalisation
