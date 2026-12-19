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
import Metalean.Typing.Env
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

private theorem TypedStep.iotaLam {T : Expr ζ ℓ n}
    {x : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hz : (E.get F.args.head).block.level{F.args.levels} ≠ .zero)
    (hx : F.minor s c = (F.caseTele E s c).lam x)
    (ht : E[Γ] ⊢ F.apply s is₁ (.ctor F.args.head s c ls ps as fs rs) : T) :
    Relation.TransGen (TypedStep E Γ T) (F.apply s is₁ (.ctor F.args.head s c ls ps as fs rs))
      (x.subst ((ι.ctors s c).caseSubst fs rs (F.iotaIH E s c fs rs))) := by
  have happs {k : Nat} {ys : Fin k → Expr ζ ℓ n} {a U : Expr ζ ℓ n}
      (ht : E[Γ] ⊢ a.apps ys : U) :
      ∃ V, (E[Γ] ⊢ a : V) ∧ ∀ {b}, (E[Γ] ⊢ b : V) →
        Relation.ReflTransGen (TypedStep E Γ V) a b →
        Relation.ReflTransGen (TypedStep E Γ U) (a.apps ys) (b.apps ys) ∧ (E[Γ] ⊢ b.apps ys : U) := by
    induction k generalizing U with
    | zero => exact ⟨U, ht, fun hb hs => ⟨hs, hb⟩⟩
    | succ k ih =>
      rw [Expr.apps_last] at ht
      have ⟨_, _, hf, hy, he⟩ := ht.app_inv
      have ⟨V, ha, hlift⟩ := ih hf
      refine ⟨V, ha, fun hb hs => ?_⟩
      have ⟨hw, hg⟩ := hlift hb hs
      rw [Expr.apps_last, Expr.apps_last]
      exact ⟨hw.lift (fun g => Expr.app g (ys (Fin.last k)))
        (fun _ _ h => ⟨.app h.step, he.symm.conv (h.defeq.app hy)⟩), he.symm.conv (hg.app hy)⟩
  have hi := WHRed.iota_defeq (F := F) hE hΓ ht
  refine .head' ⟨?_, hi⟩ ?_
  · cases F with
    | mk b => cases b; exact .iota hz
  have ht := hi.right
  rw [Eliminator.iotaRhs, hx, Eliminator.caseTele, Ctx.lam, Tele.foldr_append] at ht ⊢
  let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Θ := Lifting.tele (F.field E s c)
  let ys := Fin.interleave rs (F.iotaIH E s c fs rs)
  change E[Γ] ⊢ ((Δ.lam (Θ.lam x)).apps fs).apps ys : T at ht
  have ⟨_, hf, hlift⟩ := happs ht
  have ⟨hs, hg⟩ := TypedStep.lamApps hE hΓ hf
  have ⟨hw, hb⟩ := hlift hg hs
  rw [Ctx.lam_subst] at hw hb
  have he := hw.trans (TypedStep.lamApps hE hΓ hb).1
  rw [Expr.subst_subst, Subst.liftN_comp_append, Subst.comp_id] at he
  exact he

variable {b : IndArgs ζ ℓ n ι} {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {T : Expr ζ ℓ n}

theorem TypedStep.projCtor
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get b.head).block.IsStructure E s c)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero) (f : Fin (ι.ctors s c).nfields)
    (ht : E[Γ] ⊢ h.projTerm b f (.ctor b.head s c ls ps as fs rs) : T) :
    Relation.TransGen (TypedStep E Γ T) (h.projTerm b f (.ctor b.head s c ls ps as fs rs)) (fs f) := by
  rw [h.projTerm_eq_recr] at ht ⊢
  have hs := TypedStep.iotaLam hE hΓ hz (h.projectionCases_self b _ _ _) ht
  simp [CtorSig.caseOrdinary, CtorSig.caseSubst, Expr.boundVars, Expr.subst] at hs
  exact hs

theorem TypedStep.projRecursiveCtor
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get b.head).block.IsStructure E s c)
    (hz : (E.get b.head).block.level{b.levels} ≠ .zero) (j : Fin (ι.ctors s c).nrecFields)
    (ht : E[Γ] ⊢ h.projRecursive b j (.ctor b.head s c ls ps as fs rs) : T) :
    Relation.TransGen (TypedStep E Γ T) (h.projRecursive b j (.ctor b.head s c ls ps as fs rs)) (rs j) := by
  rw [Inductive.IsStructure.projRecursive] at ht ⊢
  have hs := TypedStep.iotaLam hE hΓ hz (h.projectionCases_self b _ _ _) ht
  rw [CtorSig.caseRecursive, Expr.subst, CtorSig.caseSubst, Fin.append_right, Fin.interleave_left] at hs
  exact hs

end Metalean.Normalisation
