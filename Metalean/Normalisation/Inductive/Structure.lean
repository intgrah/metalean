/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Constructor
public import Metalean.Normalisation.Reflection
import Metalean.Normalisation.Inductive.Transport
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure
import Metalean.Typing.Telescope

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {fs' : Fin (ι.ctors s c).nfields → Form E ℓ n .normal}
  {a a₀ A C : Expr ζ ℓ n} {z : Form E ℓ n .neutral}

theorem Neutral.projection (h : (E.get η).block.IsStructure s c)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (f : Fin (ι.ctors s c).nfields)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (ht : E[Γ] ⊢ A ≡ .ind η s ls ps h.indices typ)
    (ha : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ h.projTerm η ls ps f a ⇓ₙₑ .proj η h ls ps' f z : h.projType η ls ps f a := by
  have hd := h.projTerm_hasType (hE.entryWF η).block f hΓ
    (fun p => (hp p).typed) (ht.conv (ha.typed hE hΓ))
  rw [h.projTerm_eq_recr]
  exact .proj h hz hp ha ht hd.regular (h.projTerm_eq_recr ..).symm

private structure TypedStep (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A a b : Expr ζ ℓ n) : Prop where
  step : E[Γ] ⊢ a ↝ b
  defeq : E[Γ] ⊢ a ≡ b : A

private theorem TypedStep.lamApps {k : Nat} {Δ : Ctx ζ ℓ n (n + k)}
    {e t : Expr ζ ℓ (n + k)} {xs : Fin k → Expr ζ ℓ n} {P : Level ℓ → Prop}
    (hΓ : E[Γ] ⊢ ok) (hΔ : TeleWF E P Γ Δ)
    (hxs : ∀ p, E[Γ] ⊢ xs p :
      (Δ.entry (by omega) (by omega)).subst
        (Fin.append Subst.id fun q => xs (q.castLE p.isLt.le)))
    (he : E[Γ ++ Δ] ⊢ e : t) :
    Relation.ReflTransGen (TypedStep E Γ (t.subst (Fin.append Subst.id xs)))
      ((Δ.lam e).apps xs) (e.subst (Fin.append Subst.id xs)) := by
  induction Δ using Tele.addInduction with
  | nil => simpa using Relation.ReflTransGen.refl (r := TypedStep E Γ t) (a := e)
  | snoc k Δ A ih =>
    have .snoc hΔ ⟨u, _, hA⟩ := hΔ
    have ⟨_, ht⟩ := he.regular
    let ys := fun i : Fin k => xs i.castSucc
    have hy (p : Fin k) : E[Γ] ⊢ ys p :
        (Ctx.entry (p := n + p.val) Δ (by omega) (by omega)).subst
          (Fin.append Subst.id fun q => ys (q.castLE p.isLt.le)) := by
      simpa [ys] using hxs p.castSucc
    have hx := hxs (Fin.last k)
    simp at hx
    have hs := ih hΔ hy (.lamDF hA ht ht he he)
    have hσ := SubstEq.extendFamily (Δ := Δ) (xs₁ := ys) (xs₂ := ys) (SubstWF.id hΓ) hy
    have hb := (he.substitution (hσ.lift ⟨u, hA⟩)).beta_inst hx
    rw [Expr.subst, Expr.subst] at hs
    have hp := hs.lift (p := TypedStep E Γ ((t.subst (Subst.lift (Fin.append Subst.id ys))).inst
      (xs (Fin.last k)))) (fun g => Expr.app g (xs (Fin.last k)))
      (fun _ _ h => ⟨.app h.step, h.defeq.app hx⟩)
    rw [Expr.apps_last]
    simpa! [ys, Ctx.lam, Expr.inst_subst_lift, Subst.extend, ← Fin.append_snoc,
      ← Fin.init_def] using hp.tail ⟨.beta, hb⟩

private theorem Computable.expandSteps
    (hs : Relation.ReflTransGen (TypedStep E Γ A) a a₀)
    (ha : E[Γ] ⊩ a₀ : A) : E[Γ] ⊩ a : A := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact ha
  | head hs _ ih => exact ih.expand hs.step hs.defeq

theorem Computable.projIotaRhs (hE : EnvWF E)
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (h : (E.get η).block.IsStructure s c)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (f : Fin (ι.ctors s c).nfields) :
    let u := (((E.get η).block.ctors s c).ordinary f).level{ls}
    let ms := h.projectionMotives η ls ps f
    E[Γ] ⊩ (E.get η).block.iotaRhs η ls u ps ms (h.projectionCases η ls ps f ms)
      s c fs h.recursive :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f := by
  have hI := (hE.entryWF η).block
  have hβ := TypedStep.lamApps hΓ ((hI.ctors s c).ordinaryFieldTele (η := η) hp)
    (xs := fs) (fun g => by
      rw [Ctor.ordinaryFieldTele]
      simpa [Ctor.ordinaryFieldExpr, Ctor.fieldType] using (hf g).typed)
    ((hI.ctors s c).boundOrdinary f hp)
  have hr := Fin.eq_zero_of_isEmpty h.no_recursive
  dsimp only
  rw [Inductive.iotaRhs, h.projectionCases_self,
    Expr.apps_eq_self_of_zero hr, Expr.apps_eq_self_of_zero hr]
  apply (hf f).expandSteps
  simpa [Expr.boundVars, Ctor.ordinaryFieldExpr, Ctor.fieldType] using hβ

theorem Computable.projCtor (hE : EnvWF E) {qs : Fin ι.nparams → Expr ζ ℓ n}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (h : (E.get η).block.IsStructure s c)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊢ qs p ≡ ps p : (E.get η).block.paramType ls qs p)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls qs fs f)
    (f : Fin (ι.ctors s c).nfields)
    (ht : E[Γ] ⊩ h.projType η ls qs f (.ctor η s c ls ps fs h.recursive) :
      .sort (((E.get η).block.ctors s c).ordinary f).level{ls}) :
    E[Γ] ⊩ h.projTerm η ls qs f (.ctor η s c ls ps fs h.recursive) :
      h.projType η ls qs f (.ctor η s c ls ps fs h.recursive) := by
  have hI := (hE.entryWF η).block
  have ef := fun g => (hf g).typed
  have hm := (Defeq.ctor_congr (c := c) (recFds₁ := h.recursive) (recFds₂ := h.recursive)
    hI hp ef h.no_recursive.elim).symm
  rw [h.indices_eq (((E.get η).block.ctors s c).targetIndex ls qs fs)] at hm
  have hq := fun p => (hp p).left
  have hd := h.projection_spec hI hΓ hq hm.left f
  have he := iota hΓ hI h.largeElim hq hd.motive
    (cs := h.projectionCases η ls qs f (h.projectionMotives η ls qs f))
    (fun t j => by
      obtain rfl := h.sort_unique t
      obtain rfl := h.ctor_unique j
      exact hd.case) ef h.no_recursive.elim h.no_indices.elim hm
  rw [h.projTerm_eq_recr]
  refine Computable.expand (.iota hz) (.defeqDF hd.result he) ?_
  exact (Computable.projIotaRhs hE hΓ h hq hf f).conv hE hΓ ht (.defeqDF hd.result he.right)

theorem Normalises.etaStructHead {h : (E.get η).block.IsStructure s c}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (ht : E[Γ] ⊢ A : .sort (E.get η).block.level{ls})
    (hA : E[Γ] ⊢ A ↠ .ind η s ls ps h.indices)
    (hn : E[Γ] ⊢ a : A) (ha : E[Γ] ⊢ a ↠ a₀)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊢ h.projTerm η ls ps f a₀ ⇓ fs' f : h.projType η ls ps f a₀) :
    E[Γ] ⊢ a ⇓ .ctor η s c ls ps' fs' h.recursive : A := by
  have et := hA.here hE hΓ ht
  have ea := (ha.here hE hΓ hn).conv (.ofDefEq et.defeq)
  exact .term hz et (.ind (is' := h.indices) hp h.no_indices.elim) ea
    (.eta h hz ea.defeq.right ea.reduct.2 hp hf)

end Metalean.Normalisation
