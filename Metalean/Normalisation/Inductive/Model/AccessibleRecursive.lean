/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Case
import Metalean.Normalisation.Inductive.Model.FunctionSpine

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {a : Expr ζ ℓ n}

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {c : Fin (ι.nctors s)} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}

theorem Computable.of_recursive (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hz : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero)
    (hform : IndFormation E ℓ (η.map pre.sigs))
    (wf : ComputableSubst E ((E.get (η.map pre.sigs)).block.params ++
      ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryTele){ls} Γ
      (Fin.append ps fs))
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (r : Fin (ι.ctors s c).nrecFields) :
    let D := (E.get (η.map pre.sigs)).block
    let C := D.ctors s c
    let W := FieldDomains.ofParams E Γ D ls ps
    E[Γ] ⊢ a : C.recursiveFieldExpr (η.map pre.sigs) ls ps fs r →
    (∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      {p : Nat} {Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)},
      Initial Ξ (C.recursive r).tele{ls} →
      ∀ xs, W.recursive hσ s c (Subst.comp fs σ) r Ξ xs →
      ∃ t, E[Δ] ⊢ (a.subst σ).apps xs ↠ t) →
    (∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) xs,
      W.recursive hσ s c (Subst.comp fs σ) r (C.recursive r).tele{ls} xs →
      Accessible E (η.map pre.sigs) ls (W.map hσ) (fun p => (ps' p).rename hσ.index)
        ((ι.ctors s c).recursiveTarget r) ((a.subst σ).apps xs)) →
    E[Γ] ⊩ a : C.recursiveFieldExpr (η.map pre.sigs) ls ps fs r := by
  intro D C W ha hh hchild
  have ⟨_, hu, ht⟩ := he.recursiveField (ls := ls) hE h₀ η s c hform r
  rw [Ctor.recursiveFieldExpr_pi] at ha ⊢
  refine Computable.of_appsData hE wf (.intro (hu.not.mpr hz) (ht.subst wf)) ha ?_ ?_
  · intro m Δ σ hσ p Ξ hΞ xs w
    rw [Subst.append_comp] at w
    exact hh hσ hΞ xs w
  intro m Δ σ hσ xs w
  dsimp only
  intro ht ha
  simp only [Expr.subst, Expr.wkN_subst_append, Subst.append_comp, Fin.append_left] at ht ha w ⊢
  have hp' (p) := (hp p).map hσ
  simp only [Inductive.paramType_subst] at hp'
  rw [hform.computable hE hσ.target hz (fun p => by simpa using (wf.ordinaryArgs.1 p).map hσ) hp' ht]
  exact ⟨ha, by simpa [W] using hchild hσ xs w⟩

end Metalean.Normalisation
