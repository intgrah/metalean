/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Prefix

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n m : Nat}
  {pre : E₀.as ⟶ E.as} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {a : Expr ζ ℓ n}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}

theorem Computable.recursiveApps {p k : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ps : Fin ι.nparams → Expr ζ ℓ p} {is : Fin (ι.nindices s) → Expr ζ ℓ (p + k)}
    {τ : Subst ζ ℓ p n} {xs : Fin k → Expr ζ ℓ n}
    (hE : EnvWF E) (hz : (E.get η).block.level{ls} ≠ .zero)
    (w : ComputableSubst E (Θ ++ Ξ) Γ (Fin.append τ xs))
    (hf : E[Γ] ⊩ a : (Ξ.pi (.ind η s ls (fun p => (ps p).wkN k) is)).subst τ) :
    E[Γ] ⊩ a.apps xs :
      .ind η s ls (fun p => (ps p).subst τ) (fun i => (is i).subst (Fin.append τ xs)) := by
  simpa using ((hf.piIndData hz).apps hE w.target w.entry).2 hf

theorem Computable.recursive (hE : EnvWF E) (r : Fin (ι.ctors s c).nrecFields)
    {xs : Fin ((ι.ctors s c).recursiveArity r) → Expr ζ ℓ m}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hσ : Embedding E Γ Δ σ)
    (hr : E[Γ] ⊩ a : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r)
    (w : ComputableSubst E
      (((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls} ++
        (((E.get η).block.ctors s c).recursive r).tele{ls}) Δ
      (Fin.append (Subst.comp (Fin.append ps fs) σ) xs)) :
    let R := ((E.get η).block.ctors s c).recursive r
    let t := (ι.ctors s c).recursiveTarget r
    E[Δ] ⊩ (a.subst σ).apps xs :
      .ind η t ls (fun p => (ps p).subst σ)
        fun i => (R.indices i){ls}.subst (Fin.append (Subst.comp (Fin.append ps fs) σ) xs) := by
  rw [Subst.append_comp] at w ⊢
  have hr := hr.map hσ
  rw [Ctor.recursiveFieldExpr_subst, Ctor.recursiveFieldExpr_pi] at hr
  simpa using Computable.recursiveApps (ps := fun p => .var (p.castAdd (ι.ctors s c).nfields)) hE hz w hr

theorem Earlier.recursiveIndices (he : Earlier ℓ pre) (h₀ : EnvWF E₀) (η : Head ζ₀ (.inductive ι))
    (r : Fin (ι.ctors s c).nrecFields)
    {xs : Fin ((ι.ctors s c).recursiveArity r) → Expr ζ ℓ m}
    (w : let D := (E.get (η.map pre.sigs)).block
      let C := D.ctors s c
      ComputableSubst E ((D.params ++ C.ordinaryTele){ls} ++ (C.recursive r).tele{ls}) Δ
        (Fin.append (Subst.comp (Fin.append ps fs) σ) xs))
    (i : Fin (ι.nindices ((ι.ctors s c).recursiveTarget r))) :
    let D := (E.get (η.map pre.sigs)).block
    let R := (D.ctors s c).recursive r
    let t := (ι.ctors s c).recursiveTarget r
    let js := fun j => (R.indices j){ls}.subst (Fin.append (Subst.comp (Fin.append ps fs) σ) xs)
    E[Δ] ⊩ js i : D.indexType ls t (fun p => (ps p).subst σ) js i := by
  have hj := (he.recursiveSpec h₀ η ls s c r).2 i
  rw [Subst.append_comp] at w ⊢
  simpa using! hj.subst w

end Metalean.Normalisation
