/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Record
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {pre : E₀.as ⟶ E.as}
  {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {a : Expr ζ ℓ n}

theorem Accessible.recordAt (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι))
    (hr : (E.get (η.map pre.sigs)).block.IsStructure s c)
    (hΓ : E[Γ] ⊢ ok) (hz : (E.get (η.map pre.sigs)).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊩ ps p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (hp' : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
    (ha : Accessible E (η.map pre.sigs) ls
      (FieldDomains.ofParams E Γ (E.get (η.map pre.sigs)).block ls ps) ps' s a) :
    ∃ b, E[Γ] ⊢ a ↠ b ∧ ∀ f, E[Γ] ⊩ hr.projTerm (η.map pre.sigs) ls ps f b :
      hr.projType (η.map pre.sigs) ls ps f b := by
  cases ha with
  | @ctor _ _ _ _ _ c' _ qs fs rs _ _ ht hq _ _ hf =>
    obtain rfl := hr.ctor_unique c'
    obtain rfl := hr.recursive_eq rs
    have hf := hf (.id hΓ)
    simp only [FieldDomains.ofParams, Subst.comp_id, ← Ctx.instL_append] at hf
    exact ⟨_, ht, he.projections h₀ η hr hΓ hp fun f =>
      .projCtor hE hΓ hr hz (fun p => (hp' p).defeq hE hΓ (hq p)) hf.ordinaryArgs.2 f⟩
  | neutral hh ht hn => exact ⟨_, hh, he.reflectRecord h₀ η hr hz hΓ hp hE hp' ht hn⟩

theorem Earlier.formation (hE : EnvWF E)
    (h₀ : EnvWF E₀) (he : Earlier ℓ pre) (η : Head ζ₀ (.inductive ι)) :
    IndFormation E ℓ (η.map pre.sigs) where
  form := by
    intro n Γ s ls ps is ps' is' D hΓ hz hp hp' ht
    have w := ComputableSubst.ofParams D hΓ hp
    have hD := (hE.entryWF (η.map pre.sigs)).block
    refine .intro ht (.ind hz hp' ?_ ?_ ?_)
    · intro m Δ σ hσ t c
      have hd := he.fields h₀ η ls t c
      rw [Ctx.instL_append] at hd
      exact hd.domains hE ((hD.ctors t c).ordinaryBound hz) (w.map hσ)
    · intro m Δ σ hσ t c fs hf r p Ξ hΞ
      simp only [FieldDomains.ofParams, ← Ctx.instL_append] at hf
      exact (hΞ.valid (he.recursiveSpec h₀ η ls t c r).1).domains hE
        (hΞ.typed ((hD.ctors t c).recursiveBound hz r)) hf
    intro c hr
    obtain rfl := hr.indices_eq is
    constructor
    intro m Δ σ hσ a ha
    have hp := fun p => (hp p).map hσ
    have hp' := fun p => (hp' p).map hσ
    simp only [Expr.subst, Inductive.paramType_subst,
      hr.indices_eq (fun i => Expr.subst σ (hr.indices i))] at hp hp' ha ⊢
    have ht := normal_ind (is := hr.indices) (is' := hr.indices) hp' hr.no_indices.elim
    have ha' := ha.rel
    rw [FieldDomains.ofParams_map] at ha'
    have ⟨_, hh, hd⟩ := ha'.recordAt hE h₀ he η hr hσ.target hz hp hp'
    choose fs' hf using fun f => (hd f).reify hE hσ.target
    exact ⟨_, .etaStructHead hE hσ.target hz ht.typed (.refl .ind) ha.typed hh hp' hf⟩

end Metalean.Normalisation
