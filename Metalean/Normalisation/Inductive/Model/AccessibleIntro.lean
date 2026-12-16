/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.RecursiveCase
import Metalean.Normalisation.Inductive.Model.PrefixHead

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem IndFormation.ctor (hE : EnvWF E) (hd : IndFormation E ℓ η)
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (wf : ComputableSubst E ((E.get η).block.params ++
      ((E.get η).block.ctors s c).ordinaryTele){ls} Γ (Fin.append ps fs))
    (hr : ∀ r, E[Γ] ⊩ rs r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs r) :
    Accessible E η ls (FieldDomains.ofParams E Γ (E.get η).block ls ps) ps' s
      (.ctor η s c ls ps fs rs) := by
  have ⟨hp₀, hf⟩ := wf.ordinaryArgs
  choose fs' hf' using fun f => (hf f).reify hE wf.target
  choose rs' hr' using fun r => (hr r).reify hE wf.target
  refine .ctor (.refl .ctor) hp hf' hr' ?_ ?_ ?_
  · intro m Δ σ hσ
    have w := wf.map hσ
    rw [Subst.append_comp, Ctx.instL_append] at w
    exact w
  · intro r m Δ σ hσ p Ξ hΞ xs hx
    have ha := (hr r).map hσ
    rw [Ctor.recursiveFieldExpr_subst, Ctor.recursiveFieldExpr_pi] at ha
    exact ha.prefixHead hE hΞ hx hz
  intro r m Δ σ hσ xs Ξ hx
  have ha := (hr r).recursive hE r hz hσ (xs := xs) (by rw [Subst.append_comp]; exact hx)
  dsimp only at ha
  rw [hd.computable hE hσ.target hz (ps' := fun p => (ps' p).rename hσ.index)
    (fun p => by simpa using (hp₀ p).map hσ) (fun p => by simpa using (hp p).map hσ)
    (ha.dataType fun ht => ht.ind_inv.1.symm ▸ hz)] at ha
  simpa using ha.rel

end Metalean.Normalisation
