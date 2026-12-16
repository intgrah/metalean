/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Telescope

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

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
