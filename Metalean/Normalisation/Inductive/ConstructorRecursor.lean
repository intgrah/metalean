/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Case
public import Metalean.Normalisation.Inductive.CaseApplication
public import Metalean.Normalisation.Inductive.NeutralRecursor
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps qs : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
  {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem Computable.recrCtor (hE : EnvWF E)
    (w : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
      (Inductive.recrSubst ps ms cs is (.ctor η s c ls qs fs rs)))
    (hq : ∀ p, E[Γ] ⊢ ps p ≡ qs p : (E.get η).block.paramType ls ps p)
    (hl : (E.get η).block.LargeElim) (hz : (E.get η).block.level{ls} ≠ .zero)
    (ht : DataType E Γ ((E.get η).block.caseFnType η ls ps ms s c))
    (hf : ∀ f, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ fs f : C.ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ rs r : C.recursiveFieldExpr η ls ps fs r)
    (hih : ∀ r, let D := (E.get η).block
      let C := D.ctors s c
      E[Γ] ⊩ D.iotaIHs η ls u ps ms cs s c fs rs r : C.ihTypeWith ls ms ps fs rs r) :
    let a := Expr.ctor η s c ls qs fs rs
    E[Γ] ⊩ .recr η s ls u ps ms cs is a : Inductive.motiveResult (ms s) is a := by
  have hΓ := w.target
  have hI := (hE.entryWF η).block
  have ⟨hp, hm, hc, _, ha⟩ := w.recrArgs
  have hb := Computable.iotaRhs (u := u) (cs := cs) hE hΓ ht (hc s c) hf hr hih
  have hf := fun f => (hf f).typed
  have hr := fun r => (hr r).typed
  have eq := Defeq.ctor_congr (s := s) (c := c) hI hq hf hr
  have et := Defeq.uniqTy hE hΓ ha.typed eq.right
  have ⟨_, _, ei⟩ := et.ind_inj hE hΓ
  have he := iota hΓ hI hl (fun p => (hp p).typed) (fun t => (hm t).typed)
    (fun t j => (hc t j).typed) hf hr ei (et.symm.conv eq.symm)
  exact (hb.conv hE hΓ (w.recrResult hE) he.right).expand (.iota hz) he

end Metalean.Normalisation
