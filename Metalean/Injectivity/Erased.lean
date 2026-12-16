/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Case

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}

theorem erased_fields (hE : EnvWF E) (h : (E.get η).block.Subsingleton)
    (hz : (E.get η).block.level{ls} = .zero)
    {qs : Fin ι.nparams → Expr ζ ℓ m} {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
    {us : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}
    (ha : E[Γ] ⊢ .ctor η s c ls ps fs gs : .ind η s ls ps
      (((E.get η).block.ctors s c).targetIndex ls ps fs))
    (hb : E[Γ] ⊢ .ctor η s c ls qs ts us : .ind η s ls qs
      (((E.get η).block.ctors s c).targetIndex ls qs ts))
    (eq : indName E Γ η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) =
      indName E Γ η s ls qs (((E.get η).block.ctors s c).targetIndex ls qs ts)) :
    (∀ i, E[Γ] ⊢ fs i ≡ ts i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i) ∧
    ∀ i, E[Γ] ⊢ gs i ≡ us i : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i := by
  have ⟨hp, hf, _⟩ := ha.ctor_typed hE
  have ⟨hq, ht, _⟩ := hb.ctor_typed hE
  have k := hE.entryWF η
  have ⟨_, p, _⟩ := indName_inj hE (k.ctorType s c hp hf) (k.ctorType s c hq ht) eq
  refine ⟨fun i => ?_, fun i => False.elim (by simpa [h.no_recursive] using i.isLt)⟩
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have a := (k.block.ctors s c).fieldType i (previous := fun j => fs (j.castLE i.isLt.le))
      hp fun j => hf (j.castLE i.isLt.le)
    have b := (k.block.ctors s c).ordinaryFieldExpr_congr k.block.params i p ih
    rw [h.field_zero hz i] at a
    exact .proofIrrel a (hf i) (.defeqDF b.symm (ht i))

variable {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem erased_values (j : Block E Δ (E.get η).block) (h : (E.get η).block.Subsingleton)
    (hz : (E.get η).block.level{ls} = .zero)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ i, Judgment E Δ Γ (ps i) (ps i) ((E.get η).block.paramType ls ps i))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)) :
    (fun i => eval E Δ (fs i) σ ρ) = ⊥ := by
  funext i
  apply (hf i).erased w
  have ⟨hw, q⟩ := j.ordinary ls i
  let ψ := Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le)
  have v := w.comp (ψ := ψ) hw.wf (Ctor.forall_ordinarySubst i.isLt.le hp
    fun k => hf (k.castLE i.isLt.le))
  have d := q.fixed v
  rw [h.field_zero hz i, eval_eq E Δ (.sort ..), evaluate, project_unfold] at d
  simp [next, reflect] at d
  rw [Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst]
  exact d

end Metalean
