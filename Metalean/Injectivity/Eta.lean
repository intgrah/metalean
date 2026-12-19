/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Projection
public import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

open Inductive OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}

theorem Judgment.etaStruct
    (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : (E.get b.head).block.IsStructure E s c)
    {maj : Expr ζ ℓ m} {is : Subst ζ ℓ (ι.nindices s) m}
    (hp : ∀ p, Judgment E Δ Γ (b.params p) (b.params p)
      ((E.get b.head).block.paramType b.levels b.params p))
    (ha : ∀ i, Judgment E Δ (Γ ++ (E.get b.head).block.inputTele b.levels b.params i)
      (b.inputs i) (b.inputs i) (.sort ((E.get b.head).block.inputLevels i){b.levels}))
    (hm : Judgment E Δ Γ maj maj (b.ind s is))
    (hr : E[Γ] ⊢ h.rebuildTerm b maj : b.ind s is) :
    Judgment E Δ Γ (h.rebuildTerm b maj) maj (b.ind s is) := by
  apply Judgment.ofRight (Defeq.etaStruct h (fun p => (hp p).eq) (fun i => (ha i).eq) hm.eq hr) hm
  intro σ ρ w
  rw [h.indices_eq is] at hm
  let B := b.subst σ
  let a := indArgsName E Δ B
  let x := eval E Δ maj σ ρ
  let y := (unpack x).components
  have hx := hm.fixed w
  rw [Projectible.rebuildTerm, IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate]
  by_cases hl : (E.get b.head).block.level{b.levels}.rel
  · have ⟨he, _, _⟩ := j.projection_arguments hE h.toProjection hl w hp ha
      (h.toProjectible.name_major w hm.eq) hx
    have ⟨hn, hk⟩ := projection_names hE h.toProjection w hm.eq
    have ev (f : Fin (ι.ctors s c).nfields) : eval E Δ (.proj f.val maj) σ ρ = field y f := by
      rw [eval_proj]
      exact projectionValue_of_components he (.inl f)
    have er (j : Fin (ι.ctors s c).nrecFields) :
        eval E Δ (.proj ((ι.ctors s c).nfields + j.val) maj) σ ρ = recField y j := by
      rw [eval_proj]
      exact projectionValue_of_components he (.inr j)
    have hl' : (E.get B.head).block.level{B.levels}.rel := hl
    have hnη : ¬ ((E.get B.head).block.Projection E s c ∧ ¬(E.get B.head).block.IsStructure E s c) :=
      fun hh => hh.2 h
    have hy : y = x := by
      rw [eval_eq E Δ (b.ind s h.indices), IndArgs.ind, evaluate] at hx
      dsimp only at hx
      rw [project_record (b := B) h.toProjection hl', withFields, ite_eq_right hnη] at hx
      have hy := congrArg (fun v => (unpack v).components) hx
      rw [unpack_pack] at hy
      exact hy.symm.trans hx
    simp only [h.projType_subst, Expr.subst] at hn
    simp only [h.projRecursiveType_subst, Expr.subst] at hk
    rw [constructorValue, ite_eq_left hl', withFields, ite_eq_right hnη]
    exact (congr(pack (Layer.ctor a s c $(funext hn) $(funext hk) $(funext ev) $(funext er)))).trans
      (he.trans hy)
  · have hl' : ¬ (E.get B.head).block.level{B.levels}.rel := hl
    have hl'' : ¬ (E.get a.head).block.level{a.levels}.rel := hl
    rw [eval_eq E Δ (b.ind s h.indices), IndArgs.ind, evaluate] at hx
    rw [project_unfold, next, inductiveCode, unpack_pack, reflect, ite_eq_right hl''] at hx
    rw [constructorValue, ite_eq_right hl']
    exact hx

end Metalean
