/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure.Projection
public import Metalean.Typing.Inductive.PosField

@[expose] public section

namespace Metalean.Projectible

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  (h : Projectible ι s c)

theorem indices_eq {α : Sort _} (g : Fin (ι.nindices s) → α) : g = h.indices :=
  funext h.no_indices.elim

theorem indType :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ] ⊢ a.ind s h.indices : .sort (E.get a.head).block.level{a.levels} :=
  fun hp ha => .indDF rfl rfl hp ha h.no_indices.elim

theorem varMajor :
    (∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    E[Γ.snoc (a.ind s h.indices)] ⊢ .var (Fin.last n) :
      (a.subst Subst.wk).ind s h.indices := by
  intro hp ha
  have hv : E[Γ.snoc (a.ind s h.indices)] ⊢ .var (Fin.last n) : (a.ind s h.indices).wk := by
    rw [← Γ.get_last]
    exact .var (by simpa [Expr.wk] using (h.indType hp ha).wk (a.ind s h.indices))
  rw [← Expr.subst_wk, IndArgs.ind_subst, h.indices_eq (Subst.comp h.indices Subst.wk)] at hv
  exact hv

end Metalean.Projectible
