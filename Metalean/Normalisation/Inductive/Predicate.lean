/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Choice
public import Metalean.Normalisation.Inductive.Lifting

import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
  {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

theorem ValidMotives.ofEliminator (hE : EnvWF E) (hF : ValidMotives E Γ F)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i) :
    ValidPredicate E Γ (E.get F.args.head).block.level{F.args.levels}
      (.ofEliminator F s is) := by
  let T := F.args.ind s is
  refine ⟨Valid.ind hE hF.args.block hF.args.params hF.args.inputs hi, ?_⟩
  have hw : ValidSubst E Γ (Γ.snoc T) Subst.wk :=
    ValidSubst.wkN (Θ := .snoc .nil T)
  have hi' i : E[Γ.snoc T] ⊨ (is.comp Subst.wk) i :
      (E.get F.args.head).block.indexType F.args.levels s (F.args.subst Subst.wk).params
        (is.comp Subst.wk) i := by
    have hj := (hi i).substitution hw
    rw [Inductive.indexType_subst] at hj
    exact hj
  have hx : E[Γ.snoc T] ⊨ .var (Fin.last n) :
      (F.args.subst Subst.wk).ind s (is.comp Subst.wk) := by
    rw [← IndArgs.ind_subst, Expr.subst_wk]
    simpa [T] using Valid.var (E := E) (Γ := Γ.snoc T) (Fin.last n)
  have hp := Valid.motiveResult hE ((hF.substitution hw).motives s) hi' hx
  rw [show is.comp Subst.wk = (fun i => (is i).wk) from funext fun i => (is i).subst_wk] at hp
  simpa [Lifting.ofEliminator, Eliminator.subst, Expr.subst_wk, T] using hp

theorem ValidChoice.predicate (hE : EnvWF E) (hF : ValidMotives E Γ F)
    (h : ValidChoice E Γ F fd q) :
    ValidPredicate E Γ (fd.level E (E.get F.args.head).block F.args.levels)
      (fd.interpret E F q) := by
  induction h using ValidChoice.rec
    (motive_1 := fun {_} Γ {_} F _ => ValidMotives E Γ F) with
  | intro hm _ _ _ _ => exact hm
  | skip ht =>
    rw [RecField.interpret_skip]
    exact ⟨ht, ht.wk _⟩
  | @pi n Γ ι F d t u b q ht _ ih =>
    have hw : ValidSubst E Γ (Γ.snoc t) Subst.wk :=
      ValidSubst.wkN (Θ := .snoc .nil t)
    exact ValidPredicate.pi hE ht (ih (hF.substitution hw))
  | leaf hi => exact ValidMotives.ofEliminator hE hF hi
  | @input n Γ ι F i xs hx =>
    let Ξ := (E.get F.args.head).block.inputTele F.args.levels F.args.params i
    have hτ : ValidSubst E (Γ ++ Ξ) Γ (Fin.append Subst.id xs) := by
      refine ⟨fun w => ?_⟩
      rw [Subst.append_comp, Subst.id_comp]
      exact w.extendFamily fun j => by simpa [Ξ] using (hx j).subst w
    exact ⟨(hF.args.inputs i).substitution hτ, (hF.predicates i).substitution (hτ.lift _)⟩
  | nested _ _ hi _ ih => exact ValidMotives.ofEliminator hE ih hi

theorem ValidPredicate.tele {as : Fin k → Lifting ζ ℓ n} {us : Fin k → Level ℓ}
    (hΓ : E[Γ] ⊨ ok) (has : ∀ j, ValidPredicate E Γ (us j) (as j)) :
    E[Γ ++ Lifting.tele as] ⊨ ok := by
  induction k with
  | zero => exact hΓ
  | succ k ih =>
    have hw := ValidSubst.wkN (E := E) (Γ := Γ)
      (Θ := Lifting.tele fun i : Fin k => as i.castSucc)
    have ⟨ht, hp⟩ := has (Fin.last k)
    exact .snoc (.snoc (ih fun i => has i.castSucc) ⟨_, ht.substitution hw⟩)
      ⟨_, hp.substitution (hw.lift _)⟩

end Metalean.Normalisation
