/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Section

import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}

theorem InputSections.of_valid (w : ComputableSubst E Γ Δ σ) (hF : ValidMotives E Γ F)
    (hs : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊨ F.sections i : F.predicates i) :
    InputSections E Δ (F.subst σ) := by
  constructor
  intro i k Θ τ hτ xs hx
  let Ξ := (E.get F.args.head).block.inputTele F.args.levels F.args.params i
  let ρ : Subst ζ ℓ (n + ι.arity i) k := Fin.append (σ.comp τ) xs
  have hw : ComputableSubst E (Γ ++ Ξ) Θ ρ :=
    (w.map hτ).extendFamily (Δ := Ξ) (xs := xs) fun j => by
      rw [show Ξ = (E.get F.args.head).block.inputTele F.args.levels F.args.params i from rfl,
        Inductive.inputTele_entry_subst]
      simpa [Eliminator.subst, IndArgs.subst, Subst.comp_assoc] using hx j
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact .computed fun x hx => by
    have h := hw.snoc (A := F.args.inputs i) hx
    simpa [Lifting.subst, inputLifting, Expr.inst_subst_lift] using
      And.intro ((hF.predicates i).subst h) ((hs i).subst h)

theorem ValidEliminator.sectionAt (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hs : InputSections E Δ (F.subst σ))
    (hi : ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType
      F.args.levels s (F.args.params.comp σ) is i) :
    Section E Δ (.ofEliminator (F.subst σ) s is) :=
  .eliminate hΓ h w hi hs.input

theorem ValidEliminator.field (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hs : InputSections E Δ (F.subst σ))
    {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
    (wf : ComputableSubst E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      Δ (Fin.append σ fs)) (j : Fin (ι.ctors s c).nrecFields) :
    Section E Δ (((F.subst σ).field E s c j).subst (Fin.append Subst.id fs)) := by
  let Ξ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  have .intro hF _ _ hq := h
  have hΞ : E[Γ ++ Ξ] ⊨ ok := hF.args.ordinaryCtx hΓ s c
  have he : EliminatorSections E Δ (F.subst σ) := by
    constructor
    intro k Θ τ hτ t is hi
    rw [Eliminator.subst_subst]
    exact h.sectionAt hΓ (w.map hτ) (by simpa using hs.map hτ) (fun i => by
      simpa [Eliminator.subst, IndArgs.subst, Subst.comp_assoc] using hi i)
  rw [← Eliminator.field_subst, Lifting.subst_subst, Subst.liftN_comp_append, Subst.comp_id]
  exact (hq s c j).sectionAt hE hΞ (hF.substitution .wkN) wf
    (by simpa using hs) (by simpa using he)

end Metalean.Normalisation
