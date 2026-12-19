/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Predicate

import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

theorem caseFields (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) :
    let χ := ι.ctors s c
    let C := (E.get F.args.head).block.ctors s c
    let b := F.args.subst ((Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nrecFields)))
    (∀ f, E[Γ ++ F.caseTele E s c] ⊨ χ.caseOrdinary f :
      C.ordinaryFieldExpr b.levels b.params χ.caseOrdinary f) ∧
    (∀ j, E[Γ ++ F.caseTele E s c] ⊨ χ.caseRecursive j :
      C.recursiveFieldExpr b χ.caseOrdinary j) := by
  intro χ C b
  let Ξ := C.ordinaryFieldTele F.args.levels F.args.params
  let Φ := Lifting.tele (F.field E s c)
  rw [Eliminator.caseTele, ← Tele.append_assoc]
  constructor
  · intro f
    have hv := Valid.var (E := E) (Γ := (Γ ++ Ξ) ++ Φ) ((f.natAdd n).castAdd (2 * χ.nrecFields))
    rw [Ctx.get_append, Ctor.ordinaryFieldTele_get, Expr.wkN_eq_subst, Ctor.ordinaryFieldExpr_subst] at hv
    simpa [b, IndArgs.subst, Subst.comp_assoc] using! hv
  · intro j
    have hv := Valid.var (E := E) (Γ := (Γ ++ Ξ) ++ Φ)
      ((⟨2 * j.val, by omega⟩ : Fin (2 * χ.nrecFields)).natAdd (n + χ.nfields))
    rw [Lifting.get_field _ j] at hv
    simpa [Lifting.subst, Eliminator.field_type] using! hv

theorem ValidMotives.caseFnType (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidMotives E Γ F)
    (hq : ∀ j, ValidChoice E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.recField E s c j) (F.choices s c j)) :
    ∃ u, (u = Level.zero ↔ F.level = .zero) ∧ E[Γ] ⊨ F.caseFnType E s c : .sort u := by
  let I := (E.get F.args.head).block
  let χ := ι.ctors s c
  let Ξ := (I.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Φ := Lifting.tele (F.field E s c)
  let σ₁ : Subst ζ ℓ n (n + χ.nfields) := Subst.wkN χ.nfields
  let σ₂ : Subst ζ ℓ (n + χ.nfields) (n + χ.nfields + 2 * χ.nrecFields) := Subst.wkN (2 * χ.nrecFields)
  let G := (F.subst σ₁).subst σ₂
  let fs : Subst ζ ℓ χ.nfields (n + χ.nfields + 2 * χ.nrecFields) := χ.caseOrdinary
  have hΞ : E[Γ ++ Ξ] ⊨ ok := h.args.ordinaryCtx hΓ s c
  have hF : ValidMotives E (Γ ++ Ξ) (F.subst σ₁) := h.substitution .wkN
  have hcase : E[Γ ++ F.caseTele E s c] ⊨ ok := by
    rw [Eliminator.caseTele, ← Tele.append_assoc]
    exact ValidPredicate.tele hΞ (fun j => (hq j).predicate hE hF)
  have hG : ValidMotives E (Γ ++ F.caseTele E s c) G := by
    rw [Eliminator.caseTele, ← Tele.append_assoc]
    exact hF.substitution .wkN
  have ⟨hf, hr⟩ := caseFields (Γ := Γ) (E := E) (F := F) s c
  simp only [← IndArgs.subst_subst] at hf hr
  have hx := Valid.ctor hE hG.args.block hG.args.params hG.args.inputs hf hr
  have hi (i : Fin (ι.nindices s)) :
      E[Γ ++ F.caseTele E s c] ⊨ G.targetIndices E s c fs i :
        I.indexType G.args.levels s G.args.params (G.targetIndices E s c fs) i := by
    constructor
    intro m Δ σ w
    simp only [Eliminator.targetIndices, Inductive.indexType_subst, Ctor.targetIndex_subst]
    exact hG.args.block.target w.target
      (fun p => by
        have ht := (hG.args.params p).subst w
        rw [Inductive.paramType_subst] at ht
        exact ht)
      (fun f => by
        have ht := (hf f).subst w
        rw [Ctor.ordinaryFieldExpr_subst] at ht
        exact ht) i
  have hbody : E[Γ ++ F.caseTele E s c] ⊨ F.caseType E s c : .sort F.level := by
    rw [Eliminator.caseType]
    dsimp only
    rw [← Eliminator.subst_subst]
    exact Valid.motiveResult hE (hG.motives s) hi hx
  exact Valid.piTeleLevel hE hcase hbody

end Metalean.Normalisation
