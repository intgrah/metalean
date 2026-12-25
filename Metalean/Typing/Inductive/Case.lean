/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Lifting
public import Metalean.Typing.Inductive.Motive
public import Metalean.Typing.Inductive.PosField

import Metalean.Syntax.Inductive.Iota.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {F₁ F₂ : Eliminator ζ ℓ n ι}

theorem Lifting.get_field (as : Fin k → Lifting ζ ℓ n) (j : Fin k) :
    (Γ ++ tele as).get (Fin.natAdd n (⟨2 * j.val, by omega⟩ : Fin (2 * k))) =
      ((as j).subst (Subst.wkN (2 * k))).type := by
  rw [Ctx.get_append_right, tele_proj_field]
  simp [subst]
  rfl

private theorem targetIndices_congr {a₁ a₂ : IndArgs ζ ℓ n ι}
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} (hE : E ⊢ ok)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ f, E[Γ] ⊢ fs f : ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr
      a₁.levels a₁.params fs f) →
    ∀ i, E[Γ] ⊢ ((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs i ≡
      ((E.get a₂.head).block.ctors s c).targetIndex a₂.levels a₂.params fs i :
      (E.get a₁.head).block.indexType a₁.levels s a₁.params
        (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fs) i := by
  intro hp hf i
  have hB := (hE.entryWF a₁.head).block
  rw [← hη, ← hl]
  exact (hB.ctors s c).targetIndex_congr hB.params i hp hf

theorem Eliminator.caseFields (hE : E ⊢ ok)
    (hΓ : E[Γ ++ F₁.caseTele E s c] ⊢ Subst.id ⊣ Γ ++ F₁.caseTele E s c)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) :
    letI χ := ι.ctors s c
    letI C := (E.get F₁.args.head).block.ctors s c
    letI b := F₁.args.subst ((Subst.wkN χ.nfields).comp (Subst.wkN (2 * χ.nposFields)))
    (∀ f, E[Γ ++ F₁.caseTele E s c] ⊢ χ.caseOrdinary f :
      C.ordinaryFieldExpr b.levels b.params χ.caseOrdinary f) ∧
    (∀ j, E[Γ ++ F₁.caseTele E s c] ⊢ χ.casePositive j :
      C.positiveFieldExpr b χ.caseOrdinary j) := by
  let χ := ι.ctors s c
  let C := (E.get F₁.args.head).block.ctors s c
  let Δ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let Θ := Lifting.tele (F₁.field E s c)
  let σ₁ : Subst ζ ℓ n (n + χ.nfields) := Subst.wkN χ.nfields
  let σ₂ : Subst ζ ℓ (n + χ.nfields) (n + χ.nfields + 2 * χ.nposFields) :=
    Subst.wkN (2 * χ.nposFields)
  let G₁ := (F₁.subst σ₁).subst σ₂
  have hw : E[(Γ ++ Δ) ++ Θ] ⊢ Subst.id ⊣ (Γ ++ Δ) ++ Θ := by
    simpa [Eliminator.caseTele, Δ, Θ, C, Tele.append_assoc] using hΓ
  have hs : (χ.caseOrdinary : Subst ζ ℓ χ.nfields (n + χ.nfields + 2 * χ.nposFields)) =
      Subst.comp (Expr.boundVars n χ.nfields 0) σ₂ := by
    funext f
    rfl
  have hf f : E[(Γ ++ Δ) ++ Θ] ⊢ χ.caseOrdinary f :
      C.ordinaryFieldExpr G₁.args.levels G₁.args.params χ.caseOrdinary f := by
    have hd := (((hE.entryWF F₁.args.head).block.ctors s c).boundOrdinary f hp).wkN (Δ := Θ)
    rw [Expr.wkN_eq_subst, Expr.wkN_eq_subst, Ctor.fieldType_subst] at hd
    rw [hs]
    exact hd
  have hr j : E[(Γ ++ Δ) ++ Θ] ⊢ χ.casePositive j :
      C.positiveFieldExpr G₁.args χ.caseOrdinary j := by
    have hx := hw.var (Fin.natAdd (n + χ.nfields) (⟨2 * j.val, by omega⟩ : Fin (2 * χ.nposFields)))
    change E[(Γ ++ Δ) ++ Θ] ⊢ χ.casePositive j :
      ((Γ ++ Δ) ++ Lifting.tele (F₁.field E s c)).get _ at hx
    rw [Lifting.get_field, Lifting.subst_type, Eliminator.field_type,
      Ctor.positiveFieldExpr_subst] at hx
    change E[(Γ ++ Δ) ++ Θ] ⊢ χ.casePositive j :
      C.positiveFieldExpr G₁.args χ.caseOrdinary j
    rw [hs]
    exact hx
  rw [caseTele, ← Tele.append_assoc, ← IndArgs.subst_subst]
  exact ⟨hf, hr⟩

theorem InductiveWF.caseTele_congr {us : Fin (ι.ctors s c).nposFields → Level ℓ}
    (hB : InductiveWF E (E.get F₁.args.head).block)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels) :
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ j, PredicateEq E (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele
      F₁.args.levels F₁.args.params) (us j) (F₁.field E s c j) (F₂.field E s c j)) →
    E[Γ] ⊢ F₁.caseTele E s c ≡ (F₂.caseTele E s c) ctx := by
  intro hp hf
  have hΔ := (hB.ctors s c).ordinaryTele F₁.args.levels
  have he := hΔ.substN_congr (hB.paramClosedWF _) (Inductive.paramSubstEq hp)
  rw [Eliminator.caseTele, Eliminator.caseTele, ← hη, ← hl]
  exact he.append (Lifting.tele_congr hf)

theorem Eliminator.caseType_congr (hE : E ⊢ ok) (hΓ : E[Γ ++ F₁.caseTele E s c] ⊢ ok)
    (hargs : E[Γ] ⊢ F₁.args ≡ F₂.args args) :
    E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E →
    E[Γ ++ F₁.caseTele E s c] ⊢ F₁.caseType E s c ≡ F₂.caseType E s c : .sort F₁.level := by
  intro hm
  let χ := ι.ctors s c
  let C := (E.get F₁.args.head).block.ctors s c
  let Δ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let Θ := Lifting.tele (F₁.field E s c)
  let σ₁ : Subst ζ ℓ n (n + χ.nfields) := Subst.wkN χ.nfields
  let σ₂ : Subst ζ ℓ (n + χ.nfields) (n + χ.nfields + 2 * χ.nposFields) :=
    Subst.wkN (2 * χ.nposFields)
  let G₁ := (F₁.subst σ₁).subst σ₂
  let G₂ := (F₂.subst σ₁).subst σ₂
  have hw : E[(Γ ++ Δ) ++ Θ] ⊢ ok := by
    simpa [Eliminator.caseTele, Δ, Θ, C, Tele.append_assoc] using hΓ
  have hargs' := (hargs.wkN Δ).wkN Θ
  have hfields := Eliminator.caseFields hE (.id hΓ) fun p => (hargs.params p).left
  rw [Eliminator.caseTele, ← Tele.append_assoc, ← IndArgs.subst_subst] at hfields
  have ⟨hf, hr⟩ := hfields
  have hi := targetIndices_congr (a₂ := G₂.args) hE hargs.head hargs.levels hargs'.params hf
  have hc := Defeq.ctor_congr hE (.id hw) hargs' hf hr
  have hm' : E[(Γ ++ Δ) ++ Θ] ⊢ G₁.motive s ≡ G₂.motive s : G₁.motiveType s E := by
    have hd := (hm.wkN (Δ := Δ)).wkN (Δ := Θ)
    rw [Eliminator.motiveType_wkN, Eliminator.motiveType_wkN] at hd
    simp only [Expr.wkN_eq_subst] at hd
    exact hd
  have h := Inductive.motiveResult_congr hm' hi hc
  rw [Eliminator.caseTele, ← Tele.append_assoc]
  change E[(Γ ++ Δ) ++ Θ] ⊢ (F₁.subst (σ₁.comp σ₂)).iotaType E s c χ.caseOrdinary χ.casePositive ≡
    (F₂.subst (σ₁.comp σ₂)).iotaType E s c χ.caseOrdinary χ.casePositive : .sort G₁.level
  rw [← Eliminator.subst_subst, ← Eliminator.subst_subst]
  exact h

end Metalean
