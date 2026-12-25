/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota
public import Metalean.Syntax.Inductive.Recursor.Naturality

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
  {ℓ ℓ' n k : Nat} {ι : IndSig}

namespace CtorSig

variable (χ : CtorSig)

@[simp] theorem caseOrdinary_map (pre : ζ₁ ≤ ζ₂) :
    (χ.caseOrdinary (ℓ := ℓ) (n := n)).map pre = χ.caseOrdinary := rfl

@[simp] theorem caseOrdinary_instL (ls : Param ℓ → Level ℓ') :
    (χ.caseOrdinary (ζ := ζ) (ℓ := ℓ) (n := n)){ls} = χ.caseOrdinary := rfl

@[simp] theorem casePositive_map (pre : ζ₁ ≤ ζ₂) :
    (χ.casePositive (ℓ := ℓ) (n := n)).map pre = χ.casePositive := rfl

@[simp] theorem casePositive_instL (ls : Param ℓ → Level ℓ') :
    (χ.casePositive (ζ := ζ) (ℓ := ℓ) (n := n)){ls} = χ.casePositive := rfl

end CtorSig

@[instL_simps] theorem IndArgs.posField_instL (E : Env ζ) (ls : Param ℓ → Level ℓ')
    (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nposFields) :
    (a.posField E s c j).instL ls = a{ls}.posField E s c j := by
  change (a.posField E s c j){ls} = _
  simp [IndArgs.posField]

namespace Lifting

private theorem type_map (pre : ζ₁ ≤ ζ₂) (a : Lifting ζ₁ ℓ n) :
    (a.map pre).type = a.type.map pre := rfl

private theorem predicate_map (pre : ζ₁ ≤ ζ₂) (a : Lifting ζ₁ ℓ n) :
    (a.map pre).predicate = a.predicate.map pre := rfl

private theorem value_map (pre : ζ₁ ≤ ζ₂) (a : Lifting ζ₁ ℓ n) :
    (a.map pre).value = a.value.map pre := rfl

private theorem type_instL (ls : Param ℓ → Level ℓ') (a : Lifting ζ ℓ n) :
    a{ls}.type = a.type{ls} := rfl

private theorem predicate_instL (ls : Param ℓ → Level ℓ') (a : Lifting ζ ℓ n) :
    a{ls}.predicate = a.predicate{ls} := rfl

private theorem value_instL (ls : Param ℓ → Level ℓ') (a : Lifting ζ ℓ n) :
    a{ls}.value = a.value{ls} := rfl

@[simp] theorem tele_map (pre : ζ₁ ≤ ζ₂) (as : Fin k → Lifting ζ₁ ℓ n) :
    (tele as).map pre = tele (fun j => (as j).map pre) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tele, ih, ← type_map, ← predicate_map]

@[simp] theorem tele_instL (ls : Param ℓ → Level ℓ') (as : Fin k → Lifting ζ ℓ n) :
    (tele as){ls} = tele (fun j => (as j){ls}) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tele, ih, ← type_instL, ← predicate_instL]

end Lifting

namespace Eliminator

variable (E : Env ζ) (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
variable (F₁ : Eliminator ζ₁ ℓ n ι) (pre : E₁.Prefix E₂) (ls : Param ℓ → Level ℓ')

@[simp] theorem field_map (j : Fin (ι.ctors s c).nposFields) :
    (F₁.field E₁ s c j).map pre.sigs = (F₁.map pre.sigs).field E₂ s c j := by
  simp [field, PosField.interpret_map pre, IndArgs.posField, Env.get_map pre,
    Inductive.map, Ctor.map]

@[simp] theorem field_instL (j : Fin (ι.ctors s c).nposFields) :
    (F.field E s c j){ls} = F{ls}.field E s c j := by
  simp [field, IndArgs.posField]

variable (fs : Subst ζ ℓ (ι.ctors s c).nfields n) (xs : Subst ζ ℓ (ι.ctors s c).nposFields n)
variable (fs₁ : Subst ζ₁ ℓ (ι.ctors s c).nfields n) (xs₁ : Subst ζ₁ ℓ (ι.ctors s c).nposFields n)

@[simp] theorem targetIndices_map :
    (F₁.targetIndices E₁ s c fs₁).map pre.sigs =
      (F₁.map pre.sigs).targetIndices E₂ s c (fs₁.map pre.sigs) := by
  funext i
  simp [targetIndices, Env.get_map pre, Inductive.map]

@[simp] theorem targetIndices_instL :
    (F.targetIndices E s c fs){ls} = F{ls}.targetIndices E s c fs{ls} := by
  simp [targetIndices]

@[simp] theorem iotaType_map :
    (F₁.iotaType E₁ s c fs₁ xs₁).map pre.sigs =
      (F₁.map pre.sigs).iotaType E₂ s c (fs₁.map pre.sigs) (xs₁.map pre.sigs) := by
  simp only [iotaType, Inductive.motiveResult, map_simps, map_motive, map_args,
    Expr.app.injEq, and_true]
  exact congrArg ((F₁.motive s).map pre.sigs).apps (F₁.targetIndices_map s c pre fs₁)

@[simp, instL_simps] theorem iotaType_instL :
    (F.iotaType E s c fs xs){ls} = F{ls}.iotaType E s c fs{ls} xs{ls} := by
  simp [iotaType, Inductive.motiveResult]

@[simp] theorem iotaLhs_map :
    (F₁.iotaLhs E₁ s c fs₁ xs₁).map pre.sigs =
      (F₁.map pre.sigs).iotaLhs E₂ s c (fs₁.map pre.sigs) (xs₁.map pre.sigs) := by
  simp [iotaLhs, F₁.targetIndices_map s c pre]

@[simp, instL_simps] theorem iotaLhs_instL :
    (F.iotaLhs E s c fs xs){ls} = F{ls}.iotaLhs E s c fs{ls} xs{ls} := by
  simp [iotaLhs]

@[simp] theorem iotaIH_map (j : Fin (ι.ctors s c).nposFields) :
    (F₁.iotaIH E₁ s c fs₁ xs₁ j).map pre.sigs =
      (F₁.map pre.sigs).iotaIH E₂ s c (fs₁.map pre.sigs) (xs₁.map pre.sigs) j := by
  simp [iotaIH, ← Lifting.value_map, F₁.field_map s c pre]

@[simp] theorem iotaIH_instL (j : Fin (ι.ctors s c).nposFields) :
    (F.iotaIH E s c fs xs j){ls} = F{ls}.iotaIH E s c fs{ls} xs{ls} j := by
  simp [iotaIH, ← Lifting.value_instL]

@[simp] theorem iotaRhs_map :
    (F₁.iotaRhs E₁ s c fs₁ xs₁).map pre.sigs =
      (F₁.map pre.sigs).iotaRhs E₂ s c (fs₁.map pre.sigs) (xs₁.map pre.sigs) := by
  simp [iotaRhs, Fin.interleave_comp, F₁.iotaIH_map s c pre]

@[simp, instL_simps] theorem iotaRhs_instL :
    (F.iotaRhs E s c fs xs){ls} = F{ls}.iotaRhs E s c fs{ls} xs{ls} := by
  simp [iotaRhs, InstLevel.inst_tuple, Fin.interleave_comp]

@[simp] theorem caseTele_map :
    (F₁.caseTele E₁ s c).map pre.sigs = (F₁.map pre.sigs).caseTele E₂ s c := by
  simp [caseTele, Env.get_map pre, Inductive.map, F₁.field_map s c pre]

@[simp] theorem caseTele_instL :
    (F.caseTele E s c){ls} = F{ls}.caseTele E s c := by
  simp [caseTele]

@[simp] theorem caseType_map :
    (F₁.caseType E₁ s c).map pre.sigs = (F₁.map pre.sigs).caseType E₂ s c := by
  simp [caseType, iotaType_map (pre := pre)]

@[simp] theorem caseType_instL :
    (F.caseType E s c){ls} = F{ls}.caseType E s c := by
  simp [caseType]

@[simp] theorem caseFnType_map :
    (F₁.caseFnType E₁ s c).map pre.sigs = (F₁.map pre.sigs).caseFnType E₂ s c := by
  simp [caseFnType, F₁.caseType_map s c pre, F₁.caseTele_map s c pre]

@[simp, instL_simps] theorem caseFnType_instL :
    (F.caseFnType E s c){ls} = F{ls}.caseFnType E s c := by
  simp [caseFnType]

end Eliminator

end Metalean
