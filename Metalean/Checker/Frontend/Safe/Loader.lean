/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Driver
public import Metalean.Checker.Frontend.Intrinsic.Loader
public import Metalean.Checker.Safe.Infer

@[expose] public section

namespace Metalean.Checker.Frontend.Safe

open Intrinsic Checker.Shared Checker.Safe

section

variable {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)

def checkRule [Shortcuts E] : Acceleration.Rule.Check E Option := fun hΓ x y t => do
  let .isTrue h := decideDefeq hE hΓ x y t | none
  pure ⟨⟨hΓ, h⟩⟩

def checkTerm : Acceleration.Check E Option := fun hΓ x t => do
  let .isTrue _ h := checkValue hE hΓ x t | none
  pure ⟨h.2⟩

def inferTerm : Acceleration.Infer E Option := fun hΓ x => do
  let .isTrue t h := infer hE hΓ x | none
  pure ⟨t, h⟩

end

def prepareExpr := prepare fun st => intern st (checkTerm st.wf) (inferTerm st.wf) checkRule

def checkAxiom (st : State) (c : EConst) : Option (Addition st.env) := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let _ := st.shortcuts (checkTerm st.wf)
  let .isTrue u ht := checkIsType st.wf .nil t | none
  return ⟨.axiom t, .axiom ⟨u, ht⟩, c.name, none⟩

def checkBody (st : State) (c : EConst) (value : EExpr) (opaqueBody requireProp : Bool) :
    Option (Addition st.env) := do
  checkDistinctNames c.levelParams
  let t ← translateClosed st c.levelParams c.type
  let e ← translateClosed st c.levelParams value
  let _ := st.shortcuts (checkTerm st.wf)
  let .isTrue u h := checkValue st.wf .nil e t | none
  if requireProp ∧ u ≠ .zero then none
  if opaqueBody then
    return ⟨.opaque t, .opaque h.2 ⟨u, h.1⟩, c.name, none⟩
  return ⟨.def t e, .def ⟨u, h.1⟩ h.2, c.name, some (c.levelParams, value)⟩

def checkBlockEntry (st : State) (I : EInductive) : Option State := do
  let st ← I.types.foldlM (fun s t => prepareExpr s t.type) st
  let st ← I.ctors.foldlM (fun s c => prepareExpr s c.type) st
  let _ := st.shortcuts (checkTerm st.wf)
  let _ : TermChecker st.env := ⟨checkIsType, checkAgainst⟩
  return (← stepInductive st I).val

def step (st : State) (entry : EEntry) : Option State :=
  dispatch stepAxiom (fun c value _ => stepBody c value false false)
    (fun c value => stepBody c value true) (stepQuot st) (checkBlockEntry st) entry
where
  stepAxiom (c : EConst) : Option State := do
    let st ← prepareExpr st c.type
    return (← install st (← checkAxiom st c) checkRule).val
  stepBody (c : EConst) (value : EExpr) (opaqueBody requireProp : Bool) : Option State := do
    let st ← prepareExpr (← prepareExpr st c.type) value
    return (← install st (← checkBody st c value opaqueBody requireProp) checkRule).val

def check := Driver.checkSequential State.initial step (supportsLiterals := true)

end Metalean.Checker.Frontend.Safe
