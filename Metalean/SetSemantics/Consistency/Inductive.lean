/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment

universe u

namespace Metalean

open CategoryTheory ZFSet

variable {ζ : Sigs}

public noncomputable def Env.Model.addInductive {pre : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} (m : Env.Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.inductive I)) :
    Env.Model.{u} (pre.snoc (.inductive I)) := by
  have hblock : InductiveWF pre I :=
    have .inductive hblock := hwf
    hblock
  let model (ls) : StrongInductiveModel.{u} pre I ls :=
    hblock.model m.semDecls m.semDeclRules hE
  let fresh : Atom (.snoc ζ (.inductive ι)) 0 → ZFSet.{u}
    | .ind .here s ls vps vis => (model ls).sortValue s vps vis
    | .ctor .here s c ls vps vfds vrecFds => (model ls).ctorResult s c vps vfds vrecFds
    | .recr .here s ls _ vps vms vmins vis vmaj =>
      (model ls).recLeaf s (RecSlots.mk vps vms vmins vis vmaj)
    | _ => ∅
  let step : pre.as ⟶ (pre.snoc (.inductive I)).as := .step .refl
  exact m.snoc fresh (.inductive fun ls =>
    .intro step (model ls) (atomBelow.map m.atoms fresh)
      rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl))

end Metalean
