/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Meta.ZF
public import Metalean.SetTheory.ZFC.Aczel.Spine
public import Metalean.SetTheory.ZFC.Erasure

@[expose] public section

universe u

namespace Metalean

open ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

variable {count level : Nat} {arities : Fin count → Nat}
  {vms : Fin count → ZFSet.{u}} {key value : ZFSet.{u}}

noncomputable def bundleMotive (level : Nat) (arities : Fin count → Nat)
    (vms : Fin count → ZFSet) (x : ZFSet) : ZFSet :=
  Function.extend (fun s : Fin count => numeral s.val)
    (fun s => Aczel.app (Aczel.appTuple (vms s) (snd (fst x)) (arities s))
      (propVal level (snd x))) (fun _ => ∅) (fst (fst x))

theorem bundleMotive_propVal :
    bundleMotive level arities vms (pair key value) =
      bundleMotive level arities vms (pair key (propVal level value)) := by
  cases level <;> simp [bundleMotive]

theorem bundleMotive_apply (s : Fin count) (vis : Fin (arities s) → ZFSet) :
    bundleMotive level arities vms (pair (sortKey s.val (encode vis)) value) =
      [zf|$(vms s) vis... $(propVal level value)] := by
  have hi : Function.Injective (fun s : Fin count => (numeral s.val : ZFSet.{u})) :=
    fun _ _ h => Fin.ext (numeral_injective h)
  simp [bundleMotive, sortKey, encode, hi.extend_apply, Aczel.appTuple_encode]

end Metalean
