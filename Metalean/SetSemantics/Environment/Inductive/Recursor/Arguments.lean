/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.SetSemantics.Soundness.Core
public import Metalean.Syntax.Inductive.LargeElimination
public import Metalean.Syntax.Inductive.Recursor.Substitution

@[expose] public section

universe u

namespace Metalean

open ZFSet

structure RecSlots (ι : IndSig) (s : Fin ι.nsorts) : Type (u + 1) where
  params : Slots.{u} ι.nparams
  motives : Slots.{u} ι.nsorts
  cases : (s : Fin ι.nsorts) → Slots.{u} (ι.nctors s)
  indices : Slots.{u} (ι.nindices s)
  major : ZFSet.{u}

end Metalean
