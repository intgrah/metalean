/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Spec

@[expose] public section

namespace Metalean.Checker.Fast

def Hints.compare : Export.Hints → Export.Hints → Ordering
  | .regular h₁, .regular h₂ => if h₁ = h₂ then .eq else if h₁ > h₂ then .lt else .gt
  | .opaque, .opaque | .abbrev, .abbrev => .eq
  | .opaque, _ => .gt
  | _, .opaque => .lt
  | .abbrev, _ => .lt
  | _, .abbrev => .gt

variable (F : FEnv) (hints : PArray Export.Hints)

def isDelta : FExpr → Option (Nat × Export.Hints)
  | .const pos ls =>
    match F[pos]? with
    | some (.def nlevels _ _) => if ls.size = nlevels then some (pos, hints[pos]?.getD .opaque) else none
    | _ => none
  | .app f _ => isDelta f
  | _ => none

end Metalean.Checker.Fast
