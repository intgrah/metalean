/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Spec

@[expose] public section

namespace Metalean.Checker.UnsafeFast

variable (F : FEnv) (hints : PArray Export.Hints)

def isDelta : FExpr → Option (Nat × Export.Hints)
  | .const pos ls =>
    match F[pos]? with
    | some (.def nlevels _ _) => if ls.size =
        nlevels then some (pos, hints[pos]?.getD .opaque) else none
    | _ => none
  | .app f _ => isDelta f
  | _ => none

end Metalean.Checker.UnsafeFast
