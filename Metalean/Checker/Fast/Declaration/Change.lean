/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Cache.State
public import Metalean.Checker.Driver

@[expose] public section

namespace Metalean.Checker.Fast

open Std.WP

structure Change where
  next : FEnv
  verify : CheckM Unit

theorem checkedTask {x : CheckM Unit} {s t : Caches}
    {pre : (Unit → Caches → Prop) → Caches → Prop} {Q : Prop}
    (h : ∀ post, ⦃ pre post ⦄ x ⦃ post; fun _ _ => True ⦄)
    (hr : x.run s = .ok () t) (hp : pre (fun _ s' => s' = t → Q) s) : Q :=
  CheckM.spec_iff.mp (h (fun _ s' => s' = t → Q)) s hp () t hr rfl

end Metalean.Checker.Fast
