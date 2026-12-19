/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

@[expose] public section

universe u

/--
If the proposition `p` is true, does nothing, returning a proof of `p`, else fails (using `failure`).
-/
@[always_inline, inline] def guardProof {f : Type → Type u} [Alternative f]
    (p : Prop) [Decidable p] : f (PLift p) :=
  if h : p then pure ⟨h⟩ else failure
