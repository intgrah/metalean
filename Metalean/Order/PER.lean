/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public section

universe u

structure PER {α : Sort u} (r : α → α → Prop) : Prop where
  symm : ∀ {a b}, r a b → r b a
  trans : ∀ {a b c}, r a b → r b c → r a c

theorem PER.left {α : Sort u} {r : α → α → Prop} {a b : α} (h : PER r) (hab : r a b) :
    r a a :=
  h.trans hab (h.symm hab)

theorem PER.right {α : Sort u} {r : α → α → Prop} {a b : α} (h : PER r) (hab : r a b) :
    r b b :=
  h.trans (h.symm hab) hab
