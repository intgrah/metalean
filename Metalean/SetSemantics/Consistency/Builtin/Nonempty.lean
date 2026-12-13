/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Env
public import Metalean.SetSemantics.Consistency.Environment

public section

universe u

namespace Metalean.Nonempty

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive sig)}

structure Sem (ε : Atom ζ 0 → ZFSet.{u})
    (η : Head ζ (.inductive sig)) : Prop where
  exists_mem {l : Level 0} {α h : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![]))
    (hh : h ∈ ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α] ![])) :
    ∃ x, x ∈ α

theorem Sem.of_model (m : Env.Model.{u} E) (hblock : (E.get η).block = Nonempty.block) :
    Sem m.atoms η where
  exists_mem {l α raw} hα hraw := by
    have ⟨c, δ, hbase, hfields, _⟩ := (m.sound.inductiveModel η (fun _ => l)).invert hblock
      (ps := ![α]) (by simpa! [Ctx.instL] using (.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc hα) hraw
    obtain rfl := Fin.eq_zero c
    have hparam : δ 0 = α := hbase 0
    unfold Ctor.ordinaryTele Ctor.ordinaryTeleAux at hfields
    exact ⟨δ 1, by simpa! [Ctx.instL, Expr.wk, hparam] using hfields 1⟩

end Metalean.Nonempty
