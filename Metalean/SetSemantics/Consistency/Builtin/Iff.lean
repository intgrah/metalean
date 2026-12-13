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

namespace Metalean.Iff

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive sig)}

structure Sem (ε : Atom ζ 0 → ZFSet.{u})
    (η : Head ζ (.inductive sig)) : Prop where
  sound {a b h : ZFSet.{u}} (ha : a ∈ truth) (hb : b ∈ truth)
    (hh : h ∈ ε (.ind η ⟨0, by decide⟩ ![] ![a, b] ![])) :
    a = b

theorem Sem.of_model (m : Env.Model.{u} E) (hblock : (E.get η).block = Iff.block) :
    Sem m.atoms η where
  sound {a b raw} ha hb hraw := by
    have ⟨c, δ, hbase, hfields, _⟩ := (m.sound.inductiveModel η ![]).invert hblock
      (ps := ![a, b]) (by
        simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc ha).snoc hb) hraw
    obtain rfl := Fin.eq_zero c
    have hfirst : δ 0 = a := hbase 0
    have hsecond : δ 1 = b := hbase 1
    have himp (i : Fin 4) (x y : ZFSet.{u})
        (hi : δ i ∈ [zf|x → y])
        (hx : proof ∈ x) : y ≠ ∅ := by
      have hmem := Aczel.app_mem hi hx
      rw [app_map hx] at hmem
      exact fun h => (notMem_empty _ (h ▸ hmem)).elim
    have hforward := himp ⟨2, by decide⟩ a b (by
      simpa! [Ctor.ordinaryTeleAux, Ctx.instL, Expr.wk,
        Fin.snoc, hfirst, hsecond] using
        hfields ⟨2, by decide⟩)
    have hbackward := himp ⟨3, by decide⟩ b a (by
      simpa! [Ctor.ordinaryTeleAux, Ctx.instL, Expr.wk,
        hfirst, hsecond] using
        hfields ⟨3, by decide⟩)
    rcases mem_truth.mp ha with rfl | rfl <;> rcases mem_truth.mp hb with rfl | rfl
    · rfl
    · exact (hbackward proof_mem_verum rfl).elim
    · exact (hforward proof_mem_verum rfl).elim
    · rfl

end Metalean.Iff
