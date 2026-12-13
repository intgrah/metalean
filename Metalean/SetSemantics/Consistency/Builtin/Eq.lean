/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Environment
public import Metalean.SetSemantics.Quotient

public section

universe u

namespace Metalean.Eq

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive sig)}

structure Sem (ε : Atom ζ 0 → ZFSet.{u})
    (η : Head ζ (.inductive sig)) : Prop where
  separates (l : Level 0) :
    EqualitySeparates (l.eval ![]) fun α x y =>
      ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α, x] ![y])
  refl {l : Level 0} {α x : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) (hx : x ∈ α) :
    proof ∈ ε (.ind η ⟨0, by decide⟩ (fun _ => l) ![α, x] ![x])

theorem Sem.of_model (m : Env.Model.{u} E) (hblock : (E.get η).block = Eq.block) :
    Sem m.atoms η where
  separates l α hα x hx y _ _ hraw := by
    have ⟨c, δ, hbase, _, ht⟩ := (m.sound.inductiveModel η (fun _ => l)).invert hblock
      (ps := ![α, x]) (by
        simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc hα).snoc hx) hraw
    obtain rfl := Fin.eq_zero c
    exact (hbase 1).symm.trans (by simpa! [Eq.ctorDecl] using ht 0)
  refl {l α x} hα hx := by
    have h := m.sound.inductiveModel η fun _ => l
    have hp (p : Fin 2) : m.atoms[![α, x]] ⊨
        (Expr.var p : Expr ζ 0 2) ≡ .var p :
        (E.get η).block.paramType (fun _ => l) Expr.var p := by
      rw [hblock]
      refine Fin.cases ?_ ?_ p
      · exact ⟨rfl, hα⟩
      · intro p
        obtain rfl := Fin.eq_zero p
        exact ⟨rfl, hx⟩
    have hctor := h.rules.ctor (γ := ![α, x]) (s := 0) (c := 0)
      (ps₁ := Expr.var) (ps₂ := Expr.var)
      (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![]) hp nofun nofun
    have .intro _ model _ hb _ hc _ := h
    have hl : model.ctorResult 0 0 ![α, x] ![] ![] = proof := by
      have he := congrArg Inductive.level (hb.symm.trans hblock)
      simpa! [StrongInductiveModel.ctorResult, Inductive.map] using
        congrArg (fun level => propVal (level{fun _ : Fin sig.nlevels => l}.eval ![])
          (entryValue (tagOf (nctors := sig.nctors) 0 0)
            (encode (model.ctorArgs 0 0 ![α, x] ![] ![])))) he
    rw [← hl, ← hc]
    simpa! [hblock, ctorDecl, Ctor.targetIndex, Fin.fun_vecEmpty, Fin.const_fin_one] using hctor.mem

end Metalean.Eq
