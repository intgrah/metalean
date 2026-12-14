/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Consistency.Axioms
public import Metalean.SetSemantics.Consistency.Extension

/-!
# Consistency

Here we prove that the standard axioms in Lean have a model in set theory
-/

public section

universe u

namespace Metalean

open ClassicalEnv in
noncomputable def Env.Model.classical : Model.{u} ClassicalEnv.E :=
  let pre : Env.nil.as ⟶ env₄.as := Prefix.refl.step.step.step.step
  have hfree : pre.Forall fun entry => ¬ IsAxiom entry := by
    (repeat constructor) <;> nofun
  let m₄ : Model.{u} env₄ := Model.nil.extend pre hfree wf₄
  let m₅ : Model.{u} env₅ := m₄.addAxiom
    (type := quotSoundType Head.here.there.there.there Head.here.there.there)
    (quotSound_valid m₄ (by simp! [Env.get, Entry.block]))
  let m₆ : Model.{u} env₆ := m₅.addAxiom
    (type := propextType Head.here.there.there.there.there Head.here.there.there)
    (propext_valid m₅ (by simp! [Env.get, Entry.block]) (by simp! [Env.get, Entry.block]))
  m₆.addAxiom (type := classicalChoiceType Head.here.there.there)
    (classicalChoice_valid m₆ (by simp! [Env.get, Entry.block]))

def Con : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ (pre : ClassicalEnv.E.as ⟶ E.as),
    (pre.Forall fun entry => ¬ IsAxiom entry) → EnvWF E → E.Con

theorem consistency : Con := by
  intro ζ E pre hax hE hall
  have m := Env.Model.classical.{0}.extend pre hax hE
  have ⟨e, he⟩ := hall .falseTy (Expr.falseTy_isType E)
  simpa using (m.soundness he ![] .nil).mem

end Metalean
