/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Field

public section

universe u

namespace Metalean

open ZFSet

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ n m : Nat} {ι : IndSig} {d : FieldSig ι.toIndArity}
  {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {γ : Slots.{u} n}

@[simp] theorem IndArgs.denoteInputs_subst (a : IndArgs ζ ℓ m ι) (σ : Subst ζ ℓ m n) :
    (a.subst σ).denoteInputs ε ν γ = a.denoteInputs ε ν (ε[ν; γ]⟦σ ·⟧) := by
  funext i xs
  change {x | x ∈ ε[ν; Fin.append γ xs]⟦(a.inputs i).subst (σ.liftN _)⟧} = _
  rw [Expr.denote_substLiftN_append]
  rfl

@[simp] theorem IndArgs.denote_subst (a : IndArgs ζ ℓ m ι) (σ : Subst ζ ℓ m n) :
    (a.subst σ).denote ε ν γ = a.denote ε ν (ε[ν; γ]⟦σ ·⟧) := by
  unfold IndArgs.denote
  rw [IndArgs.denoteInputs_subst]
  simp [IndArgs.subst, Subst.comp]

@[simp] theorem Eliminator.denoteSections_subst (F : Eliminator ζ ℓ m ι)
    (σ : Subst ζ ℓ m n) :
    (F.subst σ).denoteSections ε ν γ = F.denoteSections ε ν (ε[ν; γ]⟦σ ·⟧) := by
  funext i xs x
  simp [Eliminator.denoteSections, Eliminator.subst, Expr.denote_substLift, Expr.denote_substLiftN]

@[simp] theorem Eliminator.denoteChoices_subst (F : Eliminator ζ ℓ m ι)
    (σ : Subst ζ ℓ m n) :
    (F.subst σ).denoteChoices ε ν γ = F.denoteChoices ε ν (ε[ν; γ]⟦σ ·⟧) := by
  funext s c j fs
  simp [Eliminator.denoteChoices, Eliminator.subst, Expr.denote_substLiftN]

@[simp] theorem Eliminator.denote_subst (F : Eliminator ζ ℓ m ι) (σ : Subst ζ ℓ m n) :
    (F.subst σ).denote ε ν γ = F.denote ε ν (ε[ν; γ]⟦σ ·⟧) := by
  unfold Eliminator.denote
  rw [Eliminator.denoteSections_subst, Eliminator.denoteChoices_subst]
  simp [Eliminator.subst, IndArgs.subst]

theorem RecField.denote_type (fd : RecField ζ ℓ n d) (a : IndArgs ζ ℓ n ι) :
    {x | x ∈ ε[ν; γ]⟦fd.type a⟧} = fd.values ε ν (a.denote ε ν γ) (a.denoteInputs ε ν γ) γ := by
  induction fd with
  | const => rfl
  | @pi n d t u b ih =>
    have he (z y : ZFSet) :
        y ∈ ε[ν; γ.snoc z]⟦b.type (a.subst Subst.wk)⟧ ↔
          y ∈ b.values ε ν (a.denote ε ν γ) (a.denoteInputs ε ν γ) (γ.snoc z) := by
      change y ∈ {x | x ∈ ε[ν; γ.snoc z]⟦b.type (a.subst Subst.wk)⟧} ↔ _
      rw [ih, IndArgs.denote_subst, IndArgs.denoteInputs_subst, Subst.denote_wk]
    ext x
    simp [type, Expr.denote, Aczel.mem_pi, values, he]
  | leaf => rfl
  | input xs => simp [type, values, IndArgs.denoteInputs, Fin.append_comp, Subst.id, Expr.denote]
  | nested _ _ _ _ _ ih =>
    simp [type, values, Expr.denote, ih, Subst.denote_wkN]

theorem Lifting.denote_pi_subst (x z : ZFSet) :
    (ε[ν; (γ.snoc x).snoc z]⟦Subst.wk.lift.extend ((Expr.var (Fin.last n)).applyBound 1) ·⟧) =
      (γ.snoc z).snoc (Aczel.app x z) := by
  apply Eq.trans (Fin.comp_snoc (Expr.denote ε ν _) _ _)
  simp [Function.comp_def, Expr.denote_substLift, Subst.denote_wk, Expr.applyBound, Expr.denote,
    Slots.snoc]

theorem Lifting.denote_pi (t : Expr ζ ℓ n) (u : Level ℓ) (L : Lifting ζ ℓ (n + 1))
    (x : ZFSet) :
    ε[ν; γ.snoc x]⟦(Lifting.pi t u L).value⟧ =
      Aczel.lam ε[ν; γ]⟦t⟧ fun z => ε[ν; (γ.snoc z).snoc (Aczel.app x z)]⟦L.value⟧ := by
  simp [pi, Expr.denote, denote_pi_subst]

theorem Lifting.denote_ofEliminator (F : Eliminator ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (x : ZFSet) :
    ε[ν; γ.snoc x]⟦(Lifting.ofEliminator F s is).value⟧ =
      F.denote ε ν γ ⟨s, (ε[ν; γ]⟦is ·⟧)⟩ x := by
  change (F.subst Subst.wk).denote ε ν (γ.snoc x)
    ⟨s, fun i => ε[ν; γ.snoc x]⟦(is i).wk⟧⟩ (γ.snoc x (Fin.last n)) = _
  simp [Subst.denote_wk]

theorem RecField.denote_interpret (E : Env ζ) (F : Eliminator ζ ℓ n ι)
    (fd : RecField ζ ℓ n d) (q : FieldElim ζ ℓ n d) (x : ZFSet) :
    ε[ν; γ.snoc x]⟦(fd.interpret E F q).value⟧ =
      fd.hyp ε ν (F.denote ε ν γ) (F.denoteSections ε ν γ) γ (q.denote ε ν γ) x := by
  induction fd generalizing x with
    (cases q; case skip => simp [FieldElim.denote, RecField.skip, Lifting.const, Expr.denote])
  | pi _ _ _ ih =>
    simp [interpret, Lifting.denote_pi, FieldElim.denote, hyp, ih, Subst.denote_wk]
  | leaf is => exact Lifting.denote_ofEliminator F _ is x
  | @input n i xs =>
    change ε[ν; γ.snoc x]⟦(F.sections i).subst (Subst.lift (Fin.append Subst.id xs))⟧ = _
    rw [Expr.denote_subst, Expr.denote_substLift, Fin.append_comp]
    rfl
  | @nested n κ fields t ds η ls ps args is ih =>
    case nested b es =>
      have ⟨v, ms, cs, qs⟩ := b
      let L := fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)
      let G := Eliminator.ofLiftings η ls ps L ⟨v, ms, cs, qs⟩
      change ε[ν; γ.snoc x]⟦(Lifting.ofEliminator G t is).value⟧ = _
      rw [Lifting.denote_ofEliminator]
      have hs : G.denoteSections ε ν γ = fun i xs y =>
          (args i).hyp ε ν (F.denote ε ν γ) (F.denoteSections ε ν γ)
            (Fin.append γ xs) ((es i).denote ε ν (Fin.append γ xs)) y := by
        funext i xs y
        change ε[ν; Fin.snoc (Fin.append γ xs) y]⟦(L i).value⟧ = _
        unfold L
        rw [ih i, Eliminator.denote_subst, Eliminator.denoteSections_subst, Subst.denote_wkN]
      rw [Eliminator.denote, hs]
      rfl

end Metalean
