/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Predicate
public import Metalean.Normalisation.Inductive.Reflection

import Metalean.Meta.Judgement
import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d}

judgement Section (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Lifting ζ ℓ n → Prop where

  ∀ x, E[Γ] ⊩ x : a.type →
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x
  ──────────────────── computed {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : Lifting ζ ℓ n}
  Section E Γ a

  E[Γ] ⊩ t : .sort u
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ x, E[Δ] ⊩ x : t.subst σ → E[Δ] ⊩ b.type.subst (σ.extend x) : .sort v
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ x, E[Δ] ⊩ x : t.subst σ → Section E Δ (b.subst (σ.extend x))
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {t : Expr ζ ℓ n} {u v}
    {b : Lifting ζ ℓ (n + 1)}
  Section E Γ (.pi t u b)

  E[Γ] ⊨ ok
  ValidEliminator E Γ F
  ComputableSubst E Γ Δ σ
  ∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) is i
  ∀ i, ∀ {k} {Θ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ m k}, Embedding E Δ Θ τ →
    ∀ xs : Subst ζ ℓ (ι.arity i) k,
    (∀ j, E[Θ] ⊩ xs j : (E.get F.args.head).block.inputType
      F.args.levels ((F.args.params.comp σ).comp τ) i xs j) →
    Section E Θ ((inputLifting (F.subst σ) i).subst (Fin.append τ xs))
  ──────────────────── eliminate {n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
    {σ : Subst ζ ℓ n m} {ι} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) m}
  Section E Δ (.ofEliminator (F.subst σ) s is)

structure InputSections (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  input : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get F.args.head).block.inputType F.args.levels (F.args.params.comp σ) i xs j) →
    Section E Δ ((inputLifting F i).subst (Fin.append σ xs))

theorem InputSections.map (hσ : Embedding E Γ Δ σ) (h : InputSections E Γ F) :
    InputSections E Δ (F.subst σ) := by
  constructor
  intro i k Θ τ hτ xs hx
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact h.input i (hσ.comp hτ) xs (fun j => by
    simpa [Eliminator.subst, IndArgs.subst, Subst.comp_assoc] using hx j)

structure EliminatorSections (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  eliminate : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ s (is : Subst ζ ℓ (ι.nindices s) m),
    (∀ i, E[Δ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) is i) →
    Section E Δ (.ofEliminator (F.subst σ) s is)

theorem EliminatorSections.map (hσ : Embedding E Γ Δ σ) (h : EliminatorSections E Γ F) :
    EliminatorSections E Δ (F.subst σ) := by
  constructor
  intro k Θ τ hτ s is hi
  rw [Eliminator.subst_subst]
  exact h.eliminate (hσ.comp hτ) s is (fun i => by
    simpa [Eliminator.subst, IndArgs.subst, Subst.comp_assoc] using hi i)

theorem ValidChoice.sectionAt (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (hF : ValidMotives E Γ F) (h : ValidChoice E Γ F fd q)
    (w : ComputableSubst E Γ Δ σ) (hs : InputSections E Δ (F.subst σ))
    (he : EliminatorSections E Δ (F.subst σ)) :
    Section E Δ ((fd.interpret E F q).subst σ) := by
  induction h using ValidChoice.rec
    (motive_1 := fun {_} _ {_} _ _ => True) generalizing m with
  | intro => trivial
  | skip ht =>
    rw [RecField.interpret_skip, RecField.skip, Lifting.const_subst]
    exact .computed fun x hx => by
      simpa [Lifting.const, Expr.inst, Expr.wk_subst_extend] using And.intro (ht.subst w) hx
  | @pi n Γ ι F d t u b q ht hb ih =>
    let B := b.interpret E (F.subst Subst.wk) q
    have hΓ' : E[Γ.snoc t] ⊨ ok := .snoc hΓ ⟨_, ht⟩
    have hF' := hF.substitution (ValidSubst.wkN (Θ := .snoc .nil t))
    have hB := (hb.predicate hE hF').type
    rw [RecField.interpret, Lifting.pi_subst]
    refine .pi (v := b.level E (E.get F.args.head).block F.args.levels)
      (ht.subst w) (fun {_ Θ τ} hτ x hx => ?_) (fun {_ Θ τ} hτ x hx => ?_)
    · change E[Θ] ⊩ (B.type.subst σ.lift).subst (τ.extend x) : .sort _
      rw [Expr.subst_subst, Subst.lift_comp_extend]
      exact hB.subst ((w.map hτ).snoc (A := t) (by simpa using hx))
    · rw [Lifting.subst_subst, Subst.lift_comp_extend]
      exact ih hΓ' hF' ((w.map hτ).snoc (A := t) (by simpa using hx))
        (by simpa using hs.map hτ) (by simpa using he.map hτ)
  | @leaf n Γ ι F s is hi =>
    rw [RecField.interpret, Lifting.ofEliminator_subst]
    have h := he.eliminate (.id w.target) s (is.comp σ) (fun j => by
      simpa [Eliminator.subst, IndArgs.subst] using (hi j).subst w)
    simpa using h
  | @input n Γ ι F i xs hx =>
    rw [RecField.interpret_subst]
    exact hs.input i (.id w.target) (xs.comp σ) (fun j => by
      simpa [Eliminator.subst, IndArgs.subst] using (hx j).subst w)
  | @nested n Γ ι F κ fields t η ds args ls ps is u ms cs qs es hargs hG hi ih _ =>
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩
    have .intro hM _ _ _ := hG
    change Section E Δ ((Lifting.ofEliminator G t is).subst σ)
    rw [Lifting.ofEliminator_subst]
    refine .eliminate hΓ hG w (fun j => by
      have h := (hi j).subst w
      rw [Inductive.indexType_subst] at h
      exact h) ?_
    intro i k Θ τ hτ xs hx
    have hw := (w.map hτ).extendFamily (Δ := (E.get η).block.inputTele ls ps i) (xs := xs) fun j => by
      rw [Inductive.inputTele_entry_subst]
      simpa [G, Eliminator.ofLiftings, Subst.comp_assoc] using hx j
    rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
    exact ih i (hM.args.inputCtx hΓ i) (hF.substitution ValidSubst.wkN) hw
      (by simpa using hs.map hτ) (by simpa using he.map hτ)

end Metalean.Normalisation
