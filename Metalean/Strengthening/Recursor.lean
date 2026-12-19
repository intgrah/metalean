/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Strengthening.Basic

import Metalean.Syntax.Substitution
import Metalean.Typing.Env
import Metalean.Typing.InstLevel

public section

namespace Metalean

open Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {w : Embedding E Γ Δ σ}

variable {ι : IndSig}

theorem Strengthens.inputs {a : IndArgs ζ ℓ n ι}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ia : ∀ i {Θ : Ctx ζ ℓ n (n + ι.arity i)} (h : E[Γ ++ Θ] ⊢ ok),
      Strengthens (w.liftN h) (a.inputs i))
    (hp : ∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Δ ++ (E.get a.head).block.inputTele a.levels (a.subst σ).params i] ⊢
      (a.subst σ).inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels})
    (i : Fin ι.nnestables) :
    E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels} := by
  have h := ((hE.entryWF a.head).block.inputTele i hp).appendCtxWF hΓ
  exact (ia i h).check hE h ⟨_, .sortDF⟩ (by simpa using! ha i)

theorem Strengthens.recr {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
    {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ip : ∀ p, Strengthens w (F.args.params p))
    (ia : ∀ i {Θ : Ctx ζ ℓ n (n + ι.arity i)} (h : E[Γ ++ Θ] ⊢ ok),
      Strengthens (w.liftN h) (F.args.inputs i))
    (iP : ∀ i {Θ : Ctx ζ ℓ n (n + ι.arity i)} (h : E[Γ ++ Θ] ⊢ ok)
      (ha : E[Γ ++ Θ] ⊢ F.args.inputs i typ),
      Strengthens ((w.liftN h).snoc ha) (F.predicates i))
    (ih : ∀ i {Θ : Ctx ζ ℓ n (n + ι.arity i)} (h : E[Γ ++ Θ] ⊢ ok)
      (ha : E[Γ ++ Θ] ⊢ F.args.inputs i typ),
      Strengthens ((w.liftN h).snoc ha) (F.sections i))
    (ib : StrengthensBlock w F.blockElim)
    (ii : ∀ i, Strengthens w (is i))
    (ix : Strengthens w x) :
    Strengthens w (F.apply s is x) := by
  constructor
  intro T h
  rw [Eliminator.apply_subst] at h
  have ⟨hp₀, ha₀, hP₀, hh₀, hr, hm₀, hc₀, hq₀, hi₀, hx₀⟩ :=
    Defeq.recr_typed (F := F.subst σ) hE w.target h
  let I := (E.get F.args.head).block
  have hI := (hE.entryWF F.args.head).block
  have hp := Strengthens.family (As := fun p => I.paramType F.args.levels F.args.params p)
    hE hΓ ip (Inductive.paramType_isType hI) (by simpa using! hp₀)
  have ha := Strengthens.inputs hE hΓ ia hp ha₀
  have hΘ (i : Fin ι.nnestables) := (hI.inputTele i hp).appendCtxWF hΓ
  have ht (i : Fin ι.nnestables) :=
    (show E[Γ ++ I.inputTele F.args.levels F.args.params i] ⊢ F.args.inputs i typ from ⟨_, ha i⟩)
  have hP (i : Fin ι.nnestables) :
      E[(Γ ++ I.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)] ⊢
        F.predicates i : .sort (F.predLevels i) :=
    (iP i (hΘ i) (ht i)).check hE ((hΘ i).snoc (ht i))
      ⟨_, .sortDF⟩ (by simpa using! hP₀ i)
  have hh (i : Fin ι.nnestables) :=
    (ih i (hΘ i) (ht i)).check hE ((hΘ i).snoc (ht i))
      ⟨_, hP i⟩ (by simpa using! hh₀ i)
  have ⟨hm, hc, hq⟩ := ib.check hE hΓ ⟨hp, fun i => ⟨ha i, rfl, hP i⟩⟩ hm₀ hc₀ hq₀
  have hi := Strengthens.family (As := fun i => I.indexType F.args.levels s F.args.params is i)
    hE hΓ ii (fun i => Inductive.indexType_isType (hI.indices s) i hΓ hp) (by simpa using! hi₀)
  have hx := ix.check hE hΓ ⟨_, Defeq.indDF (a₁ := F.args) (a₂ := F.args) rfl rfl hp ha hi⟩
    (by simpa using! hx₀)
  exact ⟨_, Defeq.recr (F₁ := F) (F₂ := F) rfl rfl hp ha rfl hP hh rfl hr hm hc hq hi hx⟩

end Metalean
