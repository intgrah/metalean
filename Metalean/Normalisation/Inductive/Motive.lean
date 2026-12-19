/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Constructor

import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {Θ : Ctx ζ ℓ n (n + k)} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ n ι}
  {F : Eliminator ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

structure ValidArgs (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) : Prop where
  block : ValidBlock E ℓ (E.get a.head).block
  params : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p
  inputs : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
    .sort ((E.get a.head).block.inputLevels i){a.levels}

structure ValidMotives (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  args : ValidArgs E Γ F.args
  predicates : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
    (F.args.inputs i)] ⊨ F.predicates i : .sort (F.predLevels i)
  motives : ∀ s, E[Γ] ⊨ F.motive s : F.motiveType s E

theorem ValidSubst.wkN : ValidSubst E Γ (Γ ++ Θ) (Subst.wkN k) := by
  apply ValidSubst.of_valid
  intro i
  have h := Valid.var (E := E) (Γ := Γ ++ Θ) (i.castAdd k)
  rw [Ctx.get_append, Expr.wkN_eq_subst] at h
  exact h

theorem ValidArgs.substitution (h : ValidArgs E Γ a) (w : ValidSubst E Γ Δ σ) :
    ValidArgs E Δ (a.subst σ) := by
  constructor
  · exact h.block
  · intro p
    have hp := (h.params p).substitution w
    rw [Inductive.paramType_subst] at hp
    exact hp
  · intro i
    have ha := (h.inputs i).substitution
      (w.liftN ((E.get a.head).block.inputTele a.levels a.params i))
    rw [Inductive.inputTele_subst] at ha
    exact ha

theorem ValidMotives.substitution (h : ValidMotives E Γ F) (w : ValidSubst E Γ Δ σ) :
    ValidMotives E Δ (F.subst σ) := by
  constructor
  · exact h.args.substitution w
  · intro i
    have hp := (h.predicates i).substitution
      ((w.liftN ((E.get F.args.head).block.inputTele F.args.levels F.args.params i)).lift
        (F.args.inputs i))
    rw [Inductive.inputTele_subst] at hp
    exact hp
  · intro s
    have hm := (h.motives s).substitution w
    rw [Eliminator.motiveType_subst] at hm
    exact hm

theorem ValidArgs.inputCtx (hΓ : E[Γ] ⊨ ok) (h : ValidArgs E Γ a) (i : Fin ι.nnestables) :
    E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ ok := by
  have .intro _ ha _ _ _ _ _ := h.block
  exact (ha a.levels i).substN hΓ (.params h.params)

theorem ValidArgs.ordinaryCtx (hΓ : E[Γ] ⊨ ok) (h : ValidArgs E Γ a)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[Γ ++ ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params] ⊨ ok := by
  have .intro _ _ _ _ hf _ _ := h.block
  have hΔ := hf a.levels s c
  rw [Ctx.instL_append] at hΔ
  exact hΔ.substN hΓ (.params h.params)

theorem ValidArgs.motiveType (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidArgs E Γ F.args)
    (s : Fin ι.nsorts) :
    ∃ u, E[Γ] ⊨ F.motiveType s E : .sort u := by
  let I := (E.get F.args.head).block
  let Ξ := I.indexTele F.args.levels s F.args.params
  let a := F.args.subst (Subst.wkN (ι.nindices s))
  let is : Subst ζ ℓ (ι.nindices s) (n + ι.nindices s) := Expr.boundVars n (ι.nindices s) 0
  have .intro _ _ hj _ _ _ _ := h.block
  have hΞ : E[Γ ++ Ξ] ⊨ ok := by
    have h₀ := hj F.args.levels s
    rw [Inductive.argTele, Ctx.instL_append] at h₀
    exact h₀.substN hΓ (.params h.params)
  have ha : ValidArgs E (Γ ++ Ξ) a := h.substitution .wkN
  have hi i : E[Γ ++ Ξ] ⊨ is i : I.indexType a.levels s a.params is i := by
    have hv := Valid.var (E := E) (Γ := Γ ++ I.indexTele F.args.levels s F.args.params) (i.natAdd n)
    have hp : a.params = fun p => (F.args.params p).wkN (ι.nindices s) :=
      funext fun p => ((F.args.params p).wkN_eq_subst _).symm
    rw [hp]
    rw [Inductive.indexTele_get] at hv
    exact hv
  have hmaj := Valid.ind (s := s) (a := a) hE ha.block ha.params ha.inputs hi
  exact Valid.piTele hE (.snoc hΞ ⟨_, hmaj⟩) (.sort F.level)

theorem Computable.motiveResult (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hm : E[Γ] ⊩ F.motive s : F.motiveType s E)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊩ x : F.args.ind s is) :
    E[Γ] ⊩ motiveResult (F.motive s) is x : .sort F.level := by
  let Ξ := (E.get F.args.head).block.indexTele F.args.levels s F.args.params
  let A := (F.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars n (ι.nindices s) 0)
  have hd := hm.dataType fun ht => Normalises.pi_ne_zero (Δ := Ξ.snoc A) (B := .sort F.level)
    (fun he => he.level_unique (normal_sort _ _ _) ▸ Level.succ_ne_zero _) ht
  rw [Eliminator.motiveType, Ctx.pi, Tele.foldr_snoc] at hd hm
  have ⟨hπ, hap⟩ := DataType.apps (Δ := Ξ) (σ := Subst.id) (xs := is)
    (B := .forallE A (.sort F.level)) hE hΓ (by simpa using hd) (fun i => by simpa [Ξ] using hi i)
  have hf := hap (by simpa using hm)
  have hA : A.subst (Fin.append Subst.id is) = F.args.ind s is := by
    simp [A]
    congr 1
    funext i
    simp [Expr.boundVars, Subst.comp, Expr.subst]
  simp [Expr.subst, hA] at hπ hf
  exact (hπ.app hE hΓ hx).2 hf

theorem Valid.motiveResult (hE : EnvWF E)
    (hm : E[Γ] ⊨ F.motive s : F.motiveType s E)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊨ x : F.args.ind s is) :
    E[Γ] ⊨ motiveResult (F.motive s) is x : .sort F.level := by
  constructor
  intro m Δ σ w
  rw [Inductive.motiveResult_subst]
  have h := hm.subst w
  rw [Eliminator.motiveType_subst] at h
  exact Computable.motiveResult (F := F.subst σ) (s := s) (is := is.comp σ) hE w.target h
    (fun i => by
      have hi := (hi i).subst w
      rw [Inductive.indexType_subst] at hi
      exact hi) (hx.subst w)

end Metalean.Normalisation
