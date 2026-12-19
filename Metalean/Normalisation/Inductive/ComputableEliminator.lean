/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Case
public import Metalean.Normalisation.Inductive.Minor
public import Metalean.Normalisation.Inductive.Reflection

import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {F : Eliminator ζ ℓ n ι}
  {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n} {x : Expr ζ ℓ n}

structure ComputableEliminator (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  block : ValidBlock E ℓ (E.get F.args.head).block
  args : ComputableArgs E Γ F.args
  allowed : (E.get F.args.head).block.RecAllowed E F.level
  sections : ∀ i,
    let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)
    E[Ξ] ⊩ F.predicates i : .sort (F.predLevels i) ∧ E[Ξ] ⊩ F.sections i : F.predicates i
  motives : ∀ s, E[Γ] ⊩ F.motive s : F.motiveType s E
  minors : ∀ s c, E[Γ] ⊩ F.minor s c : F.caseFnType E s c
  minorType : F.level ≠ .zero → ∀ s c, DataType E Γ (F.caseFnType E s c)
  choices : ∀ s c j,
    let Ξ := Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
    let G := F.subst (Subst.wkN (ι.ctors s c).nfields)
    let fd := F.args.recField E s c j
    let q := F.choices s c j
    ChoiceEq E Ξ G G fd fd q q ∧ ∃ y, ChoiceNormalises E Ξ G fd q y

theorem ValidEliminator.computable (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (w : ComputableSubst E Γ Δ σ) (hr : ReflectsInputs E Δ (F.subst σ)) :
    ComputableEliminator E Δ (F.subst σ) := by
  have .intro hF hl hc hq := h
  have ha := ComputableArgs.of_valid (a := F.args) w hF.args.params hF.args.inputs
  exact ⟨hF.args.block, ha, hl, hr.sectionAt hE w.target hF.args.block ha, fun s => by
    have hm := (hF.motives s).subst w
    rw [Eliminator.motiveType_subst] at hm
    exact hm, fun s c => by
    have hm := (hc s c).subst w
    rw [Eliminator.caseFnType_subst] at hm
    exact hm, fun hu s c => by
    have ⟨u, he, ht⟩ := hF.caseFnType hE hΓ (hq s c)
    have ht := ht.subst w
    rw [Eliminator.caseFnType_subst] at ht
    exact .intro (he.not.mpr hu) ht, fun s c j => by
    have hΞ := hF.args.ordinaryCtx hΓ s c
    have hh := (hq s c j).normal hE hΞ (w.liftN hE hΞ)
    rw [Ctor.ordinaryFieldTele_subst, IndArgs.recField_subst, Eliminator.wkN_subst] at hh
    exact hh⟩

namespace ComputableEliminator

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : ComputableEliminator E Γ F)
  (hi : ∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
  (hx : E[Γ] ⊩ x : F.args.ind s is)

include hE hΓ h hi hx

theorem typed : E[Γ] ⊢ F.apply s is x : motiveResult (F.motive s) is x :=
  .recr (F₁ := F) (F₂ := F) rfl rfl (fun p => (h.args.params p).typed)
    (fun i => (h.args.input hE hΓ h.block i).typed) rfl (fun i => (h.sections i).1.typed)
    (fun i => (h.sections i).2.typed) rfl h.allowed (fun t => (h.motives t).typed)
    (fun t c => (h.minors t c).typed) (fun t c j => (h.choices t c j).1)
    (fun i => (hi i).typed) hx.typed

theorem neutral (hl : (E.get F.args.head).block.LargeElim E) (hu : F.level ≠ .zero)
    (hs : ∀ c, ¬(E.get F.args.head).block.IsStructure E s c)
    (hw : E[Γ] ⊢ F.apply s is x whne) :
    E[Γ] ⊩ F.apply s is x : motiveResult (F.motive s) is x := by
  have hΞ i := ((h.block.inputArgs hE hΓ h.args.params i).1).snoc
    ⟨_, (h.args.input hE hΓ h.block i).typed⟩
  have ⟨_, _, hp, ha⟩ := h.args.reify hE hΓ h.block
  have ⟨_, hP⟩ := Fin.exists_forall fun i => (h.sections i).1.reify hE (hΞ i)
  have ⟨_, hh⟩ := Fin.exists_forall fun i => (h.sections i).2.reify hE (hΞ i)
  have ⟨_, hm⟩ := Fin.exists_forall fun t => (h.motives t).reify hE hΓ
  have ⟨_, hc⟩ := Fin.exists_forall fun t => Fin.exists_forall fun c => (h.minors t c).reify hE hΓ
  have ⟨_, hq⟩ := Fin.exists_forall fun t =>
    Fin.exists_forall fun c => Fin.exists_forall fun j => (h.choices t c j).2
  have ⟨_, hj⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
  have ⟨_, hn⟩ := hx.reify hE hΓ
  have ht := Computable.motiveResult (F := F) hE hΓ (h.motives s) hi hx
  exact (ht.decode hE hΓ).reflect hE hΓ
    (.recr hw hl hu hs hp ha hP hh hm hc hq hj hn ⟨_, ht.typed⟩)

end ComputableEliminator

end Metalean.Normalisation
