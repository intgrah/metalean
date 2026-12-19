/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Motive

import Metalean.Meta.Judgement
import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {d : FieldSig ι.toIndArity}
  {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d} {σ : Subst ζ ℓ n m}

mutual

judgement ValidEliminator (E : Env ζ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι → Prop where

  ValidMotives E Γ F
  (E.get F.args.head).block.RecAllowed E F.level
  ∀ s c, E[Γ] ⊨ F.minor s c : F.caseFnType E s c
  ∀ s c j, ValidChoice E
    (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
    (F.subst (Subst.wkN _)) (F.args.recField E s c j) (F.choices s c j)
  ──────────────────── intro {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
  ValidEliminator E Γ F

judgement ValidChoice (E : Env ζ) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → RecField ζ ℓ n d → FieldElim ζ ℓ n d → Prop where

  E[Γ] ⊨ fd.type F.args : .sort (fd.level E (E.get F.args.head).block F.args.levels)
  ──────────────────── skip {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d}
  ValidChoice E Γ F fd .skip

  E[Γ] ⊨ t : .sort u
  ValidChoice E (Γ.snoc t) (F.subst Subst.wk) b q
  ──────────────────── pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t u} {b : RecField ζ ℓ (n + 1) d} {q}
  ValidChoice E Γ F (.pi t u b) (.pi q)

  ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i
  ──────────────────── leaf {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {s : Fin ι.nsorts} {is : Subst ζ ℓ (ι.nindices s) n}
  ValidChoice E Γ F (.leaf is) .leaf

  ∀ j, E[Γ] ⊨ xs j : (E.get F.args.head).block.inputType F.args.levels F.args.params i xs j
  ──────────────────── input {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {i : Fin ι.nnestables} {xs : Subst ζ ℓ (ι.arity i) n}
  ValidChoice E Γ F (.input xs) .input

  ∀ i, ValidChoice E (Γ ++ (E.get η).block.inputTele ls ps i)
    (F.subst (Subst.wkN _)) (args i) (es i)
  ValidEliminator E Γ (Eliminator.ofLiftings η ls ps
    (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es i)) ⟨u, ms, cs, qs⟩)
  ∀ i, E[Γ] ⊨ is i : (E.get η).block.indexType ls t ps is i
  ──────────────────── nested {n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields} {t : Fin κ.nsorts} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → RecField ζ ℓ (n + κ.arity i) (ds i)}
    {ls : Fin κ.nlevels → Level ℓ} {ps : Subst ζ ℓ κ.nparams n}
    {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es}
  ValidChoice E Γ F (.nested η ls ps args is) (.nested ⟨u, ms, cs, qs⟩ es)

end

theorem ValidChoice.normal (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok)
    (h : ValidChoice E Γ F fd q) (w : ComputableSubst E Γ Δ σ) :
    ChoiceEq E Δ (F.subst σ) (F.subst σ) (fd.subst σ) (fd.subst σ) (q.subst σ) (q.subst σ) ∧
    ∃ q', ChoiceNormalises E Δ (F.subst σ) (fd.subst σ) (q.subst σ) q' := by
  induction h using ValidChoice.rec
    (motive_1 := fun {n} Γ {ι} G _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, E[Γ] ⊨ ok → ComputableSubst E Γ Δ σ →
      let K := G.subst σ
      (∀ s, ∃ y, E[Δ] ⊢ K.motive s ⇓ y : K.motiveType s E) ∧
      (∀ s c, ∃ y, E[Δ] ⊢ K.minor s c ⇓ y : K.caseFnType E s c) ∧
      ∀ s c j,
        let Θ := ((E.get K.args.head).block.ctors s c).ordinaryFieldTele K.args.levels K.args.params
        let H := K.subst (Subst.wkN _)
        let fd := K.args.recField E s c j
        let q := K.choices s c j
        ChoiceEq E (Δ ++ Θ) H H fd fd q q ∧ ∃ y, ChoiceNormalises E (Δ ++ Θ) H fd q y)
    generalizing m with
  | intro hM _ hc _ ih hΓ w =>
    exact ⟨fun s => by simpa using! ((hM.motives s).subst w).reify hE w.target,
      fun s c => by simpa using! ((hc s c).subst w).reify hE w.target,
      fun s c j => by
        have hΘ := hM.args.ordinaryCtx hΓ s c
        have h := ih s c j hΘ (w.liftN hE hΘ)
        rw [Ctor.ordinaryFieldTele_subst, IndArgs.recField_subst, Eliminator.wkN_subst] at h
        exact h⟩
  | skip => exact ⟨.skip, .skip, .skip⟩
  | pi ht _ ih =>
    have ⟨he, q', hq⟩ := ih (.snoc hΓ ⟨_, ht⟩) (w.lift hE (ht.subst w))
    exact ⟨.pi (by simpa using he), .pi q', .pi (by simpa using hq)⟩
  | leaf => exact ⟨.leaf, .leaf, .leaf⟩
  | input => exact ⟨.input, .input, .input⟩
  | nested _ hG _ ihe ihG =>
    have .intro hM hr _ _ := hG
    have hargs i := by
      have hΘ := hM.args.inputCtx hΓ i
      have h := ihe i hΘ (w.liftN hE hΘ)
      rw [Inductive.inputTele_subst, Eliminator.wkN_subst] at h
      exact h
    have h := ihG hΓ w
    dsimp only at h
    rw [Eliminator.ofLiftings_subst] at h
    simp only [RecField.interpret_subst, Eliminator.wkN_subst] at h
    have ⟨hm, hc, hq⟩ := h
    have ⟨_, hm⟩ := Fin.exists_forall hm
    have ⟨_, hc⟩ := Fin.exists_forall fun s => Fin.exists_forall (hc s)
    have ⟨_, hn⟩ := Fin.exists_forall fun s =>
      Fin.exists_forall fun c => Fin.exists_forall fun j => (hq s c j).2
    have ⟨_, he⟩ := Fin.exists_forall fun i => (hargs i).2
    exact ⟨.nested (fun i => (hargs i).1) hr
        (fun s => (hm s).typed) (fun s c => (hc s c).typed) (fun s c j => (hq s c j).1),
      _, .nested hr hm hc hn he⟩

end Metalean.Normalisation
