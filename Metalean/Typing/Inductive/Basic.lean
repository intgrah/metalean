/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Typing.InstLevel
public import Metalean.Typing.Telescope

import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps ps₁ ps₂ : Subst ζ ℓ ι.nparams n}
  {is is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}

open Inductive

theorem Inductive.paramSubstEq :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢ ps₁ ≡ ps₂ ⊣ I.params{ls} :=
  (I.forall_paramSubst ls (Defeq E Γ)).mpr

theorem Inductive.IdxWF.instLevel {ℓ' : Nat} (h : I.IdxWF E Γ s ls ps is)
    (ls' : Param ℓ → Level ℓ') :
    I.IdxWF E Γ{ls'} s ls{ls'} ps{ls'} is{ls'} := by
  intro i
  simpa using (h i).instLevel ls'

theorem InductiveWF.paramClosedWF {ℓ : Nat} (hB : InductiveWF E I) (ls : Fin ι.nlevels → Level ℓ) :
    E[I.params{ls}] ⊢ ok :=
  hB.params.ctxWF.instLevel ls

theorem InductiveWF.indexTele (hB : InductiveWF E I)
    (hps : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) :
    TeleWF E (fun _ => True) Γ (I.indexTele ls s ps) :=
  ((hB.indices s).instLevel ls fun _ => trivial).substitution (paramSubstEq hps).left

theorem InductiveWF.inputTele (hB : InductiveWF E I) (i : Fin ι.nnestables)
    (hps : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) :
    TeleWF E (fun _ => True) Γ (I.inputTele ls ps i) :=
  ((hB.inputs i).instLevel ls fun _ => trivial).substitution (paramSubstEq hps).left

theorem InductiveWF.liftInput {ℓ' : Nat} {Ξ : Ctx ζ ℓ' 0 m} {us : Fin ι.nlevels → Level ℓ'}
    {qs : Subst ζ ℓ' ι.nparams m} {vs : Param ℓ' → Level ℓ} {σ₁ σ₂ : Subst ζ ℓ m n}
    (hB : InductiveWF E I) (i : Fin ι.nnestables)
    (hqs : ∀ p, E[Ξ] ⊢ qs p : I.paramType us qs p)
    (hσ : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Ξ{vs}) :
    E[Γ ++ I.inputTele us{vs} (Subst.comp qs{vs} σ₁) i] ⊢
      σ₁.liftN (ι.arity i) ≡ σ₂.liftN (ι.arity i) ⊣ (Ξ ++ I.inputTele us qs i){vs} := by
  have h := hσ.liftN ((hB.inputTele i hqs).instLevel (Q := fun _ => True) vs fun _ => trivial)
  rw [← Ctx.instL_append, Inductive.inputTele_instL, Inductive.inputTele_subst] at h
  exact h

theorem Inductive.paramType_isType (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ q : Fin ι.nparams, q < p → E[Γ] ⊢ ps q : I.paramType ls ps q) →
    E[Γ] ⊢ I.paramType ls ps p typ := by
  intro hps
  simpa [Inductive.paramType] using TeleWF.entry_isType_nil (hB.paramClosedWF ls).teleWF p.val p.isLt
    fun q hq => by
      simpa [Inductive.paramType] using
        hps ⟨q, by omega⟩ (by simpa [Fin.lt_def] using hq)

theorem Inductive.indexType_isType (hidx : TeleWF E (fun _ => True) I.params (I.indices s))
    (i : Fin (ι.nindices s)) :
    E[Γ] ⊢ ok →
    (∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) →
    (∀ j : Fin (ι.nindices s), j < i → E[Γ] ⊢ is j : I.indexType ls s ps is j) →
    E[Γ] ⊢ I.indexType ls s ps is i typ := by
  intro hΓ hps his
  have hΔ : TeleWF E (fun _ => True) Γ (I.indexTele ls s ps) :=
    (hidx.instLevel ls fun _ => trivial).substitution (paramSubstEq hps).left
  have h := TeleWF.entry_isType hΔ i
    (fun v => by rw [Expr.subst_id]; exact hΓ.var v)
    (by simpa using his)
  simpa using h

theorem Inductive.paramType_congr (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢ I.paramType ls ps₁ p ≡ I.paramType ls ps₂ p typ := by
  intro hps
  have ⟨_, h⟩ := (paramSubstEq hps).get p (hB.paramClosedWF ls)
  rw [← Ctx.get_instL, I.paramType_eq_get_subst, I.paramType_eq_get_subst] at h
  exact .ofDefEq h

theorem Inductive.paramType_congrLt (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ q, E[Γ] ⊢ ps₁ q : I.paramType ls ps₁ q) →
    (∀ q, q < p → E[Γ] ⊢ ps₁ q ≡ ps₂ q : I.paramType ls ps₁ q) →
    E[Γ] ⊢ I.paramType ls ps₁ p ≡ I.paramType ls ps₂ p typ := by
  intro ht hp
  let ps₃ := fun q => if q < p then ps₂ q else ps₁ q
  have he : I.paramType ls ps₃ p = I.paramType ls ps₂ p := by
    unfold paramType
    apply congrArg (Expr.subst · _)
    funext q
    exact ite_eq_left q.isLt
  rw [← he]
  apply paramType_congr hB
  intro q
  unfold ps₃
  split
  · exact hp q ‹_›
  · exact ht q

theorem Inductive.indexSubstEq :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ Fin.append ps₁ is₁ ≡ Fin.append ps₂ is₂ ⊣ (I.params ++ I.indices s){ls} := by
  intro hps his
  exact (I.forall_argSubst ls (Defeq E Γ)).mpr ⟨hps, his⟩

theorem Inductive.indexType_congr (hB : InductiveWF E I) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ I.indexType ls s ps₁ is₁ i ≡ I.indexType ls s ps₂ is₂ i typ := by
  intro hps his
  have hΘ := (hB.indices s).appendCtxWF hB.params.ctxWF
  have ⟨_, h⟩ := (indexSubstEq hps his).get (i.natAdd ι.nparams) (hΘ.instLevel ls)
  rw [← Ctx.get_instL, I.indexType_eq_get_subst, I.indexType_eq_get_subst] at h
  exact .ofDefEq h

theorem Inductive.indexType_congrLt (hB : InductiveWF E I) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ j, E[Γ] ⊢ is₁ j : I.indexType ls s ps₁ is₁ j) →
    (∀ j, j < i → E[Γ] ⊢ is₁ j ≡ is₂ j : I.indexType ls s ps₁ is₁ j) →
    E[Γ] ⊢ I.indexType ls s ps₁ is₁ i ≡ I.indexType ls s ps₂ is₂ i typ := by
  intro hp ht hi
  let is₃ := fun j => if j < i then is₂ j else is₁ j
  have he : I.indexType ls s ps₂ is₃ i = I.indexType ls s ps₂ is₂ i := by
    unfold indexType
    apply congrArg (Expr.subst · _)
    apply congrArg (Fin.append ps₂)
    funext j
    exact ite_eq_left j.isLt
  rw [← he]
  apply indexType_congr hB i hp
  intro j
  unfold is₃
  split
  · exact hi j ‹_›
  · exact ht j

theorem Inductive.paramType_conv (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢ ps₂ p : I.paramType ls ps₂ p :=
  fun hps => (paramType_congr hB p hps).conv (hps p).right

theorem Inductive.indexType_conv (hB : InductiveWF E I) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ is₂ i : I.indexType ls s ps₂ is₂ i :=
  fun hps his => (indexType_congr hB i hps his).conv (his i).right

theorem InductiveWF.inputTele_congr (hB : InductiveWF E I) (i : Fin ι.nnestables) :
    E[Γ] ⊢ Subst.id ⊣ Γ →
    E[Γ] ⊢ ps₁ ≡ ps₂ ⊣ I.params{ls} →
    E[Γ ++ I.inputTele ls ps₁ i] ⊢ Subst.id ⊣ Γ ++ I.inputTele ls ps₂ i ∧
    E[Γ ++ I.inputTele ls ps₂ i] ⊢ Subst.id ⊣ Γ ++ I.inputTele ls ps₁ i := by
  intro hΓ hp
  have hΘ := (hB.inputs i).instLevel (Q := fun _ => True) ls fun _ => trivial
  exact (hΘ.substN_congr (hB.paramClosedWF ls) hp).append_id hΓ hΓ

theorem Defeq.params_wkN {k : Nat} {Θ : Ctx ζ ℓ n (n + k)} :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    ∀ p, E[Γ ++ Θ] ⊢ (ps₁.comp (Subst.wkN k)) p ≡ (ps₂.comp (Subst.wkN k)) p :
      I.paramType ls (ps₁.comp (Subst.wkN k)) p := by
  intro hp p
  simpa [Subst.comp] using Defeq.subst_renames (Subst.renames_wkN Θ) (hp p)

theorem Subst.Renames.liftN {k : Nat} {Γ₁ : Ctx ζ ℓ 0 m} (Θ : Ctx ζ ℓ m (m + k))
    {σ : Subst ζ ℓ m n} :
    Subst.Renames Γ₁ Γ σ →
    Subst.Renames (Γ₁ ++ Θ) (Γ ++ Θ.substN σ k) (σ.liftN k) := by
  intro hσ
  induction Θ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Θ t ih => exact ih.lift

variable {a₁ a₂ : IndArgs ζ ℓ n ι}

theorem Defeq.inputs_wkN {k : Nat} {Θ : Ctx ζ ℓ n (n + k)} :
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    ∀ i, E[(Γ ++ Θ) ++ (E.get a₁.head).block.inputTele a₁.levels (a₁.subst (Subst.wkN k)).params i] ⊢
      (a₁.subst (Subst.wkN k)).inputs i ≡ (a₂.subst (Subst.wkN k)).inputs i :
        .sort ((E.get a₁.head).block.inputLevels i){a₁.levels} := by
  intro ha i
  have hw := (Subst.renames_wkN (Γ := Γ) Θ).liftN ((E.get a₁.head).block.inputTele a₁.levels a₁.params i)
  simpa [IndArgs.subst] using Defeq.subst_renames hw (ha i)

theorem Defeq.inputs_right (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels) :
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p) →
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) →
    ∀ i, E[Γ ++ (E.get a₂.head).block.inputTele a₂.levels a₂.params i] ⊢
      a₂.inputs i : .sort ((E.get a₂.head).block.inputLevels i){a₂.levels} := by
  intro hp ha i
  have hB := (hE.entryWF a₁.head).block
  have h := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
  simpa [← hη, ← hl] using (ha i).right.substitution h.2

end Metalean
