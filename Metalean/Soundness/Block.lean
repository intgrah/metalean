/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Judgment
import Metalean.Typing.InstLevel
import Metalean.Typing.Map

@[expose] public noncomputable section

namespace Metalean

open CategoryTheory

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig}

def Interprets (Δ : Ctx ζ ℓ 0 n) (pre : E₀.as ⟶ E.as) : Prop :=
  ∀ {m} {Γ : Ctx ζ₀ ℓ 0 m} {a b A : Expr ζ₀ ℓ m}, E₀[Γ] ⊢ a ≡ b : A →
    Judgment E Δ (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs)

theorem Interprets.context {pre : E₀.as ⟶ E.as} (j : Interprets Δ pre)
    {m} {Γ : Ctx ζ₀ ℓ 0 m} (h : E₀[Γ] ⊢ ok) :
    Context E Δ (Γ.map pre.sigs) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    exact .snoc ih (j ht)

structure Block (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι) : Prop where
  params : ∀ ls : Fin ι.nlevels → Level ℓ, Context E Δ I.params{ls}
  ordinaryTele : ∀ (ls : Fin ι.nlevels → Level ℓ) s c,
    Context E Δ (I.params ++ (I.ctors s c).ordinaryTele){ls}
  recursive : ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nrecFields),
    let C := I.ctors s c
    let F := C.recursive f
    let Θ := (I.params ++ C.ordinaryTele){ls} ++ F.tele{ls}
    Context E Δ Θ ∧ ∀ i, ∃ A, Judgment E Δ Θ (F.indices i){ls} (F.indices i){ls} A
  ordinary : ∀ {s c} (ls : Fin ι.nlevels → Level ℓ) (f : Fin (ι.ctors s c).nfields),
    let C := I.ctors s c
    let F := C.ordinary f
    let Θ := (I.params ++ C.ordinaryTeleAux f.val f.isLt.le){ls}
    Context E Δ Θ ∧ Judgment E Δ Θ F.type{ls} F.type{ls} (.sort F.level{ls})

theorem Block.ofMap {I : Inductive ζ₀ ι} {pre : E₀.as ⟶ E.as}
    (j : Interprets Δ pre) (h : InductiveWF E₀ I) : Block E Δ (I.map pre.sigs) := by
  have hp : E₀[I.params] ⊢ ok := by simpa using h.params.appendCtxWF .nil
  constructor
  · intro ls
    simpa [Inductive.map] using j.context (hp.instLevel ls)
  · intro ls s c
    have hw := ((h.ctors s c).ordinaryTeleAux _ le_rfl).appendCtxWF hp
    simpa [Inductive.map, Ctor.ordinaryTele] using j.context (hw.instLevel ls)
  · intro s c ls f
    have hc := h.ctors s c
    have r := hc.recursive f
    have hw := (r.tele.appendCtxWF ((hc.ordinaryTeleAux _ le_rfl).appendCtxWF hp)).instLevel ls
    constructor
    · simpa [Inductive.map, Ctor.map, RecField.map, Ctor.ordinaryTele] using j.context hw
    intro i
    have k := j ((r.indices i).instLevel ls)
    simp [Inductive.map, Ctor.map, RecField.map, Ctor.ordinaryTele] at k ⊢
    exact ⟨_, k⟩
  intro s c ls f
  have hc := h.ctors s c
  have hw := ((hc.ordinaryTeleAux f.val f.isLt.le).appendCtxWF hp).instLevel ls
  simpa [Inductive.map, Ctor.map, Field.map] using
    And.intro (j.context hw) (j ((hc.ordinary f).typeExact.instLevel ls))

end Metalean
