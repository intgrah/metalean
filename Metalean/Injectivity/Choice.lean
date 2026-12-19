/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Input
public import Metalean.Typing.Inductive.Choice

import Metalean.Typing.Env
import Metalean.Typing.InstLevel

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}

variable {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {d : FieldSig ι.toIndArity} {fd₁ fd₂ : RecField ζ ℓ m d} {q₁ q₂ : FieldElim ζ ℓ m d}

theorem FieldElim.Rel.eq (h : FieldElim.Rel E (fun {_} => Judgment E Δ) Γ F₁ F₂ fd₁ fd₂ q₁ q₂) :
    ChoiceEq E Γ F₁ F₂ fd₁ fd₂ q₁ q₂ := by
  induction h with
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr hm hc _ ie iq =>
    exact .nested ie hr (fun s => (hm s).eq) (fun s c => (hc s c).eq) iq

theorem FieldElim.Rel.substitution (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {k p : Nat} {Ξ : Ctx ζ ι.nlevels 0 k} {ps : Subst ζ ι.nlevels ι.nparams k}
    {fd : RecField ζ ι.nlevels k d} {ξ : Subst ζ ℓ k m}
    {Θ : Ctx ζ ℓ 0 p} {ψ : Subst ζ ℓ m p}
    (hd : RecFieldWF E (E.get F₁.args.head).block Ξ ps fd)
    (hξ : E[Γ] ⊢ ξ ⊣ Ξ{F₁.args.levels})
    (he : fd{F₁.args.levels}.subst ξ = fd₁)
    (h : FieldElim.Rel E (fun {_} => Judgment E Δ) Γ F₁ F₂ fd₁ fd₂ q₁ q₂)
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ψ i) ((Γ.get i).subst ψ)) :
    FieldElim.Rel E (fun {_} => Judgment E Δ) Θ (F₁.subst ψ) (F₂.subst ψ)
      (fd₁.subst ψ) (fd₂.subst ψ) (q₁.subst ψ) (q₂.subst ψ) := by
  induction h generalizing k p with
  | skip => exact .skip
  | leaf => exact .leaf
  | input => exact .input
  | @pi m Γ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ hq ih =>
    cases hd with
    | @pi _ _ _ t _ _ _ ht hb =>
      cases he
      have ht' := ht.instLevel F₁.args.levels
      have hdom := ht'.substitution hξ
      let Ψ : Ctx ζ ℓ m (m + 1) := .snoc .nil (t{F₁.args.levels}.subst ξ)
      have hΨ : TeleWF E (fun _ => True) Γ Ψ := .snoc .nil ⟨_, trivial, hdom⟩
      have hh := ih (hΓ.snoc ⟨_, hdom⟩) hb (SubstEq.lift ⟨_, ht'⟩ hξ) rfl (Judgment.liftN hΨ j)
      exact .pi (by simpa [Ψ, Ctx.substN, Subst.liftN] using! hh)
  | @nested m Γ ι F₁ F₂ κ fields t θ ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ mins₁ mins₂
      qs₁ qs₂ es₁ es₂ _ hr hm hc hq ihe ihq =>
    cases hd with
    | @nested _ _ _ _ _ _ _ _ args us qs is hqs hargs _ _ =>
      cases he
      let ls := F₁.args.levels
      let ps₁ := Subst.comp qs{ls} ξ
      have hB := (hE.entryWF θ).block
      have hp (i : Fin κ.nparams) : E[Γ] ⊢ ps₁ i : (E.get θ).block.paramType us{ls} ps₁ i := by
        simpa [ps₁] using! ((hqs i).instLevel ls).substitution hξ
      have hinputs (i : Fin κ.nnestables) := by
        have hΞ := hB.inputTele i hp
        have h := ihe i (hΞ.appendCtxWF hΓ) (hargs i) (hB.liftInput i hqs hξ) rfl (Judgment.liftN hΞ j)
        rw [Inductive.inputTele_subst (E.get θ).block us{ls} ps₁ i ψ] at h
        simp only [Eliminator.wkN_subst] at h
        exact h
      have hchoices (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) (i : Fin (κ.ctors s c).nrecFields) := by
        have hC := hB.ctors s c
        have hΩ := hC.ordinaryTele us{ls}
        have hξ' := (Inductive.paramSubstEq hp).liftN hΩ
        rw [← Ctx.instL_append] at hξ'
        have hΞ := hC.ordinaryFieldTele hp
        have h := ihq s c i
          (hΞ.appendCtxWF hΓ) (hC.recursive i) hξ' rfl (Judgment.liftN hΞ j)
        rw [Ctor.ordinaryFieldTele_subst ((E.get θ).block.ctors s c) us{ls} ps₁ ψ,
          IndArgs.recField_subst, IndArgs.recField_subst] at h
        simp only [Eliminator.wkN_subst] at h
        exact h
      exact .nested (fun i => by simpa using! hinputs i) hr
        (fun s => by simpa using! (hm s).substitution hΓ j)
        (fun s c => by simpa using! (hc s c).substitution hΓ j)
        (fun s c i => by
          have h := hchoices s c i
          simp [ls, ps₁, Subst.comp_assoc, IndArgs.recField, IndArgs.subst] at h ⊢
          simpa [Eliminator.ofLiftings, Subst.comp_assoc] using! h)

theorem FieldElim.Rel.choices_wkN {k : Nat} {Θ : Ctx ζ ℓ m (m + k)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (hq : ∀ s c j, FieldElim.Rel E (fun {_} => Judgment E Δ)
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields) :
    let G₁ := F₁.subst (Subst.wkN k)
    let G₂ := F₂.subst (Subst.wkN k)
    FieldElim.Rel E (fun {_} => Judgment E Δ) ((Γ ++ Θ) ++ ((E.get G₁.args.head).block.ctors s c).ordinaryFieldTele
      G₁.args.levels G₁.args.params)
      (G₁.subst (Subst.wkN _)) (G₂.subst (Subst.wkN _))
      (G₁.args.recField E s c j) (G₂.args.recField E s c j)
      (G₁.choices s c j) (G₂.choices s c j) := by
  intro G₁ G₂
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  have hΞ := hC.ordinaryFieldTele hp
  have hΩ := hC.ordinaryTele F₁.args.levels
  have hξ := (Inductive.paramSubstEq hp).liftN hΩ
  rw [← Ctx.instL_append] at hξ
  have h := FieldElim.Rel.substitution
    (F₁ := F₁.subst (Subst.wkN (ι.ctors s c).nfields))
    (fd₁ := F₁.args.recField E s c j)
    hE (hΞ.appendCtxWF hΓ)
    (hC.recursive j) hξ rfl (hq s c j) (Judgment.liftN hΞ (Judgment.var_wkN hΓ Θ))
  simp only [Ctor.ordinaryFieldTele_subst, IndArgs.recField_subst, Eliminator.wkN_subst] at h
  exact h

end Metalean
