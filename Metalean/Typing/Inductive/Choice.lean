/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env

import Metalean.Meta.Judgement
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

judgement FieldElim.Rel {ζ : Sigs} (E : Env ζ) {ℓ : Nat}
    (R : ∀ {n}, Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → Eliminator ζ ℓ n ι → Eliminator ζ ℓ n ι →
    {d : FieldSig ι.toIndArity} → RecField ζ ℓ n d → RecField ζ ℓ n d →
    FieldElim ζ ℓ n d → FieldElim ζ ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd₁ fd₂ : RecField ζ ℓ n d}
  FieldElim.Rel E R Γ F₁ F₂ fd₁ fd₂ .skip .skip

  FieldElim.Rel E R (Γ.snoc t₁) (F₁.subst Subst.wk) (F₂.subst Subst.wk) b₁ b₂ q₁ q₂
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {t₁ t₂ u} {b₁ b₂ : RecField ζ ℓ (n + 1) d} {q₁ q₂}
  FieldElim.Rel E R Γ F₁ F₂ (.pi t₁ u b₁) (.pi t₂ u b₂) (.pi q₁) (.pi q₂)

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {s} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}
  FieldElim.Rel E R Γ F₁ F₂ (.leaf is₁) (.leaf is₂) .leaf .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {i} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n}
  FieldElim.Rel E R Γ F₁ F₂ (.input xs₁) (.input xs₂) .input .input

  ∀ i, FieldElim.Rel E R (Γ ++ (E.get η).block.inputTele ls ps₁ i)
    (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _)) (args₁ i) (args₂ i) (es₁ i) (es₂ i)
  (E.get η).block.RecAllowed E u
  ∀ s, R Γ (ms₁ s) (ms₂ s)
    ((Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, cs₁, qs₁⟩).motiveType s E)
  ∀ s c, R Γ (cs₁ s c) (cs₂ s c)
    ((Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, cs₁, qs₁⟩).caseFnType E s c)
  ∀ s c j,
    let G₁ := Eliminator.ofLiftings η ls ps₁
      (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, cs₁, qs₁⟩
    let G₂ := Eliminator.ofLiftings η ls ps₂
      (fun i => (args₂ i).interpret E (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, cs₂, qs₂⟩
    FieldElim.Rel E R (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps₁)
      (G₁.subst (Subst.wkN _)) (G₂.subst (Subst.wkN _))
      (G₁.args.recField E s c j) (G₂.args.recField E s c j) (qs₁ s c j) (qs₂ s c j)
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
    {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args₁ args₂ : (i : Fin κ.nnestables) → RecField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps₁ ps₂} {is₁ is₂ : Subst ζ ℓ (κ.nindices t) n} {u ms₁ ms₂ cs₁ cs₂ qs₁ qs₂ es₁ es₂}
  FieldElim.Rel E R Γ F₁ F₂
    (.nested η ls ps₁ args₁ is₁) (.nested η ls ps₂ args₂ is₂)
    (.nested ⟨u, ms₁, cs₁, qs₁⟩ es₁) (.nested ⟨u, ms₂, cs₂, qs₂⟩ es₂)

variable {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {d : FieldSig ι.toIndArity} {fd₁ fd₂ : RecField ζ ℓ m d} {q₁ q₂ : FieldElim ζ ℓ m d}

theorem ChoiceEq.substitution_congr (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {k p : Nat} {Ξ : Ctx ζ ι.nlevels 0 k} {ps : Subst ζ ι.nlevels ι.nparams k}
    {fd : RecField ζ ι.nlevels k d} {ξ : Subst ζ ℓ k m}
    {Θ : Ctx ζ ℓ 0 p} {ψ₁ ψ₂ : Subst ζ ℓ m p}
    (hd : RecFieldWF E (E.get F₁.args.head).block Ξ ps fd)
    (hξ : E[Γ] ⊢ ξ ⊣ Ξ{F₁.args.levels})
    (he : fd{F₁.args.levels}.subst ξ = fd₁)
    (h : ChoiceEq E Γ F₁ F₂ fd₁ fd₂ q₁ q₂)
    (hψ : E[Θ] ⊢ ψ₁ ≡ ψ₂ ⊣ Γ) :
    ChoiceEq E Θ (F₁.subst ψ₁) (F₂.subst ψ₂)
      (fd₁.subst ψ₁) (fd₂.subst ψ₂) (q₁.subst ψ₁) (q₂.subst ψ₂) := by
  induction h using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True) generalizing k p with
  | skip => exact .skip
  | leaf => exact .leaf
  | input => exact .input
  | @pi m Γ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ _ ih =>
    cases hd with
    | @pi _ _ _ t _ _ _ ht hb =>
      cases he
      have ht' := ht.instLevel F₁.args.levels
      have hdom := ht'.substitution hξ
      have hh := ih (hΓ.snoc ⟨_, hdom⟩) hb (SubstEq.lift ⟨_, ht'⟩ hξ) rfl
        (SubstEq.lift ⟨_, hdom⟩ hψ)
      exact .pi (by simpa using! hh)
  | @nested m Γ ι F₁ F₂ κ fields t θ ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ mins₁ mins₂
      qs₁ qs₂ es₁ es₂ _ hr hm hc _ ihe _ _ ihq =>
    cases hd with
    | @nested _ _ _ _ _ _ _ _ args us qs is hqs hargs _ _ =>
      cases he
      let ls := F₁.args.levels
      let ps₁ := Subst.comp qs{ls} ξ
      let G₁ := Eliminator.ofLiftings θ us{ls} ps₁
        (fun i => ((args i){ls}.subst (ξ.liftN _)).interpret E (F₁.subst (Subst.wkN _)) (es₁ i))
        ⟨u, ms₁, mins₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings θ us{ls} ps₂
        (fun i => (args₂ i).interpret E (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, mins₂, qs₂⟩
      have hB := (hE.entryWF θ).block
      have hp (i : Fin κ.nparams) : E[Γ] ⊢ ps₁ i : (E.get θ).block.paramType us{ls} ps₁ i := by
        simpa [ps₁] using! ((hqs i).instLevel ls).substitution hξ
      have hinputs (i : Fin κ.nnestables) := by
        have hΞ := hB.inputTele i hp
        have h := ihe i (hΞ.appendCtxWF hΓ) (hargs i) (hB.liftInput i hqs hξ) rfl (hψ.liftN hΞ)
        change ChoiceEq E (Θ ++ ((E.get θ).block.inputTele us{ls} ps₁ i).substN ψ₁ (κ.arity i))
          _ _ _ _ _ _ at h
        rw [Inductive.inputTele_subst (E.get θ).block us{ls} ps₁ i ψ₁] at h
        simp only [Eliminator.wkN_subst] at h
        exact h
      have hchoices (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) (i : Fin (κ.ctors s c).nrecFields) := by
        have hC := hB.ctors s c
        have hΩ := hC.ordinaryTele us{ls}
        have hξ' := (Inductive.paramSubstEq hp).liftN hΩ
        rw [← Ctx.instL_append] at hξ'
        have hΞ := hC.ordinaryFieldTele hp
        have h := ihq s c i
          (hΞ.appendCtxWF hΓ) (hC.recursive i) hξ' rfl (hψ.liftN hΞ)
        let l := (κ.ctors s c).nfields
        change ChoiceEq E
          (Θ ++ (((E.get θ).block.ctors s c).ordinaryFieldTele us{ls} ps₁).substN ψ₁ l) _ _
          ((G₁.args.recField E s c i).subst (ψ₁.liftN l))
          ((G₂.args.recField E s c i).subst (ψ₂.liftN l)) _ _ at h
        rw [Ctor.ordinaryFieldTele_subst ((E.get θ).block.ctors s c) us{ls} ps₁ ψ₁,
          IndArgs.recField_subst E G₁.args s c i ψ₁,
          IndArgs.recField_subst E G₂.args s c i ψ₂] at h
        simp only [Eliminator.wkN_subst] at h
        exact h
      exact .nested (fun i => by simpa using! hinputs i) hr
        (fun s => by simpa using! (hm s).substitution_congr hΓ hψ)
        (fun s c => by simpa using! (hc s c).substitution_congr hΓ hψ)
        (fun s c i => by
          have h := hchoices s c i
          simp [ls, ps₁, G₁, G₂, Subst.comp_assoc, IndArgs.recField,
            IndArgs.subst] at h ⊢
          simpa [Eliminator.ofLiftings, Subst.comp_assoc] using! h)
  | _ => trivial

end Metalean
