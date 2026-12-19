/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Inductive.Case
public import Metalean.Typing.Inductive.Iota

import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {F₁ F₂ : Eliminator ζ ℓ n ι} {us : Fin (ι.ctors s c).nrecFields → Level ℓ}

theorem Inductive.caseFnType_congr (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels) :
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i ≡ F₂.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels}) →
    E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E →
    (∀ j, PredicateEq E (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele
      F₁.args.levels F₁.args.params) (us j) (F₁.field E s c j) (F₂.field E s c j)) →
    E[Γ] ⊢ F₁.caseFnType E s c ≡ F₂.caseFnType E s c typ := by
  intro hp ha hm hf
  have hB := (hE.entryWF F₁.args.head).block
  have ht := hB.caseTele_congr hη hl hp hf
  have he := Eliminator.caseType_congr hE (ht.left.appendCtxWF hΓ) hη hl hp ha hm
  have ⟨_, h⟩ := ht.pi he
  exact .ofDefEq h

theorem Eliminator.caseFnType_congr (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    F₁.args.head = F₂.args.head →
    F₁.args.levels = F₂.args.levels →
    (∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)) →
    F₁.level = F₂.level →
    (∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E) →
    (∀ j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j)) →
    E[Γ] ⊢ F₁.caseFnType E s c ≡ F₂.caseFnType E s c typ := by
  intro hη hl hp hP hu hm hq
  exact Inductive.caseFnType_congr hE hΓ hη hl hp (fun i => (hP i).type) (hm s) fun j =>
    (Eliminator.field_congr hE hΓ s c j hη hl hp hP hu hm (hq j)).1

variable {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}

variable (hE : EnvWF E)
    (motive : ∀ {n}, Ctx ζ ℓ 0 n → Ctx ζ ℓ 0 n → ∀ {ι : IndSig},
      Eliminator ζ ℓ n ι → Eliminator ζ ℓ n ι → ∀ {d : FieldSig ι.toIndArity},
      RecField ζ ℓ n d → RecField ζ ℓ n d → FieldElim ζ ℓ n d → FieldElim ζ ℓ n d → Prop)
    (skip : ∀ {n} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
      {d : FieldSig ι.toIndArity} {fd₁ fd₂ : RecField ζ ℓ n d},
      motive Γ₁ Γ₂ F₁ F₂ fd₁ fd₂ .skip .skip)
    (leaf : ∀ {n} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
      {s : Fin ι.nsorts} {is₁ is₂ : Subst ζ ℓ (ι.nindices s) n},
      motive Γ₁ Γ₂ F₁ F₂ (.leaf is₁) (.leaf is₂) .leaf .leaf)
    (input : ∀ {n} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
      {i : Fin ι.nnestables} {xs₁ xs₂ : Subst ζ ℓ (ι.arity i) n},
      motive Γ₁ Γ₂ F₁ F₂ (.input xs₁) (.input xs₂) .input .input)
    (pi : ∀ {n} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
      {d : FieldSig ι.toIndArity} {t₁ t₂ u} {b₁ b₂ : RecField ζ ℓ (n + 1) d} {q₁ q₂},
      motive (Γ₁.snoc t₁) (Γ₂.snoc t₂) (F₁.subst Subst.wk) (F₂.subst Subst.wk) b₁ b₂ q₁ q₂ →
      motive Γ₁ Γ₂ F₁ F₂ (.pi t₁ u b₁) (.pi t₂ u b₂) (.pi q₁) (.pi q₂))
    (nested : ∀ {n} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι}
      {κ : IndArity} {fields} {t : Fin κ.nsorts} {η : Head ζ (.inductive ⟨κ, fields⟩)}
      {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
      {args₁ args₂ : (i : Fin κ.nnestables) → RecField ζ ℓ (n + κ.arity i) (ds i)}
      {ls ps₁ ps₂} {is₁ is₂ : Subst ζ ℓ (κ.nindices t) n} {u ms₁ ms₂ mins₁ mins₂ qs₁ qs₂ es₁ es₂},
      let G₁ := Eliminator.ofLiftings η ls ps₁
        (fun i => (args₁ i).interpret E (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, mins₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings η ls ps₂
        (fun i => (args₂ i).interpret E (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, mins₂, qs₂⟩
      E[Γ₁] ⊢ Subst.id ⊣ Γ₂ → E[Γ₂] ⊢ Subst.id ⊣ Γ₁ →
      (∀ i, motive (Γ₁ ++ (E.get η).block.inputTele ls ps₁ i)
        (Γ₂ ++ (E.get η).block.inputTele ls ps₂ i)
        (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
        (args₁ i) (args₂ i) (es₁ i) (es₂ i)) →
      (E.get η).block.RecAllowed E u →
      (∀ s, E[Γ₁] ⊢ G₁.motiveType s E ≡ G₂.motiveType s E typ) →
      (∀ s, E[Γ₁] ⊢ ms₁ s ≡ ms₂ s : G₁.motiveType s E) →
      (∀ s c, E[Γ₁] ⊢ G₁.caseFnType E s c ≡ G₂.caseFnType E s c typ) →
      (∀ s c, E[Γ₁] ⊢ mins₁ s c ≡ mins₂ s c : G₁.caseFnType E s c) →
      (∀ s c j, motive (Γ₁ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps₁)
        (Γ₂ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps₂)
        (G₁.subst (Subst.wkN _)) (G₂.subst (Subst.wkN _))
        (G₁.args.recField E s c j) (G₂.args.recField E s c j) (qs₁ s c j) (qs₂ s c j)) →
      motive Γ₁ Γ₂ F₁ F₂
        (.nested η ls ps₁ args₁ is₁) (.nested η ls ps₂ args₂ is₂)
        (.nested ⟨u, ms₁, mins₁, qs₁⟩ es₁) (.nested ⟨u, ms₂, mins₂, qs₂⟩ es₂))

include hE

include skip leaf input pi nested in
private theorem ChoiceEq.induction {d : FieldSig ι.toIndArity}
    {fd₁ fd₂ : RecField ζ ℓ n d} {q₁ q₂ : FieldElim ζ ℓ n d}
    {m : Nat} {Δ : Ctx ζ ι.nlevels 0 m} {ps : Subst ζ ι.nlevels ι.nparams m}
    {fd : RecField ζ ι.nlevels m d} {σ₁ σ₂ : Subst ζ ℓ m n}
    (hd : RecFieldWF E (E.get F₁.args.head).block Δ ps fd)
    (hΔ : E[Δ] ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hp₁ : Subst.comp ps{F₁.args.levels} σ₁ = F₁.args.params)
    (hp₂ : Subst.comp ps{F₁.args.levels} σ₂ = F₂.args.params)
    (hu : F₁.level = F₂.level)
    (hη : F₁.args.head = F₂.args.head)
    (hl : F₁.args.levels = F₂.args.levels)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (hP : ∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i))
    (hm : ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E)
    (hσ : E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Δ{F₁.args.levels})
    (h₁ : fd{F₁.args.levels}.subst σ₁ = fd₁)
    (h₂ : fd{F₁.args.levels}.subst σ₂ = fd₂)
    (e₁ : E[Γ] ⊢ Subst.id ⊣ Γ₂) (e₂ : E[Γ₂] ⊢ Subst.id ⊣ Γ)
    (h : ChoiceEq E Γ F₁ F₂ fd₁ fd₂ q₁ q₂) :
    motive Γ Γ₂ F₁ F₂ fd₁ fd₂ q₁ q₂ := by
  induction h using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True) generalizing m with
  | skip => exact skip
  | leaf => exact leaf
  | input => exact input
  | @pi n Γ ι F₁ F₂ d t₁ t₂ u b₁ b₂ q₁ q₂ hq ih =>
    cases hd with
    | @pi _ _ _ t _ _ _ ht hb =>
      cases h₁
      cases h₂
      have ht' := ht.instLevel F₁.args.levels
      have hdom := ht'.substitution_congr (hΔ.instLevel _) hσ
      let Θ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{F₁.args.levels}.subst σ₁)
      have ⟨e₁', e₂'⟩ := e₁.snoc_congr_id e₂ hdom
      exact pi (ih hb (hΔ.snoc ⟨_, ht⟩) (hΓ.snoc ⟨_, hdom.left⟩)
        (params_lift hp₁) (params_lift hp₂) hu hη hl
        (Defeq.params_wkN (Θ := Θ) hp)
        (PredicateEq.inputs_wkN (Θ := Θ) hP)
        (Defeq.motives_wkN (Θ := Θ) hm)
        (hσ.lift ⟨_, ht'⟩) rfl rfl e₁' e₂')
  | @nested n Γ ι F₁ F₂ κ fields t θ ds args₁ args₂ ls ps₁ ps₂ is₁ is₂ u ms₁ ms₂ mins₁ mins₂
      qs₁ qs₂ es₁ es₂ he hr hm' hc' hq' ihe _ _ ihq =>
    cases hd with
    | @nested _ _ _ _ _ _ η _ args us qs is hqs hargs hlevels hi =>
      cases h₁
      cases h₂
      let ls := F₁.args.levels
      have hqs' (p) : E[Γ] ⊢ Subst.comp qs{ls} σ₁ p ≡ Subst.comp qs{ls} σ₂ p :
          (E.get θ).block.paramType us{ls} (Subst.comp qs{ls} σ₁) p := by
        simpa using! ((hqs p).instLevel ls).substitution_congr (hΔ.instLevel _) hσ
      have hB := (hE.entryWF θ).block
      have hpar := paramSubstEq hqs'
      have h₀ := hB.paramClosedWF us{ls}
      have hΘ i := hB.inputTele i hqs
      have hΓ' i := (hB.inputTele i fun p => (hqs' p).left).appendCtxWF hΓ
      have hσ' i := hB.liftInput i hqs hσ
      have hargs' (i : Fin κ.nnestables) :=
        ((hargs i).interpret (he i) hE rfl ((hΘ i).appendCtxWF hΔ) (hΓ' i)
          (params_lift hp₁) (params_lift hp₂) hη hl
          (Defeq.params_wkN hp) (PredicateEq.inputs_wkN hP) hu
          (Defeq.motives_wkN hm) (hσ' i)).1
      let G₁ := Eliminator.ofLiftings θ us{ls} (Subst.comp qs{ls} σ₁)
        (fun i => ((args i){ls}.subst (σ₁.liftN _)).interpret E (F₁.subst (Subst.wkN _)) (es₁ i))
        ⟨u, ms₁, mins₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings θ us{ls} (Subst.comp qs{ls} σ₂)
        (fun i => ((args i){ls}.subst (σ₂.liftN _)).interpret E (F₂.subst (Subst.wkN _)) (es₂ i))
        ⟨u, ms₂, mins₂, qs₂⟩
      have hP' (i : Fin κ.nnestables) :
          PredicateEq E (Γ ++ (E.get θ).block.inputTele us{ls} G₁.args.params i)
            ((E.get θ).block.inputLevels i){us{ls}} (inputLifting G₁ i) (inputLifting G₂ i) := by
        have h := hargs' i
        rw [hlevels i, Level.inst_inst] at h
        exact h
      have hen (i : Fin κ.nnestables) := by
        have hΞ := (hB.inputs i).instLevel (Q := fun _ => True) us{ls} fun _ => trivial
        have ⟨e₁', e₂'⟩ := (hΞ.substN_congr h₀ hpar).append_id e₁ e₂
        exact ihe i (hargs i) ((hΘ i).appendCtxWF hΔ) (hΓ' i)
          (params_lift hp₁) (params_lift hp₂) hu hη hl
          (Defeq.params_wkN hp) (PredicateEq.inputs_wkN hP) (Defeq.motives_wkN hm)
          (hσ' i) rfl rfl e₁' e₂'
      have hqn (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) (j : Fin (κ.ctors s c).nrecFields) := by
        have hC := hB.ctors s c
        have hw := hC.ordinaryFieldTele fun p => (hqs' p).left
        have hΞ := hC.ordinaryTele us{ls}
        have hτ := hpar.liftN hΞ
        rw [← Ctx.instL_append] at hτ
        have ⟨e₁', e₂'⟩ := (hΞ.substN_congr h₀ hpar).append_id e₁ e₂
        exact ihq s c j (hC.recursive j) (hC.ordinaryCtx hB) (hw.appendCtxWF hΓ)
          (by simp [Eliminator.subst, IndArgs.subst, Eliminator.ofLiftings, ls])
          (by simp [Eliminator.subst, IndArgs.subst, Eliminator.ofLiftings, ls]) rfl rfl rfl
          (Defeq.params_wkN hqs') (PredicateEq.inputs_wkN hP')
          (Defeq.motives_wkN hm') hτ rfl rfl e₁' e₂'
      exact nested e₁ e₂ hen hr
        (fun _ => motiveType_congr hB rfl rfl rfl hqs' fun i => (hP' i).type) hm'
        (fun s c => Eliminator.caseFnType_congr hE hΓ s c rfl rfl hqs' hP' rfl hm' (hq' s c)) hc' hqn
  | _ => trivial

variable (hΓ : E[Γ] ⊢ ok) (hη : F₁.args.head = F₂.args.head)
    (hl : F₁.args.levels = F₂.args.levels)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (hP : ∀ i, PredicateEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i))
    (hu : F₁.level = F₂.level)
    (hm : ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E)
    (hq : ∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j))

include hΓ hη hl hp hP hu hm hq

include skip leaf input pi nested in
theorem Eliminator.choices_induction (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nrecFields) :
    motive
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j)
      (F₁.choices s c j) (F₂.choices s c j) := by
  have hB := (hE.entryWF F₁.args.head).block
  have hC := hB.ctors s c
  have hΔ := hC.ordinaryTele F₁.args.levels
  have hp' := paramSubstEq hp
  have hΘ := hΔ.substN_congr (hB.paramClosedWF _) hp'
  have hσ := hp'.liftN hΔ
  rw [← Ctx.instL_append] at hσ
  have ⟨e₁, e₂⟩ := hΘ.append_id (.id hΓ) (.id hΓ)
  refine (hq s c j).induction hE motive skip leaf input pi nested
    (hC.recursive j) (hC.ordinaryCtx hB) (hΘ.left.appendCtxWF hΓ)
    (by simp [Eliminator.subst, IndArgs.subst]) (by simp [Eliminator.subst, IndArgs.subst]) hu
    hη hl (Defeq.params_wkN hp) (PredicateEq.inputs_wkN hP) (Defeq.motives_wkN hm)
    hσ rfl (by unfold IndArgs.recField; rw [← hη, ← hl]; rfl) ?_ ?_
  · rw [← hη, ← hl]
    exact e₁
  · rw [← hη, ← hl]
    exact e₂

theorem Eliminator.choices_right :
    ∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params)
      (F₂.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₂.args.recField E s c j) (F₂.args.recField E s c j)
      (F₂.choices s c j) (F₂.choices s c j) :=
  choices_induction hE
    (fun {_} _ Γ {_} _ F {_} _ fd _ q => ChoiceEq E Γ F F fd fd q q)
    .skip .leaf .input (fun ih => .pi ih)
    (fun _ e₂ he hr htm hm htc hc hq => .nested he hr
      (fun s => by simpa using ((htm s).conv (hm s).right).substitution e₂)
      (fun s c => by simpa using ((htc s c).conv (hc s c).right).substitution e₂) hq)
    hΓ hη hl hp hP hu hm hq

end Metalean
