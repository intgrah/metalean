/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Instantiate
public import Metalean.Injectivity.Inversion

import Metalean.Strengthening
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {u : Level ℓ} {xs₁ xs₂ : Fin m → Expr ζ ℓ n} {ys₁ ys₂ : Fin k → Expr ζ ℓ n}

private theorem wkN {j : Nat} {Θ₁ Θ₂ : Ctx ζ ℓ n (n + j)}
    (hE : EnvWF E) (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hΘ₁ : E[Γ₁ ++ Θ₁] ⊢ ok) (hΘ₂ : E[Γ₂ ++ Θ₂] ⊢ ok) :
    (∀ i ⦃t₁ t₂⦄, E[Γ₁] ⊢ xs₁ i : t₁ → E[Γ₂] ⊢ xs₂ i : t₂ → E[Γ₁] ⊢ xs₁ i ≡ xs₂ i : t₁) →
    ∀ i ⦃t₁ t₂⦄,
    E[Γ₁ ++ Θ₁] ⊢ (xs₁ i).wkN j : t₁ →
    E[Γ₂ ++ Θ₂] ⊢ (xs₂ i).wkN j : t₂ →
    E[Γ₁ ++ Θ₁] ⊢ (xs₁ i).wkN j ≡ (xs₂ i).wkN j : t₁ := by
  intro h i t₁ t₂ hx₁ hx₂
  have ⟨_, h₁⟩ := Defeq.infer_wkN hE hΓ₁ hΘ₁ hx₁
  have ⟨_, h₂⟩ := Defeq.infer_wkN hE hΓ₂ hΘ₂ hx₂
  exact ((h i h₁ h₂).wkN).retype hE hΘ₁ hx₁

theorem eq_of_lookup {i : Nat} {x₁ x₂ t₁ t₂ : Expr ζ ℓ n}
    (h₁ : (Array.ofFn xs₁)[i]? = some x₁) (h₂ : (Array.ofFn xs₂)[i]? = some x₂) :
    (∀ j ⦃t₁ t₂⦄, E[Γ₁] ⊢ xs₁ j : t₁ → E[Γ₂] ⊢ xs₂ j : t₂ → E[Γ₁] ⊢ xs₁ j ≡ xs₂ j : t₁) →
    E[Γ₁] ⊢ x₁ : t₁ →
    E[Γ₂] ⊢ x₂ : t₂ →
    E[Γ₁] ⊢ x₁ ≡ x₂ : t₁ := by
  rw [Array.getElem?_ofFn] at h₁ h₂
  split at h₁
  next hi =>
    rw [dite_eq_left hi] at h₂
    rw [← Option.some.inj h₁, ← Option.some.inj h₂]
    exact fun h ha hb => h ⟨i, hi⟩ ha hb
  next => contradiction

variable {q : FChoices} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
  {cs₁ cs₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {qs₁ qs₂ : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nrecFields) →
    FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}

private theorem FChoices.Denotes.pair (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (j : Fin (ι.ctors s c).nrecFields) :
    FChoices.Denotes u (Array.ofFn xs₁) (Array.ofFn ys₁) q ms₁ cs₁ qs₁ →
    FChoices.Denotes u (Array.ofFn xs₂) (Array.ofFn ys₂) q ms₂ cs₂ qs₂ →
    ∃ fq, FChoice.Denotes u (Array.ofFn fun i => (xs₁ i).wkN (ι.ctors s c).nfields)
      (Array.ofFn fun i => (ys₁ i).wkN (ι.ctors s c).nfields) fq (qs₁ s c j) ∧
      FChoice.Denotes u (Array.ofFn fun i => (xs₂ i).wkN (ι.ctors s c).nfields)
        (Array.ofFn fun i => (ys₂ i).wkN (ι.ctors s c).nfields) fq (qs₂ s c j) := by
  intro (.intro _ _ hf₁ hq₁) (.intro _ _ hf₂ hq₂)
  have he := Array.ofFn_inj (Option.some.inj ((hf₁ s c).symm.trans (hf₂ s c)))
  have h := hq₁ s c j
  rw [he] at h
  simp only [Array.map_ofFn, Function.comp_def] at h hq₂
  exact ⟨_, h, hq₂ s c j⟩

theorem FChoice.Denotes.congr {p : Nat} {d : FieldSig ι.toIndArity} {B : Inductive ζ ι}
    {F₁ F₂ F' : Eliminator ζ ℓ n ι} {Δ : Ctx ζ ι.nlevels 0 p}
    {fd : RecField ζ ι.nlevels p d} {ps : Subst ζ ι.nlevels ι.nparams p}
    {fd₁ fd' : RecField ζ ℓ n d} {fq : FChoice} {q₁ q₂ q' : FieldElim ζ ℓ n d}
    {ls : Fin ι.nlevels → Level ℓ} {σ₁ σ₂ : Subst ζ ℓ p n}
    (hE : EnvWF E) (hd : RecFieldWF E B Δ ps fd)
    (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hσ₁ : E[Γ₁] ⊢ σ₁ ⊣ Δ{ls}) (hσ₂ : E[Γ₂] ⊢ σ₂ ⊣ Δ{ls})
    (he : fd{ls}.subst σ₁ = fd₁) :
    FChoice.Denotes u (Array.ofFn xs₁) (Array.ofFn ys₁) fq q₁ →
    FChoice.Denotes u (Array.ofFn xs₂) (Array.ofFn ys₂) fq q₂ →
    (∀ i ⦃t₁ t₂⦄, E[Γ₁] ⊢ xs₁ i : t₁ → E[Γ₂] ⊢ xs₂ i : t₂ → E[Γ₁] ⊢ xs₁ i ≡ xs₂ i : t₁) →
    (∀ i ⦃t₁ t₂⦄, E[Γ₁] ⊢ ys₁ i : t₁ → E[Γ₂] ⊢ ys₂ i : t₂ → E[Γ₁] ⊢ ys₁ i ≡ ys₂ i : t₁) →
    ChoiceEq E Γ₁ F₁ F' fd₁ fd' q₁ q' →
    ChoiceEq E Γ₂ F₂ F₂ (fd{ls}.subst σ₂) (fd{ls}.subst σ₂) q₂ q₂ →
    ChoiceEq E Γ₁ F₁ F₂ fd₁ (fd{ls}.subst σ₂) q₁ q₂ := by
  intro hq₁ hq₂ hx hy h₁ h₂
  induction h₁ using ChoiceEq.rec (motive_1 := fun {_} _ _ _ _ _ => True)
      generalizing p fq with
  | skip =>
    cases hq₁
    cases hq₂
    exact .skip
  | leaf =>
    cases hd with
    | leaf =>
      cases he
      cases hq₁
      cases hq₂
      exact .leaf
  | input =>
    cases hd with
    | input =>
      cases he
      cases hq₁
      cases hq₂
      exact .input
  | @pi n Γ₁ ι F₁ F' d t₁ t' v b₁ b' q₁ q' _ ih =>
    cases hd with
    | @pi _ _ _ t _ _ _ ht hb =>
      cases he
      cases hq₁ with
      | pi hq₁ =>
        cases hq₂ with
        | pi hq₂ =>
          cases h₂ with
          | pi h₂ =>
            have hty := ht.instLevel ls
            let Θ₁ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{ls}.subst σ₁)
            let Θ₂ : Ctx ζ ℓ n (n + 1) := .snoc .nil (t{ls}.subst σ₂)
            have hΘ₁ : E[Γ₁ ++ Θ₁] ⊢ ok := hΓ₁.snoc ⟨_, hty.substitution hσ₁⟩
            have hΘ₂ : E[Γ₂ ++ Θ₂] ⊢ ok := hΓ₂.snoc ⟨_, hty.substitution hσ₂⟩
            simp only [Array.map_ofFn, Function.comp_def] at hq₁ hq₂
            exact .pi (ih hb hΘ₁ hΘ₂ (SubstEq.lift ⟨_, hty⟩ hσ₁)
              (SubstEq.lift ⟨_, hty⟩ hσ₂) rfl hq₁ hq₂
              (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hx) (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hy) h₂)
  | @nested n Γ₁ ι F₁ F' κ fields t η ds args₁ args' us ps₁ ps' is₁ is' v ms₁ ms' mins₁ mins'
      qs₁ qs' es₁ es' _ hr hm₁ hc₁ _ ihe _ _ ihq =>
    cases hd with
    | @nested p Δ _ _ _ _ _ _ args vs params is hp ha _ _ =>
      cases he
      cases hq₁ with
      | @nested _ _ _ _ _ _ _ _ a b fq fqs _ _ _ _ hqs₁ hes₁ =>
        generalize hfe : FChoice.nested a b fq (Array.ofFn fqs) = fq' at hq₂
        cases hq₂ with
        | skip => cases hfe
        | nested hqs₂ hes₂ =>
          obtain ⟨rfl, rfl, rfl, he⟩ := FChoice.nested.inj hfe
          obtain rfl := Array.ofFn_inj he
          cases h₂ with
          | nested he₂ _ hm₂ hc₂ hq₂ =>
            have hB := (hE.entryWF η).block
            have hp' {Γ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ p n} (hσ : E[Γ] ⊢ σ ⊣ Δ{ls})
                (i : Fin κ.nparams) :
                E[Γ] ⊢ Subst.comp params{ls} σ i :
                  (E.get η).block.paramType vs{ls} (Subst.comp params{ls} σ) i := by
              simpa using! ((hp i).instLevel ls).substitution hσ
            have he (i : Fin κ.nnestables) := by
              have hs₁ := hB.liftInput i hp hσ₁
              have hs₂ := hB.liftInput i hp hσ₂
              have hΘ₁ := (hB.inputTele i (hp' hσ₁)).appendCtxWF hΓ₁
              have hΘ₂ := (hB.inputTele i (hp' hσ₂)).appendCtxWF hΓ₂
              have h₁ := hes₁ i
              have h₂ := hes₂ i
              simp only [Array.map_ofFn, Function.comp_def] at h₁ h₂
              exact ihe i (ha i) hΘ₁ hΘ₂ hs₁ hs₂ rfl h₁ h₂
                (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hx) (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hy) (he₂ i)
            have .intro hms₁ hcs₁ _ _ := hqs₁
            have .intro hms₂ hcs₂ _ _ := hqs₂
            exact .nested he hr
              (fun s => eq_of_lookup (hms₁ s) (hms₂ s) hx (hm₁ s).left (hm₂ s))
              (fun s c => eq_of_lookup (hcs₁ s c) (hcs₂ s c) hy (hc₁ s c).left (hc₂ s c))
              (fun s c j => by
                have hC := hB.ctors s c
                have hΔ := hC.ordinaryTele vs{ls}
                have hs₁ := (Inductive.paramSubstEq (hp' hσ₁)).liftN hΔ
                have hs₂ := (Inductive.paramSubstEq (hp' hσ₂)).liftN hΔ
                rw [← Ctx.instL_append] at hs₁ hs₂
                have hΘ₁ := (hC.ordinaryFieldTele (hp' hσ₁)).appendCtxWF hΓ₁
                have hΘ₂ := (hC.ordinaryFieldTele (hp' hσ₂)).appendCtxWF hΓ₂
                have ⟨_, h₁, h₂⟩ := hqs₁.pair s c j hqs₂
                exact ihq s c j (hC.recursive j) hΘ₁ hΘ₂ hs₁ hs₂ rfl h₁ h₂
                  (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hx) (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hy) (hq₂ s c j))
  | _ => trivial

theorem FChoices.Denotes.congr {Γ : Ctx ζ ℓ 0 n} {F₁ F₂ : Eliminator ζ ℓ n ι}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels) :
    FChoices.Denotes u (Array.ofFn xs₁) (Array.ofFn ys₁) q F₁.motive F₁.minor F₁.choices →
    FChoices.Denotes u (Array.ofFn xs₂) (Array.ofFn ys₂) q F₂.motive F₂.minor F₂.choices →
    (∀ i ⦃t₁ t₂⦄, E[Γ] ⊢ xs₁ i : t₁ → E[Γ] ⊢ xs₂ i : t₂ → E[Γ] ⊢ xs₁ i ≡ xs₂ i : t₁) →
    (∀ i ⦃t₁ t₂⦄, E[Γ] ⊢ ys₁ i : t₁ → E[Γ] ⊢ ys₂ i : t₂ → E[Γ] ⊢ ys₁ i ≡ ys₂ i : t₁) →
    (∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ p, E[Γ] ⊢ F₂.args.params p :
      (E.get F₂.args.head).block.paramType F₂.args.levels F₂.args.params p) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₁.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₁.args.recField E s c j) (F₁.choices s c j) (F₁.choices s c j)) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params)
      (F₂.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₂.args.recField E s c j) (F₂.args.recField E s c j) (F₂.choices s c j) (F₂.choices s c j)) →
    ∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.recField E s c j) (F₂.args.recField E s c j) (F₁.choices s c j) (F₂.choices s c j) := by
  intro hq₁ hq₂ hx hy hp₁ hp₂ h₁ h₂ s c j
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  rw [← hη, ← hl] at hp₂
  have hΔ := hC.ordinaryTele F₁.args.levels
  have hs₁ := (Inductive.paramSubstEq hp₁).liftN hΔ
  have hs₂ := (Inductive.paramSubstEq hp₂).liftN hΔ
  rw [← Ctx.instL_append] at hs₁ hs₂
  have hΘ₁ := (hC.ordinaryFieldTele hp₁).appendCtxWF hΓ
  have hΘ₂ := (hC.ordinaryFieldTele hp₂).appendCtxWF hΓ
  have ⟨_, hd₁, hd₂⟩ := hq₁.pair s c j hq₂
  have h := h₂ s c j
  unfold IndArgs.recField at h ⊢
  rw [← hη, ← hl] at h ⊢
  exact FChoice.Denotes.congr hE (hC.recursive j) hΘ₁ hΘ₂ hs₁ hs₂ rfl hd₁ hd₂
    (wkN hE hΓ hΓ hΘ₁ hΘ₂ hx) (wkN hE hΓ hΓ hΘ₁ hΘ₂ hy) (h₁ s c j) h

end Metalean.Checker.Fast
