/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.UnsafeFast.Instantiate
public import Metalean.Injectivity.Inversion

import Metalean.Strengthening.Basic

@[expose] public section

namespace Metalean.Checker.UnsafeFast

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

variable {q : FBlockElim}

theorem FFieldElim.Denotes.congr {p : Nat} {d : FieldSig ι.toIndArity} {B : Inductive ζ ι}
    {F₁ F₂ F' : Eliminator ζ ℓ n ι} {Δ : Ctx ζ ι.nlevels 0 p}
    {fd : PosField ζ ι.nlevels p d} {ps : Subst ζ ι.nlevels ι.nparams p}
    {fd₁ fd' : PosField ζ ℓ n d} {fq : FFieldElim} {q₁ q₂ q' : FieldElim ζ ℓ n d}
    {ls : Fin ι.nlevels → Level ℓ} {σ₁ σ₂ : Subst ζ ℓ p n}
    (hE : EnvWF E) (hd : E[Δ] ⊢[B; ps] fd pos)
    (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hσ₁ : E[Γ₁] ⊢ σ₁ ⊣ Δ{ls}) (hσ₂ : E[Γ₂] ⊢ σ₂ ⊣ Δ{ls})
    (he : fd{ls}.subst σ₁ = fd₁) :
    FFieldElim.Denotes u xs₁ ys₁ fq q₁ →
    FFieldElim.Denotes u xs₂ ys₂ fq q₂ →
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
            exact .pi (ih hb hΘ₁ hΘ₂ (SubstEq.lift ⟨_, hty⟩ hσ₁)
              (SubstEq.lift ⟨_, hty⟩ hσ₂) rfl hq₁ hq₂
              (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hx) (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hy) h₂)
  | @nested n Γ₁ ι F₁ F' κ fields t η ds args₁ args' us ps₁ ps' is₁ is' v ms₁ ms' mins₁ mins'
      qs₁ qs' es₁ es' _ hr hm₁ hc₁ _ ihe _ _ ihq =>
    cases hd with
    | @nested p Δ _ _ _ _ _ _ args vs params is hp ha _ _ =>
      cases he
      cases hq₁ with
      | nested _ hqs₁ hes₁ =>
        cases hq₂ with
        | nested _ hqs₂ hes₂ =>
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
              exact ihe i (ha i) hΘ₁ hΘ₂ hs₁ hs₂ rfl (hes₁ i) (hes₂ i)
                (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hx) (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hy) (he₂ i)
            have .intro hb₁ hms₁ hcs₁ hf₁ := hqs₁
            have .intro _ hms₂ hcs₂ hf₂ := hqs₂
            exact .nested he hr
              (fun s => by
                have ht₁ := (hm₁ s).left
                have ht₂ := hm₂ s
                rw [← hms₁ s] at ht₁
                rw [← hms₂ s] at ht₂
                simpa [hms₁ s, hms₂ s] using hx (hb₁.motive s) ht₁ ht₂)
              (fun s c => by
                have ht₁ := (hc₁ s c).left
                have ht₂ := hc₂ s c
                rw [← hcs₁ s c] at ht₁
                rw [← hcs₂ s c] at ht₂
                simpa [hcs₁ s c, hcs₂ s c] using hy (hb₁.minor s c) ht₁ ht₂)
              (fun s c j => by
                have hC := hB.ctors s c
                have hΔ := hC.ordinaryTele vs{ls}
                have hs₁ := (Inductive.paramSubstEq (hp' hσ₁)).liftN hΔ
                have hs₂ := (Inductive.paramSubstEq (hp' hσ₂)).liftN hΔ
                rw [← Ctx.instL_append] at hs₁ hs₂
                have hΘ₁ := (hC.ordinaryFieldTele (hp' hσ₁)).appendCtxWF hΓ₁
                have hΘ₂ := (hC.ordinaryFieldTele (hp' hσ₂)).appendCtxWF hΓ₂
                exact ihq s c j (hC.positive j) hΘ₁ hΘ₂ hs₁ hs₂ rfl (hf₁ s c j) (hf₂ s c j)
                  (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hx) (wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ hy) (hq₂ s c j))
  | _ => trivial

theorem FBlockElim.Denotes.congr {Γ : Ctx ζ ℓ 0 n} {F₁ F₂ : Eliminator ζ ℓ n ι}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels) :
    FBlockElim.Denotes u xs₁ ys₁ q F₁.motive F₁.minor F₁.choices →
    FBlockElim.Denotes u xs₂ ys₂ q F₂.motive F₂.minor F₂.choices →
    (∀ i ⦃t₁ t₂⦄, E[Γ] ⊢ xs₁ i : t₁ → E[Γ] ⊢ xs₂ i : t₂ → E[Γ] ⊢ xs₁ i ≡ xs₂ i : t₁) →
    (∀ i ⦃t₁ t₂⦄, E[Γ] ⊢ ys₁ i : t₁ → E[Γ] ⊢ ys₂ i : t₂ → E[Γ] ⊢ ys₁ i ≡ ys₂ i : t₁) →
    (∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ p, E[Γ] ⊢ F₂.args.params p :
      (E.get F₂.args.head).block.paramType F₂.args.levels F₂.args.params p) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₁.subst (Subst.wkN _))
      (F₁.args.posField E s c j) (F₁.args.posField E s c j) (F₁.choices s c j) (F₁.choices s c j)) →
    (∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels F₂.args.params)
      (F₂.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₂.args.posField E s c j) (F₂.args.posField E s c j) (F₂.choices s c j) (F₂.choices s c j)) →
    ∀ s c j, ChoiceEq E
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
      (F₁.args.posField E s c j) (F₂.args.posField E s c j) (F₁.choices s c j) (F₂.choices s c j) := by
  intro hq₁ hq₂ hx hy hp₁ hp₂ h₁ h₂ s c j
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  rw [← hη, ← hl] at hp₂
  have hΔ := hC.ordinaryTele F₁.args.levels
  have hs₁ := (Inductive.paramSubstEq hp₁).liftN hΔ
  have hs₂ := (Inductive.paramSubstEq hp₂).liftN hΔ
  rw [← Ctx.instL_append] at hs₁ hs₂
  have hΘ₁ := (hC.ordinaryFieldTele hp₁).appendCtxWF hΓ
  have hΘ₂ := (hC.ordinaryFieldTele hp₂).appendCtxWF hΓ
  have .intro _ _ _ hf₁ := hq₁
  have .intro _ _ _ hf₂ := hq₂
  have h := h₂ s c j
  unfold IndArgs.posField at h ⊢
  rw [← hη, ← hl] at h ⊢
  exact FFieldElim.Denotes.congr hE (hC.positive j) hΘ₁ hΘ₂ hs₁ hs₂ rfl (hf₁ s c j) (hf₂ s c j)
    (wkN hE hΓ hΓ hΘ₁ hΘ₂ hx) (wkN hE hΓ hΓ hΘ₁ hΘ₂ hy) (h₁ s c j) h

end Metalean.Checker.UnsafeFast
