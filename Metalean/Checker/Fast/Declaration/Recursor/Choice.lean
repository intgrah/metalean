/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Declaration.Recursor.Linearisation
public import Metalean.Injectivity.Inversion

import Metalean.Strengthening.Basic

@[expose] public section

namespace Metalean.Checker.Fast.FRecursor.Elimination

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {ι : IndSig}

structure Congr (r : Elimination ζ ℓ m) (E : Env ζ) (Γ₁ Γ₂ : Ctx ζ ℓ 0 n)
    (ρ₁ ρ₂ : Subst ζ ℓ m n) : Prop where
  motive : ∀ S s (h : r.motivePos S s < m) ⦃t₁ t₂⦄,
    E[Γ₁] ⊢ ρ₁ ⟨r.motivePos S s, h⟩ : t₁ →
    E[Γ₂] ⊢ ρ₂ ⟨r.motivePos S s, h⟩ : t₂ →
    E[Γ₁] ⊢ ρ₁ ⟨r.motivePos S s, h⟩ ≡ ρ₂ ⟨r.motivePos S s, h⟩ : t₁
  minor : ∀ i t, r.minor i = some t → ∀ ⦃t₁ t₂⦄,
    E[Γ₁] ⊢ t.subst ρ₁ : t₁ →
    E[Γ₂] ⊢ t.subst ρ₂ : t₂ →
    E[Γ₁] ⊢ t.subst ρ₁ ≡ t.subst ρ₂ : t₁

variable {r : Elimination ζ ℓ m} {ρ₁ ρ₂ : Subst ζ ℓ m n}

private theorem wkN {j : Nat} {Θ₁ Θ₂ : Ctx ζ ℓ n (n + j)} {x₁ x₂ : Expr ζ ℓ n}
    (hE : E ⊢ ok) (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hΘ₁ : E[Γ₁ ++ Θ₁] ⊢ ok) (hΘ₂ : E[Γ₂ ++ Θ₂] ⊢ ok)
    (h : ∀ ⦃t₁ t₂⦄, E[Γ₁] ⊢ x₁ : t₁ → E[Γ₂] ⊢ x₂ : t₂ → E[Γ₁] ⊢ x₁ ≡ x₂ : t₁)
    {t₁ t₂ : Expr ζ ℓ (n + j)}
    (hx₁ : E[Γ₁ ++ Θ₁] ⊢ x₁.wkN j : t₁) (hx₂ : E[Γ₂ ++ Θ₂] ⊢ x₂.wkN j : t₂) :
    E[Γ₁ ++ Θ₁] ⊢ x₁.wkN j ≡ x₂.wkN j : t₁ := by
  have ⟨_, h₁⟩ := Defeq.infer_wkN hE hΓ₁ hΘ₁ hx₁
  have ⟨_, h₂⟩ := Defeq.infer_wkN hE hΓ₂ hΘ₂ hx₂
  exact (h h₁ h₂).wkN.retype hE hΘ₁ hx₁

theorem Congr.wkN {j : Nat} {Θ₁ Θ₂ : Ctx ζ ℓ n (n + j)}
    (h : Congr r E Γ₁ Γ₂ ρ₁ ρ₂) (hE : E ⊢ ok) (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hΘ₁ : E[Γ₁ ++ Θ₁] ⊢ ok) (hΘ₂ : E[Γ₂ ++ Θ₂] ⊢ ok) :
    Congr r E (Γ₁ ++ Θ₁) (Γ₂ ++ Θ₂) (ρ₁.comp (.wkN j)) (ρ₂.comp (.wkN j)) := by
  have hw (x : Expr ζ ℓ n) : x.subst (Subst.wkN j) = x.wkN j := (Expr.wkN_eq_subst x j).symm
  constructor
  · intro S s hp t₁ t₂ h₁ h₂
    simp only [Subst.comp, hw] at h₁ h₂ ⊢
    exact Elimination.wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ (h.motive S s hp) h₁ h₂
  intro i t ht t₁ t₂ h₁ h₂
  simp only [← Expr.subst_subst, hw] at h₁ h₂ ⊢
  exact Elimination.wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂ (h.minor i t ht) h₁ h₂

section

variable {idx : Nat} {u : Level ℓ} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
  {cs₁ cs₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
  {qs₁ qs₂ : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
    FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
  (hq₁ : r.Block ρ₁ idx (ι := ι) ⟨u, ms₁, cs₁, qs₁⟩)
  (hq₂ : r.Block ρ₂ idx (ι := ι) ⟨u, ms₂, cs₂, qs₂⟩)
  (hρ : Congr r E Γ₁ Γ₂ ρ₁ ρ₂) {t₁ t₂ : Expr ζ ℓ n}

include hq₁ hq₂ hρ

theorem Block.motive_congr (s : Fin ι.nsorts) :
    E[Γ₁] ⊢ ms₁ s : t₁ →
    E[Γ₂] ⊢ ms₂ s : t₂ →
    E[Γ₁] ⊢ ms₁ s ≡ ms₂ s : t₁ := by
  have ⟨S, hS⟩ := hq₁.source
  have ⟨h, he₁⟩ := hq₁.motive hS s
  have ⟨_, he₂⟩ := hq₂.motive hS s
  rw [he₁, he₂]
  exact fun h₁ h₂ => hρ.motive S s.val h h₁ h₂

theorem Block.minor_congr (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    E[Γ₁] ⊢ cs₁ s c : t₁ →
    E[Γ₂] ⊢ cs₂ s c : t₂ →
    E[Γ₁] ⊢ cs₁ s c ≡ cs₂ s c : t₁ := by
  have ⟨S, hS⟩ := hq₁.source
  have ⟨t, ht, he₁⟩ := hq₁.minor hS s c
  have ⟨_, ht', he₂⟩ := hq₂.minor hS s c
  cases ht.symm.trans ht'
  rw [he₁, he₂]
  exact fun h₁ h₂ => hρ.minor _ _ ht h₁ h₂

end

theorem Choice.congr {p : Nat} {d : FieldSig ι.toIndArity} {B : Inductive ζ ι}
    {F₁ F₂ F' : Eliminator ζ ℓ n ι} {Δ : Ctx ζ ι.nlevels 0 p}
    {fd : PosField ζ ι.nlevels p d} {ps : Subst ζ ι.nlevels ι.nparams p}
    {fd₁ fd' : PosField ζ ℓ n d} {fq : Frontend.Traversal} {q₁ q₂ q' : FieldElim ζ ℓ n d}
    {ls : Fin ι.nlevels → Level ℓ} {σ₁ σ₂ : Subst ζ ℓ p n}
    (hE : E ⊢ ok) (hd : E[Δ] ⊢[B; ps] fd pos)
    (hΓ₁ : E[Γ₁] ⊢ ok) (hΓ₂ : E[Γ₂] ⊢ ok)
    (hσ₁ : E[Γ₁] ⊢ σ₁ ⊣ Δ{ls}) (hσ₂ : E[Γ₂] ⊢ σ₂ ⊣ Δ{ls})
    (he : fd{ls}.subst σ₁ = fd₁) :
    r.Choice ρ₁ fq q₁ →
    r.Choice ρ₂ fq q₂ →
    Congr r E Γ₁ Γ₂ ρ₁ ρ₂ →
    E[Γ₁] ⊢ [F₁; fd₁] q₁ ≡ [F'; fd'] q' →
    E[Γ₂] ⊢ [F₂; fd{ls}.subst σ₂] q₂ ≡ [F₂; fd{ls}.subst σ₂] q₂ →
    E[Γ₁] ⊢ [F₁; fd₁] q₁ ≡ [F₂; fd{ls}.subst σ₂] q₂ := by
  intro hq₁ hq₂ hρ h₁ h₂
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
              (hρ.wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂) h₂)
  | @nested n Γ₁ ι F₁ F' κ fields t η ds args₁ args' us ps₁ ps' is₁ is' v ms₁ ms' mins₁ mins'
      qs₁ qs' es₁ es' _ hr hm₁ hc₁ _ ihe _ _ ihq =>
    cases hd with
    | @nested p Δ _ _ _ _ _ _ args vs params is hp ha _ _ =>
      cases he
      cases hq₁ with
      | nested hqs₁ ha₁ hes₁ =>
        cases hq₂ with
        | nested hqs₂ ha₂ hes₂ =>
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
              have hi := hes₂ i
              rw [Option.some.inj ((ha₂ i).symm.trans (ha₁ i))] at hi
              exact ihe i (ha i) hΘ₁ hΘ₂ hs₁ hs₂ rfl (hes₁ i) hi
                (hρ.wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂) (he₂ i)
            have ⟨S, hS⟩ := hqs₁.source
            have hl := hqs₁.level.trans hqs₂.level.symm
            cases hl
            exact .nested he hr
              (fun s => hqs₁.motive_congr hqs₂ hρ s (hm₁ s).left (hm₂ s))
              (fun s c => hqs₁.minor_congr hqs₂ hρ s c (hc₁ s c).left (hc₂ s c))
              (fun s c j => by
                have hC := hB.ctors s c
                have hΔ := hC.ordinaryTele vs{ls}
                have hs₁ := (Inductive.paramSubstEq (hp' hσ₁)).liftN hΔ
                have hs₂ := (Inductive.paramSubstEq (hp' hσ₂)).liftN hΔ
                rw [← Ctx.instL_append] at hs₁ hs₂
                have hΘ₁ := (hC.ordinaryFieldTele (hp' hσ₁)).appendCtxWF hΓ₁
                have hΘ₂ := (hC.ordinaryFieldTele (hp' hσ₂)).appendCtxWF hΓ₂
                have ⟨q, hh, hf₁⟩ := hqs₁.choice hS s c j
                have ⟨_, hh', hf₂⟩ := hqs₂.choice hS s c j
                cases hh.symm.trans hh'
                exact ihq s c j (hC.positive j) hΘ₁ hΘ₂ hs₁ hs₂ rfl hf₁ hf₂
                  (hρ.wkN hE hΓ₁ hΓ₂ hΘ₁ hΘ₂) (hq₂ s c j))
  | _ => trivial

theorem Block.congr {Γ : Ctx ζ ℓ 0 n} {F₁ F₂ : Eliminator ζ ℓ n ι} {idx : Nat}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels) :
    r.Block ρ₁ idx F₁.blockElim →
    r.Block ρ₂ idx F₂.blockElim →
    Congr r E Γ Γ ρ₁ ρ₂ →
    (∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p) →
    (∀ p, E[Γ] ⊢ F₂.args.params p :
      (E.get F₂.args.head).block.paramType F₂.args.levels F₂.args.params p) →
    (∀ s c j,
      E[Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels
        F₁.args.params] ⊢
      [F₁.subst (Subst.wkN _); F₁.args.posField E s c j] F₁.choices s c j ≡
      [F₁.subst (Subst.wkN _); F₁.args.posField E s c j] F₁.choices s c j) →
    (∀ s c j,
      E[Γ ++ ((E.get F₂.args.head).block.ctors s c).ordinaryFieldTele F₂.args.levels
        F₂.args.params] ⊢
      [F₂.subst (Subst.wkN _); F₂.args.posField E s c j] F₂.choices s c j ≡
      [F₂.subst (Subst.wkN _); F₂.args.posField E s c j] F₂.choices s c j) →
    ∀ s c j,
      E[Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels
        F₁.args.params] ⊢
      [F₁.subst (Subst.wkN _); F₁.args.posField E s c j] F₁.choices s c j ≡
      [F₂.subst (Subst.wkN _); F₂.args.posField E s c j] F₂.choices s c j := by
  intro hq₁ hq₂ hρ hp₁ hp₂ h₁ h₂ s c j
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  rw [← hη, ← hl] at hp₂
  have hΔ := hC.ordinaryTele F₁.args.levels
  have hs₁ := (Inductive.paramSubstEq hp₁).liftN hΔ
  have hs₂ := (Inductive.paramSubstEq hp₂).liftN hΔ
  rw [← Ctx.instL_append] at hs₁ hs₂
  have hΘ₁ := (hC.ordinaryFieldTele hp₁).appendCtxWF hΓ
  have hΘ₂ := (hC.ordinaryFieldTele hp₂).appendCtxWF hΓ
  have ⟨S, hS⟩ := hq₁.source
  have ⟨q, hh, hf₁⟩ := hq₁.choice hS s c j
  have ⟨_, hh', hf₂⟩ := hq₂.choice hS s c j
  cases hh.symm.trans hh'
  have h := h₂ s c j
  unfold IndArgs.posField at h ⊢
  rw [← hη, ← hl] at h ⊢
  exact Choice.congr hE (hC.positive j) hΘ₁ hΘ₂ hs₁ hs₂ rfl hf₁ hf₂
    (hρ.wkN hE hΓ hΓ hΘ₁ hΘ₂) (h₁ s c j) h

end Metalean.Checker.Fast.FRecursor.Elimination
