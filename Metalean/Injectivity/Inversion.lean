/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Fundamental
public import Metalean.Typing.Env

import Metalean.Typing.Structure

@[expose] public section

namespace Metalean

open scoped Domain

section Prefix

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {a b A : Expr ζ ℓ m}

theorem interpret_prefix {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE : E ⊢ ok) (pre : Env.Prefix E₀ E) :
    (Domain.model Δ pre).Sound ∧
    ∀ {ι} (η : Head ζ₀ (.inductive ι)), Block E Δ (E.get (η.map pre.sigs)).block := by
  have hp : Interpretation.Prefix (ℓ := ℓ) (fun Γ a A => E[Γ] ⊨[Δ] a : A) pre := by
    apply Interpretation.Prefix.of_earlier hE
    intro ζ₁ E₁ p h₁ h
    exact ⟨fun _ ht => (Domain.soundness hE p (h.block h₁)).term ht, h.block h₁⟩
  exact ⟨Domain.soundness hE pre hp.block, hp.block⟩

theorem sound (hE : E ⊢ ok) (h : E[Γ] ⊢ a ≡ b : A) : E[Γ] ⊨[Δ] a ≡ b : A := by
  simpa [Domain.model, Interpretation.comap] using (interpret_prefix (Δ := Δ) hE .refl).1 h

end Prefix

noncomputable section Identity

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n}

def reflectVars (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Val ζ ℓ n n →𝒄 Val ζ ℓ n n :=
  .ofFun fun ρ i => project E Γ (name E Γ (Γ.get i) (.var i))
    (E[Γ; Subst.id; ρ]⟦Γ.get i⟧, pack (.ne (.var i)))

def valuation (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Val ζ ℓ n n :=
  ContinuousHom.leastFix (reflectVars E Γ)

def value (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : Expr ζ ℓ n) : V ζ ℓ n :=
  E[Γ; Subst.id; valuation E Γ]⟦a⟧

namespace Domain

scoped notation3:max E:max (noWs) "[" Γ "]⟦" a "⟧" => value E Γ a

end Domain

theorem valuation_eq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (i : Fin n) :
    valuation E Γ i = project E Γ (name E Γ (Γ.get i) (.var i))
      (E[Γ]⟦Γ.get i⟧, pack (.ne (.var i))) :=
  congrFun (ContinuousHom.leastFix_eq (reflectVars E Γ)) i

theorem admissible (hΓ : E[Γ] ⊢ ok) : E[Γ] ⊨[valuation E Γ] Subst.id ⊣ Γ := by
  refine ⟨hΓ, hΓ, .id hΓ, fun i => ?_⟩
  rw [Expr.subst_id, valuation_eq]
  exact project_idempotent ..

theorem value_eq (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A) :
    E[Γ]⟦a⟧ = E[Γ]⟦b⟧ :=
  (sound hE he).agrees (admissible hΓ).refl

theorem typeValue_eq (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B typ) :
    E[Γ]⟦A⟧ = E[Γ]⟦B⟧ := by
  induction he using Relation.TransGen.trans_induction_on with
  | single he =>
    have ⟨_, he⟩ := he
    exact value_eq hE hΓ he
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Identity

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.sort_inj (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level ℓ}
    (h : E[Γ] ⊢ .sort l₁ ≡ .sort l₂ typ) : l₁ = l₂ := by
  simpa [value, eval_eq E Γ (.sort _), evaluate] using congrArg unpack (typeValue_eq hE hΓ h)

theorem TypeEq.forallE_inj
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ →
    E[Γ] ⊢ t₁ ≡ t₂ typ ∧ E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ ∧ E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' typ := by
  intro hE hΓ h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp only [value, eval_pi, pi, Expr.subst_id, Subst.lift_id, unpack_pack, Layer.pi.injEq] at e
  have ⟨hd, hc, _⟩ := e
  exact piName_inj h.left h.right congr(Expr.forallE $hd $hc)

theorem TypeEq.ind_head {ι₁ ι₂ : IndSig} {a₁ : IndArgs ζ ℓ n ι₁} {a₂ : IndArgs ζ ℓ n ι₂}
    {s₁ : Fin ι₁.nsorts} {s₂ : Fin ι₂.nsorts}
    {is₁ : Subst ζ ℓ (ι₁.nindices s₁) n} {is₂ : Subst ζ ℓ (ι₂.nindices s₂) n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ a₁.ind s₁ is₁ ≡ a₂.ind s₂ is₂ typ) :
    ι₁ = ι₂ ∧ HEq a₁.head a₂.head ∧ HEq s₁ s₂ := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp only [value, IndArgs.ind, eval_eq E Γ (.ind ..), evaluate, inductiveCode,
    IndArgs.subst_id, Subst.comp_id, unpack_pack, Layer.ind.injEq] at e
  have ⟨rfl, hb, hs, _⟩ := e
  have hh := congrArg IndArgs.head (eq_of_heq hb)
  exact ⟨rfl, heq_of_eq hh, hs⟩

theorem TypeEq.ind_inj {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {as₁ as₂ : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ind η s ls₁ ps₁ as₁ is₁ ≡ .ind η s ls₂ ps₂ as₂ is₂ typ →
    ls₁ = ls₂ ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ ps₁ p) ∧
      (∀ i, E[Γ ++ (E.get η).block.inputTele ls₁ ps₁ i] ⊢ as₁ i ≡ as₂ i :
        .sort ((E.get η).block.inputLevels i){ls₁}) ∧
      ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls₁ s ps₁ is₁ i := by
  intro hE hΓ h
  let a₁ : IndArgs ζ ℓ n ι := ⟨η, ls₁, ps₁, as₁⟩
  let a₂ : IndArgs ζ ℓ n ι := ⟨η, ls₂, ps₂, as₂⟩
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp only [value, eval_eq E Γ (.ind ..), evaluate, inductiveCode, IndArgs.subst_id,
    Subst.comp_id, unpack_pack, Layer.ind.injEq, heq_eq_eq, true_and] at e
  have ⟨hb, hi, _⟩ := e
  have ht : indName E Γ a₁ s is₁ = indName E Γ a₂ s is₂ :=
    congr(IndArgs.ind $hb s $hi)
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  have ⟨hargs, hi⟩ := indName_inj hE hΓ ht h₁ h₂
  exact ⟨hargs.levels, hargs.params, hargs.inputs, hi⟩

theorem Defeq.ind_inj {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {as₁ as₂ : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {X : Expr ζ ℓ n} :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ind η s ls₁ ps₁ as₁ is₁ ≡ .ind η s ls₂ ps₂ as₂ is₂ : X →
    ls₁ = ls₂ ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ ps₁ p) ∧
      (∀ i, E[Γ ++ (E.get η).block.inputTele ls₁ ps₁ i] ⊢ as₁ i ≡ as₂ i :
        .sort ((E.get η).block.inputLevels i){ls₁}) ∧
      ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls₁ s ps₁ is₁ i := by
  intro hE hΓ h
  let a : IndArgs ζ ℓ n ι := ⟨η, ls₁, ps₁, as₁⟩
  exact (TypeEq.ofDefEq ((Defeq.ind_result (a₂ := a) h.left).conv h)).ind_inj hE hΓ

theorem TypeEq.quot_inj
    {η : Head ζ .init_quot} {l₁ l₂ : Level ℓ} {α α' r r' : Expr ζ ℓ n} :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quot η l₁ α r ≡ .quot η l₂ α' r' typ →
    l₁ = l₂ ∧ E[Γ] ⊢ α ≡ α' : .sort l₁ ∧ E[Γ] ⊢ r ≡ r' : Quot.relType α := by
  intro hE hΓ h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp only [value, eval_eq E Γ (.quot ..), evaluate, Expr.subst_id, unpack_pack,
    Layer.quot.injEq, true_and] at e
  have ⟨hu, ha, hr⟩ := e
  exact quotName_inj h.left h.right congr(Expr.quot η $hu $ha $hr)

variable {e e₁ e₂ t₁ t₂ : Expr ζ ℓ n}

theorem Defeq.uniqTy :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e : t₁ →
    E[Γ] ⊢ e : t₂ →
    E[Γ] ⊢ t₁ ≡ t₂ typ := by
  intro hE hΓ h₁ h₂
  induction h₁.generation with
  | var ht => exact ht.trans h₂.var_inv.symm
  | sort ht => exact ht.trans h₂.sort_inv.symm
  | const ht => exact ht.trans h₂.const_inv.symm
  | @ind _ _ _ a₁ a₂ s is₁ is₂ _ ht hη hl =>
    rw [hη, hl] at ht
    exact ht.trans (Defeq.ind_result (a₂ := a₂) h₂).symm
  | ctor ht _ _ _ _ _ _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.ctor_result.symm
  | @proj _ _ ι₁ a₁ _ s₁ c₁ f₁ _ _ _ _ _ hc₁ hf₁ ht₁ _ _ _ _ hm₁ _ _ ih =>
    cases h₂.generation with
    | @proj _ _ ι₂ a₂ _ s₂ c₂ f₂ _ _ _ _ _ hc₂ hf₂ ht₂ _ _ _ _ hm₂ _ _ =>
      have hA := ih hΓ hm₁.right hm₂.right
      have ⟨rfl, hη, hs⟩ := TypeEq.ind_head hE hΓ hA
      obtain rfl := eq_of_heq hs
      obtain rfl := hc₁.ctor_unique c₂
      obtain rfl := CtorSig.Field.index_injective (hf₁.trans hf₂.symm)
      have hm := hm₁.trans (hA.symm.conv hm₂.symm)
      have he := eq_of_heq hη
      simp only [IndArgs.ind, ← he] at hA
      have ⟨hl, hp, ha, _⟩ := hA.ind_inj hE hΓ
      have ht := hc₁.projectionType_congr (a₁ := a₁) (a₂ := a₂)
        hE (.id hΓ) f₁ ⟨he, hl, hp, ha⟩ hm
      exact ht₁.trans (ht.trans ht₂.symm)
  | recr ht _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres =>
    exact (ht.trans (.ofDefEq hres)).trans h₂.recr_result.symm
  | quot ht => exact ht.trans h₂.quot_inv.symm
  | quotMk ht hα hr => exact (ht.trans (.ofDefEq (.quotDF hα hr))).trans h₂.quotMk_inv.symm
  | quotLift ht _ _ hβ => exact (ht.trans (.ofDefEq hβ)).trans h₂.quotLift_inv.symm
  | quotInd ht _ _ _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.quotInd_inv.symm
  | app ht hf ha _ ih =>
    have ⟨_, _, hf₂, _, ht₂⟩ := h₂.app_inv
    have hc := ((ih hΓ hf hf₂).forallE_inj hE hΓ).2.1
    exact ht.trans ((hc.substitution (SubstEq.extend (by simpa using ha) (SubstWF.id hΓ))).trans
      ht₂.symm)
  | lam ht hd hb _ ih =>
    have ⟨_, _, hb₂, ht₂⟩ := h₂.lam_inv
    have ⟨_, hd⟩ := hd
    exact ht.trans ((TypeEq.forallE_cod hd (ih (hΓ.snoc ⟨_, hd⟩) hb hb₂)).trans ht₂.symm)
  | forallE ht hd hc _ _ ihd ihc =>
    have ⟨_, _, hd₂, hc₂, ht₂⟩ := h₂.forallE_ty_inv
    obtain rfl := (ihd hΓ hd hd₂).sort_inj hE hΓ
    have hΓ' := hΓ.snoc ⟨_, hd⟩
    obtain rfl := (ihc hΓ' hc hc₂).sort_inj hE hΓ'
    exact ht.trans ht₂.symm
  | letE ht _ _ hb _ ih =>
    have ⟨_, _, _, hb₂, ht₂⟩ := h₂.letE_inv
    exact ht.trans ((ih hΓ hb hb₂).trans ht₂.symm)

theorem TypeEq.sort_uniq :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ t₁ ≡ t₂ typ →
    ∃ l, E[Γ] ⊢ t₁ ≡ t₂ : .sort l := by
  intro hE hΓ h
  induction h using Relation.TransGen.trans_induction_on with
  | single h => exact h
  | trans _ _ ih₁ ih₂ =>
    have ⟨l₁, h₁⟩ := ih₁
    have ⟨l₂, h₂⟩ := ih₂
    obtain rfl := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ h₁.right h₂.left)
    exact ⟨l₁, h₁.trans h₂⟩

theorem TypeEq.sortEq {u : Level ℓ} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) (ht : E[Γ] ⊢ t₁ : .sort u) :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u := by
  have ⟨_, he⟩ := h.sort_uniq hE hΓ
  exact (Defeq.uniqTy hE hΓ he.left ht).conv he

theorem TypeEq.level_eq {u v : Level ℓ} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) (h₁ : E[Γ] ⊢ t₁ : .sort u) (h₂ : E[Γ] ⊢ t₂ : .sort v) :
    u = v :=
  (Defeq.uniqTy hE hΓ (h.sortEq hE hΓ h₁).right h₂).sort_inj hE hΓ

theorem Defeq.retype :
    E ⊢ ok →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢ e₁ : t₂ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₂ :=
  fun hE hΓ h ht₂ => (Defeq.uniqTy hE hΓ h.left ht₂).conv h

end Metalean
