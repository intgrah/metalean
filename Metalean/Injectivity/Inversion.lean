/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Context
public import Metalean.Typing.Env.Defs
public import Metalean.Injectivity.Reflection
import Metalean.Typing.Inversion

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.sort_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level ℓ}
    (h : E[Γ] ⊢ .sort l₁ ≡ .sort l₂ typ) : l₁ = l₂ := by
  simpa [value, eval_eq E Γ (.sort _), evaluate] using congrArg unpack (typeValue_eq hE hΓ h)

theorem TypeEq.forallE_inj
    {t₁ t₂ : Expr ζ ℓ n} {t₁' t₂' : Expr ζ ℓ (n + 1)} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' typ →
    E[Γ] ⊢ t₁ ≡ t₂ typ ∧ E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' typ ∧ E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' typ := by
  intro hE hΓ h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_pi, pi] at e
  have ⟨hd, hc, _⟩ := e
  exact piName_inj h.left h.right congr(Expr.forallE $hd $hc)

theorem TypeEq.ind_inj {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ typ →
    ls₁ = ls₂ ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ ps₁ p) ∧
      ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls₁ s ps₁ is₁ i := by
  intro hE hΓ h
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_eq E Γ (.ind ..), evaluate, inductiveCode] at e
  have ⟨hl, hp, hi, _⟩ := e
  exact indName_inj hE h.left.choose_spec h.right.choose_spec congr(Expr.ind η s $hl $hp $hi)

theorem Defeq.ind_inj {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} {X : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ : X →
    ls₁ = ls₂ ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ ps₁ p) ∧
      ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls₁ s ps₁ is₁ i := by
  intro hE hΓ h
  exact (TypeEq.ofDefEq (h.left.ind_result.conv h)).ind_inj hE hΓ

theorem TypeEq.spine_inj {a₁ a₂ : Expr ζ ℓ n} {z₁ z₂ : Layer.Spine ζ ℓ n} {u₁ u₂ : Level ℓ}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a₁ ≡ a₂ typ)
    (h₁ : Reflects E Γ (valuation E Γ) a₁ z₁ (.sort u₁))
    (h₂ : Reflects E Γ (valuation E Γ) a₂ z₂ (.sort u₂)) : z₁ = z₂ := by
  have e := congrArg unpack (typeValue_eq hE hΓ he)
  unfold value at e
  rw [h₁.sort, h₂.sort] at e
  split at e <;> split at e <;> cases e <;> rfl

theorem TypeEq.quot_inj
    {η : Head ζ .quot} {l₁ l₂ : Level ℓ} {α α' r r' : Expr ζ ℓ n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ .quot η l₁ α r ≡ .quot η l₂ α' r' typ →
    l₁ = l₂ ∧ E[Γ] ⊢ α ≡ α' : .sort l₁ ∧ E[Γ] ⊢ r ≡ r' : Quot.relType α := by
  intro hE hΓ h
  apply quotName_inj h.left h.right
  simpa [value, eval_eq E Γ (.quot ..), evaluate, quotName] using
    congrArg unpack (typeValue_eq hE hΓ h)

theorem TypeEq.var_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {i₁ i₂ : Fin n}
    (h : E[Γ] ⊢ .var i₁ ≡ .var i₂ typ) : i₁ = i₂ := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  exact Layer.Spine.var.inj (h.spine_inj hE hΓ (.var hE hΓ h₁) (.var hE hΓ h₂))

theorem TypeEq.const_inj {k : Nat} {kind : ConstKind} {η₁ η₂ : Head ζ (.const kind k)}
    {ls₁ ls₂ : Fin k → Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hk : kind ≠ .def)
    (h : E[Γ] ⊢ .const η₁ ls₁ ≡ .const η₂ ls₂ typ) : η₁ = η₂ ∧ ls₁ = ls₂ := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  simpa using h.spine_inj hE hΓ (.conv hE hΓ (.const hk h₁) h₁.const_inv.symm)
    (.conv hE hΓ (.const hk h₂) h₂.const_inv.symm)

theorem TypeEq.var_app_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {i₁ i₂ : Fin n}
    {a₁ a₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ .app (.var i₁) a₁ ≡ .app (.var i₂) a₂ typ) :
    i₁ = i₂ ∧ ∃ A, E[Γ] ⊢ a₁ ≡ a₂ : A := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  have ⟨_, _, hf₁, ha₁, ht₁⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, ht₂⟩ := h₂.app_inv
  have e := h.spine_inj hE hΓ
    (.conv hE hΓ (.app hE (admissible hΓ) (.var hE hΓ hf₁) ha₁) ht₁.symm)
    (.conv hE hΓ (.app hE (admissible hΓ) (.var hE hΓ hf₂) ha₂) ht₂.symm)
  have ⟨hi, ha⟩ := Layer.Spine.app.inj e
  obtain rfl := Layer.Spine.var.inj hi
  have ⟨hd, _, _⟩ := (hf₁.var_inv.trans hf₂.var_inv.symm).forallE_inj hE hΓ
  exact ⟨rfl, _, of_name_eq hd ha₁ ha₂ ha⟩

variable {e e₁ e₂ t₁ t₂ : Expr ζ ℓ n}

theorem Defeq.uniqTy_of_inj
    (hs : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {u v}, E[Γ] ⊢ ok →
      E[Γ] ⊢ .sort u ≡ .sort v typ → u = v)
    (hπ : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {A₁ A₂ B₁ B₂}, E[Γ] ⊢ ok →
      E[Γ] ⊢ .forallE A₁ B₁ ≡ .forallE A₂ B₂ typ → E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) :
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e : t₁ →
    E[Γ] ⊢ e : t₂ →
    E[Γ] ⊢ t₁ ≡ t₂ typ := by
  intro hΓ h₁ h₂
  induction h₁.generation with
  | var ht => exact ht.trans h₂.var_inv.symm
  | sort ht => exact ht.trans h₂.sort_inv.symm
  | const ht => exact ht.trans h₂.const_inv.symm
  | ind ht => exact ht.trans h₂.ind_result.symm
  | ctor ht _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.ctor_result.symm
  | recr ht _ _ _ _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.recr_result.symm
  | quot ht => exact ht.trans h₂.quot_inv.symm
  | quotMk ht hα hr => exact (ht.trans (.ofDefEq (.quotDF hα hr))).trans h₂.quotMk_inv.symm
  | quotLift ht _ _ hβ => exact (ht.trans (.ofDefEq hβ)).trans h₂.quotLift_inv.symm
  | quotInd ht _ _ _ _ _ hres => exact (ht.trans (.ofDefEq hres)).trans h₂.quotInd_inv.symm
  | app ht hf ha _ ih =>
    have ⟨_, _, hf₂, _, ht₂⟩ := h₂.app_inv
    have hc := hπ hΓ (ih hΓ hf hf₂)
    exact ht.trans ((hc.inst_congr₂ ha).trans ht₂.symm)
  | lam ht hd hb _ ih =>
    have ⟨_, _, hb₂, ht₂⟩ := h₂.lam_inv
    have ⟨_, hd⟩ := hd
    exact ht.trans ((TypeEq.forallE_cod hd (ih (hΓ.snoc ⟨_, hd⟩) hb hb₂)).trans ht₂.symm)
  | forallE ht hd hc _ _ ihd ihc =>
    have ⟨_, _, hd₂, hc₂, ht₂⟩ := h₂.forallE_ty_inv
    obtain rfl := hs hΓ (ihd hΓ hd hd₂)
    have hΓ' := hΓ.snoc ⟨_, hd⟩
    obtain rfl := hs hΓ' (ihc hΓ' hc hc₂)
    exact ht.trans ht₂.symm
  | letE ht _ _ hb _ ih =>
    have ⟨_, _, _, hb₂, ht₂⟩ := h₂.letE_inv
    exact ht.trans ((ih hΓ hb hb₂).trans ht₂.symm)

theorem Defeq.uniqTy :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e : t₁ →
    E[Γ] ⊢ e : t₂ →
    E[Γ] ⊢ t₁ ≡ t₂ typ := by
  intro hE
  exact uniqTy_of_inj (fun hΓ h => h.sort_inj hE hΓ) (fun hΓ h => (h.forallE_inj hE hΓ).2.1)

theorem TypeEq.sort_uniq :
    EnvWF E →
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

theorem TypeEq.sortEq {u : Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) (ht : E[Γ] ⊢ t₁ : .sort u) :
    E[Γ] ⊢ t₁ ≡ t₂ : .sort u := by
  have ⟨_, he⟩ := h.sort_uniq hE hΓ
  exact (Defeq.uniqTy hE hΓ he.left ht).conv he

theorem TypeEq.level_eq {u v : Level ℓ} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) (h₁ : E[Γ] ⊢ t₁ : .sort u) (h₂ : E[Γ] ⊢ t₂ : .sort v) :
    u = v :=
  (Defeq.uniqTy hE hΓ (h.sortEq hE hΓ h₁).right h₂).sort_inj hE hΓ

theorem Defeq.retype :
    EnvWF E →
    E[Γ] ⊢ ok →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ →
    E[Γ] ⊢ e₁ : t₂ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₂ :=
  fun hE hΓ h ht₂ => (Defeq.uniqTy hE hΓ h.left ht₂).conv h

end Metalean
