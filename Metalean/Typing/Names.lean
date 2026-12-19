/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env
public import Metalean.Typing.Inversion

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A A₁ A₂ t t₁ t₂ : Expr ζ ℓ n} {B B₁ B₂ : Expr ζ ℓ (n + 1)}

def typeName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) : Expr ζ ℓ n :=
  @Classical.epsilon _ ⟨A⟩ fun B => E[Γ] ⊢ A ≡ B typ

def name (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A t : Expr ζ ℓ n) : Expr ζ ℓ n :=
  @Classical.epsilon _ ⟨t⟩ fun u => E[Γ] ⊢ t ≡ u : A

theorem typeName_eq (h : E[Γ] ⊢ A₁ ≡ A₂ typ) :
    typeName E Γ A₁ = typeName E Γ A₂ := by
  apply congrArg (@Classical.epsilon _ ⟨A₁⟩)
  ext B
  exact ⟨h.symm.trans, h.trans⟩

theorem name_eq (hA : E[Γ] ⊢ A₁ ≡ A₂ typ) (h : E[Γ] ⊢ t₁ ≡ t₂ : A₁) :
    name E Γ A₁ t₁ = name E Γ A₂ t₂ := by
  apply congrArg (@Classical.epsilon _ ⟨t₁⟩)
  ext u
  exact ⟨fun e => hA.conv (h.symm.trans e), fun e => h.trans (hA.symm.conv e)⟩

theorem name_eq_of_id {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}
    (h₁ : E[Γ₁] ⊢ Subst.id ⊣ Γ₂) (h₂ : E[Γ₂] ⊢ Subst.id ⊣ Γ₁)
    (hA : E[Γ₁] ⊢ A₁ ≡ A₂ typ) (h : E[Γ₁] ⊢ t₁ ≡ t₂ : A₁) :
    name E Γ₁ A₁ t₁ = name E Γ₂ A₂ t₂ := by
  rw [name_eq hA h]
  apply congrArg (@Classical.epsilon _ ⟨t₂⟩)
  ext u
  exact ⟨fun e => by simpa using e.substitution h₂, fun e => by simpa using e.substitution h₁⟩

theorem eq_typeName (h : E[Γ] ⊢ A typ) : E[Γ] ⊢ A ≡ typeName E Γ A typ :=
  Classical.epsilon_spec (p := fun B => E[Γ] ⊢ A ≡ B typ) ⟨A, h.typeEq⟩

theorem eq_name (h : E[Γ] ⊢ t : A) : E[Γ] ⊢ t ≡ name E Γ A t : A :=
  Classical.epsilon_spec (p := fun u => E[Γ] ⊢ t ≡ u : A) ⟨t, h⟩

theorem of_name_eq (hA : E[Γ] ⊢ A₁ ≡ A₂ typ)
    (h₁ : E[Γ] ⊢ t₁ : A₁) (h₂ : E[Γ] ⊢ t₂ : A₂)
    (e : name E Γ A₁ t₁ = name E Γ A₂ t₂) : E[Γ] ⊢ t₁ ≡ t₂ : A₁ :=
  (eq_name h₁).trans (e ▸ hA.symm.conv (eq_name h₂).symm)

def piName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) (B : Expr ζ ℓ (n + 1)) :
    Expr ζ ℓ n :=
  let a := typeName E Γ A
  .forallE a (typeName E (Γ.snoc a) B)

theorem piName_eq (h : E[Γ] ⊢ A₁ ≡ A₂ typ) (k : E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) :
    piName E Γ A₁ B₁ = piName E Γ A₂ B₂ := by
  simp [piName, ← typeName_eq h, typeName_eq ((eq_typeName h.left).snocConvTy k)]

theorem piName_inj (h₁ : E[Γ] ⊢ .forallE A₁ B₁ typ) (h₂ : E[Γ] ⊢ .forallE A₂ B₂ typ)
    (e : piName E Γ A₁ B₁ = piName E Γ A₂ B₂) :
    E[Γ] ⊢ A₁ ≡ A₂ typ ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ ∧ E[Γ.snoc A₂] ⊢ B₁ ≡ B₂ typ := by
  have ⟨_, h₁⟩ := h₁
  have ⟨_, h₂⟩ := h₂
  have ⟨ha₁, hb₁⟩ := h₁.forallE_inv
  have ⟨ha₂, hb₂⟩ := h₂.forallE_inv
  have ⟨ea, eb⟩ := Expr.forallE.inj e
  have h := (eq_typeName ha₁).trans (ea ▸ (eq_typeName ha₂).symm)
  have k := eq_typeName ((eq_typeName ha₁).snocConvTy hb₁.typeEq).left
  have k' := eq_typeName ((eq_typeName ha₂).snocConvTy hb₂.typeEq).left
  rw [← ea] at k' eb
  have b := (eq_typeName ha₁).symm.snocConvTy (k.trans (eb ▸ k'.symm))
  exact ⟨h, b, h.snocConvTy b⟩

variable {ι : IndSig} {s : Fin ι.nsorts} {a₁ a₂ : IndArgs ζ ℓ n ι}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

def indArgsName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) :
    IndArgs ζ ℓ n ι :=
  let I := (E.get a.head).block
  let ps := fun p => name E Γ (I.paramType a.levels a.params p) (a.params p)
  { a with
    params := ps
    inputs i := name E (Γ ++ I.inputTele a.levels ps i) (.sort (I.inputLevels i){a.levels}) (a.inputs i) }

def indexNames (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Subst ζ ℓ (ι.nindices s) n) (i : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  name E Γ ((E.get a.head).block.indexType a.levels s a.params is i) (is i)

def indName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  (indArgsName E Γ a).ind s (indexNames E Γ a s is)

theorem inputs_eq_indArgsName (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p : (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) (i : Fin ι.nnestables) :
    E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ (indArgsName E Γ a₁).inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels} := by
  have hB := (hE.entryWF a₁.head).block
  have hσ : E[Γ] ⊢ a₁.params ≡ (indArgsName E Γ a₁).params ⊣ (E.get a₁.head).block.params{a₁.levels} :=
    Inductive.paramSubstEq fun p => eq_name (hp p)
  have ⟨e₁, e₂⟩ := hB.inputTele_congr i (.id hΓ) hσ
  have ht : E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels (indArgsName E Γ a₁).params i] ⊢
      a₁.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels} := by
    simpa using (ha i).substitution e₂
  simpa using! (eq_name ht).substitution e₁

theorem indArgsName_eq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) :
    indArgsName E Γ a₁ = indArgsName E Γ a₂ := by
  let b₁ := indArgsName E Γ a₁
  let b₂ := indArgsName E Γ a₂
  have hB := (hE.entryWF a₁.head).block
  have ep : b₁.params = b₂.params := funext fun p => by
    simpa [b₁, b₂, indArgsName, ← hη, ← hl] using
      name_eq (Inductive.paramType_congr hB p hp) (hp p)
  have ea : b₁.inputs = b₂.inputs := by
    funext i
    have hσ : E[Γ] ⊢ a₁.params ≡ b₁.params ⊣ (E.get a₁.head).block.params{a₁.levels} :=
      Inductive.paramSubstEq fun p => eq_name (hp p).left
    have h := (ha i).substitution (hB.inputTele_congr i (.id hΓ) hσ).2
    simp only [b₁, b₂, indArgsName, ← hη, ← hl] at ep ⊢
    rw [← ep]
    exact name_eq (.ofDefEq .sortDF) (by simpa using! h)
  exact congr(IndArgs.mk $hη $hl $ep $ea)

theorem indArgsName_subst_eq {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ τ : Subst ζ ℓ n m}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hΔ : E[Δ] ⊢ ok) (w : E[Δ] ⊢ σ ≡ τ ⊣ Γ)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) :
    indArgsName E Δ (a₁.subst σ) = indArgsName E Δ (a₂.subst τ) := by
  apply indArgsName_eq hE hΔ hη hl
  · intro p
    simpa using! (hp p).substitution_congr hΓ w
  · intro i
    have h := (hE.entryWF a₁.head).block.inputTele i fun p => (hp p).left
    simpa using! (ha i).substitution_congr (h.appendCtxWF hΓ) (w.liftN h)

theorem indexNames_eq (hE : EnvWF E)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i) :
    indexNames E Γ a₁ s is₁ = indexNames E Γ a₂ s is₂ := by
  funext i
  simpa [indexNames, ← hη, ← hl] using
    name_eq (Inductive.indexType_congr (hE.entryWF _).block i hp hi) (hi i)

theorem indName_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {X₁ X₂ : Expr ζ ℓ n}
    (e : indName E Γ a₁ s is₁ = indName E Γ a₂ s is₂)
    (h₁ : E[Γ] ⊢ a₁.ind s is₁ : X₁) (h₂ : E[Γ] ⊢ a₂.ind s is₂ : X₂) :
    a₁.head = a₂.head ∧ a₁.levels = a₂.levels ∧
    (∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p) ∧
    (∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels}) ∧
    ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i := by
  cases a₁ with
  | mk η₁ ls₁ ps₁ as₁ =>
    cases a₂ with
    | mk η₂ ls₂ ps₂ as₂ =>
      simp only [indName, IndArgs.ind, indArgsName, Expr.ind.injEq, heq_eq_eq, true_and] at e
      have ⟨eh, el, ep, ea, ei⟩ := e
      subst η₂ ls₂
      have ⟨hp₁, ha₁, hi₁⟩ := h₁.ind_typed hE hΓ
      have ⟨hp₂, ha₂, hi₂⟩ := h₂.ind_typed hE hΓ
      have hB := (hE.entryWF η₁).block
      have hp p : E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η₁).block.paramType ls₁ ps₁ p := by
        induction p using Fin.strong_induction_on with
        | h p ih =>
          exact of_name_eq (Inductive.paramType_congrLt hB p hp₁ ih) (hp₁ p) (hp₂ p) (congrFun ep p)
      refine ⟨rfl, rfl, hp, ?_, ?_⟩
      · intro i
        have hσ := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp)
        have h := (inputs_eq_indArgsName hE hΓ hp₂ ha₂ i).symm.substitution hσ.1
        apply (inputs_eq_indArgsName hE hΓ hp₁ ha₁ i).trans
        simpa [indArgsName, congrFun ea i] using h
      · intro i
        induction i using Fin.strong_induction_on with
        | h i ih =>
          exact of_name_eq (Inductive.indexType_congrLt hB i hp hi₁ ih) (hi₁ i) (hi₂ i) (congrFun ei i)

def quotName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ .quot) (u : Level ℓ)
    (α r : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .quot η u (name E Γ (.sort u) α) (name E Γ (Quot.relType α) r)

theorem quotName_eq {η : Head ζ .quot} {u : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (hα : E[Γ] ⊢ α₁ ≡ α₂ : .sort u) (hr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁) :
    quotName E Γ η u α₁ r₁ = quotName E Γ η u α₂ r₂ :=
  congr(Expr.quot η u $(name_eq (.ofDefEq .sortDF) hα)
    $(name_eq (.ofDefEq (Quot.relType_congr hα)) hr))

theorem quotName_inj {η : Head ζ .quot} {u₁ u₂ : Level ℓ} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (h₁ : E[Γ] ⊢ .quot η u₁ α₁ r₁ typ) (h₂ : E[Γ] ⊢ .quot η u₂ α₂ r₂ typ)
    (e : quotName E Γ η u₁ α₁ r₁ = quotName E Γ η u₂ α₂ r₂) :
    u₁ = u₂ ∧ E[Γ] ⊢ α₁ ≡ α₂ : .sort u₁ ∧ E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁ := by
  unfold quotName at e
  simp only [Expr.quot.injEq, true_and] at e
  have ⟨eu, ea, er⟩ := e
  subst u₂
  have ⟨_, h₁⟩ := h₁
  have ⟨_, h₂⟩ := h₂
  have ⟨ha₁, hr₁⟩ := h₁.quot_formation_inv
  have ⟨ha₂, hr₂⟩ := h₂.quot_formation_inv
  have ha := of_name_eq (.ofDefEq .sortDF) ha₁ ha₂ ea
  exact ⟨rfl, ha, of_name_eq (.ofDefEq (Quot.relType_congr ha)) hr₁ hr₂ er⟩

end Metalean
