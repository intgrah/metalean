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

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

def indName (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  let I := (E.get η).block
  .ind η s ls (fun p => name E Γ (I.paramType ls ps p) (ps p))
    (fun i => name E Γ (I.indexType ls s ps is i) (is i))

theorem indName_eq (hE : EnvWF E)
    (hp : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i) :
    indName E Γ η s ls ps₁ is₁ = indName E Γ η s ls ps₂ is₂ := by
  have h := (hE.entryWF η).block
  unfold indName
  exact congr(Expr.ind η s ls $(funext fun p => name_eq (Inductive.paramType_congr h p hp) (hp p))
    $(funext fun i => name_eq (Inductive.indexType_congr h i hp hi) (hi i)))

theorem indName_inj (hE : EnvWF E) {X₁ X₂ : Expr ζ ℓ n}
    (h₁ : E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ : X₁) (h₂ : E[Γ] ⊢ .ind η s ls₂ ps₂ is₂ : X₂)
    (e : indName E Γ η s ls₁ ps₁ is₁ = indName E Γ η s ls₂ ps₂ is₂) :
    ls₁ = ls₂ ∧
      (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls₁ ps₁ p) ∧
      ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls₁ s ps₁ is₁ i := by
  unfold indName at e
  simp only [Expr.ind.injEq, heq_eq_eq, true_and] at e
  have ⟨el, ep, ei⟩ := e
  subst ls₂
  have ⟨hp₁, hi₁⟩ := h₁.ind_typed hE
  have ⟨hp₂, hi₂⟩ := h₂.ind_typed hE
  have hb := (hE.entryWF η).block
  let I := (E.get η).block
  have hp (p) : E[Γ] ⊢ I.paramType ls₁ ps₁ p ≡ I.paramType ls₁ ps₂ p typ :=
    (Inductive.paramType_congr hb p (fun j => eq_name (hp₁ j))).trans
      (ep ▸ (Inductive.paramType_congr hb p (fun j => eq_name (hp₂ j))).symm)
  have hi (i) : E[Γ] ⊢ I.indexType ls₁ s ps₁ is₁ i ≡ I.indexType ls₁ s ps₂ is₂ i typ :=
    (Inductive.indexType_congr hb i (fun j => eq_name (hp₁ j)) (fun j => eq_name (hi₁ j))).trans
      (ep ▸ ei ▸ (Inductive.indexType_congr hb i (fun j => eq_name (hp₂ j)) (fun j => eq_name (hi₂ j))).symm)
  exact ⟨rfl, fun p => of_name_eq (hp p) (hp₁ p) (hp₂ p) (congrFun ep p),
    fun i => of_name_eq (hi i) (hi₁ i) (hi₂ i) (congrFun ei i)⟩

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
