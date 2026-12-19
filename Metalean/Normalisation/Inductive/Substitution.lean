/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Motive

import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat}
  {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ m (m + k)}
  {σ₁ σ₂ : Subst ζ ℓ m n} {A B x : Expr ζ ℓ n} {u : Level ℓ}

structure ValidSubstEq (E : Env ζ) (Δ : Ctx ζ ℓ 0 m) (Γ₁ Γ₂ : Ctx ζ ℓ 0 n)
    (σ₁ σ₂ : Subst ζ ℓ m n) : Prop where
  source : E[Δ] ⊨ ok
  target₁ : E[Γ₁] ⊨ ok
  target₂ : E[Γ₂] ⊨ ok
  conv : E[Γ₂] ⊢ Subst.id ⊣ Γ₁
  eq : E[Γ₁] ⊢ σ₁ ≡ σ₂ ⊣ Δ
  left : ValidSubst E Δ Γ₁ σ₁
  right : ValidSubst E Δ Γ₂ σ₂

theorem ValidSubstEq.liftN (hE : EnvWF E) (h : ValidSubstEq E Δ Γ₁ Γ₂ σ₁ σ₂)
    (hΘ : E[Δ ++ Θ] ⊨ ok) :
    ValidSubstEq E (Δ ++ Θ) (Γ₁ ++ Θ.substN σ₁ k) (Γ₂ ++ Θ.substN σ₂ k)
      (σ₁.liftN k) (σ₂.liftN k) := by
  induction Θ using Tele.addInduction with
  | nil => exact h
  | snoc k Θ t ih =>
    have .snoc hΘ ⟨u, ht⟩ := hΘ
    have h := ih hΘ
    have ht₁ := ht.substitution h.left
    have ht₂ := ht.substitution h.right
    have hty := ht.typed hE h.source
    have he := Defeq.substitution_congr (h.source.identity hE).target h.eq hty
    have he' := he.substitution h.conv
    refine ⟨.snoc hΘ ⟨u, ht⟩, .snoc h.target₁ ⟨u, ht₁⟩, .snoc h.target₂ ⟨u, ht₂⟩,
      ?_, h.eq.lift ⟨u, hty⟩, h.left.lift t, h.right.lift t⟩
    change E[(Γ₂ ++ Ctx.substN σ₂ k Θ).snoc (t.subst (σ₂.liftN k))] ⊢ Subst.id ⊣
      (Γ₁ ++ Ctx.substN σ₁ k Θ).snoc (t.subst (σ₁.liftN k))
    have hconv := SubstEq.lift ⟨u, ht₁.typed hE h.target₁⟩ h.conv
    simp only [Expr.subst_id, Subst.lift_id] at he' hconv
    exact SubstWF.snocConv (.ofDefEq he') hconv

theorem Valid.changeCtx (hE : EnvWF E) (hΓ : E[Γ₁] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (h : E[Γ₁] ⊨ x : A) :
    E[Γ₂] ⊨ x : A := by
  constructor
  intro m Θ σ w
  exact h.subst (hΓ.relatedOfTypes w.target fun i {_} hi => by
    have ht := (hw i).substitution w.typed
    rw [Expr.subst_id] at ht
    exact (w.var i).conv hE w.target hi ht)

theorem Valid.changeType (hE : EnvWF E) (hΓ : E[Γ₁] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (h : E[Γ₁] ⊨ x : A)
    (ht : E[Γ₂] ⊨ B : .sort u) (hx : E[Γ₂] ⊢ x : B) :
    E[Γ₂] ⊨ x : B :=
  (h.changeCtx hE hΓ hw).conv hE ht hx

variable {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {ps₁ ps₂ : Subst ζ ℓ ι.nparams n}

theorem ValidSubstEq.params (hΓ₁ : E[Γ₁] ⊨ ok) (hΓ₂ : E[Γ₂] ⊨ ok)
    (hw : E[Γ₂] ⊢ Subst.id ⊣ Γ₁) (hb : ValidBlock E ℓ I)
    (he : ∀ p, E[Γ₁] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p)
    (hp₁ : ∀ p, E[Γ₁] ⊨ ps₁ p : I.paramType ls ps₁ p)
    (hp₂ : ∀ p, E[Γ₂] ⊨ ps₂ p : I.paramType ls ps₂ p) :
    ValidSubstEq E I.params{ls} Γ₁ Γ₂ ps₁ ps₂ := by
  have .intro h _ _ _ _ _ _ := hb
  exact ⟨h ls, hΓ₁, hΓ₂, hw, Inductive.paramSubstEq he, .params hp₁, .params hp₂⟩

end Metalean.Normalisation
