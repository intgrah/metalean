/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Candidates
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}

abbrev Args (ζ : Sigs) (ℓ n p : Nat) := Subst ζ ℓ p n → Prop

structure ConstructorDomains (D : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ)
    (m : Nat) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) where
  ordinary : Args ζ ℓ m (ι.ctors s c).nfields
  recursive (fs : Subst ζ ℓ (ι.ctors s c).nfields m) (hf : ordinary fs)
    (r : Fin (ι.ctors s c).nrecFields) {p : Nat}
    {Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)}
    (hΞ : Tele.Initial Ξ ((D.ctors s c).recursive r).tele{ls}) :
    Args ζ ℓ m p

theorem ConstructorDomains.ext {D : Inductive ζ ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {W₁ W₂ : ConstructorDomains D ls m s c} (ho : W₁.ordinary = W₂.ordinary)
    (hr : ∀ fs (hf₁ : W₁.ordinary fs) (hf₂ : W₂.ordinary fs) r {p : Nat}
      {Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)}
      (hΞ : Tele.Initial Ξ ((D.ctors s c).recursive r).tele{ls}),
      W₁.recursive fs hf₁ r hΞ = W₂.recursive fs hf₂ r hΞ) : W₁ = W₂ := by
  cases W₁
  cases W₂
  cases ho
  congr 1
  funext fs hf r p Ξ hΞ
  exact hr fs hf hf r hΞ

structure FieldDomains (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (D : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level ℓ) where
  atExt {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : ConstructorDomains D ls m s c

variable {D : Inductive ζ ι} {σ : Subst ζ ℓ n m}

def FieldDomains.map (hσ : Embedding E Γ Δ σ) (W : FieldDomains E Γ D ls) :
    FieldDomains E Δ D ls :=
  ⟨fun hτ => W.atExt (hσ.comp hτ)⟩

@[simp] theorem FieldDomains.map_map {p : Nat} {Θ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p}
    (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) (W : FieldDomains E Γ D ls) :
    (W.map hσ).map hτ = W.map (hσ.comp hτ) := by
  simp only [FieldDomains.map, FieldDomains.mk.injEq]
  funext k Ξ ρ hρ
  congr 1
  · exact (Subst.comp_assoc σ τ ρ).symm
  · exact Subsingleton.helim (by rw [Subst.comp_assoc]) _ _

variable {W : FieldDomains E Γ (E.get η).block ls}

variable {s : Fin ι.nsorts} {a b : Expr ζ ℓ n} {ps : Fin ι.nparams → Form E ℓ n .normal}

judgement Accessible (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) :
    {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → FieldDomains E Γ (E.get η).block ls →
    (Fin ι.nparams → Form E ℓ n .normal) → Fin ι.nsorts → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a ↠ a₀
  E[Γ] ⊢ A ⇓ .ind η s ls ps is : .sort (E.get η).block.level{ls}
  E[Γ] ⊢ a₀ ⇓ₙₑ z : A
  ──────────────────── neutral {n : Nat} {Γ : Ctx ζ ℓ 0 n} {W : FieldDomains E Γ (E.get η).block ls}
    {ps s a a₀ A z is : _}
  Accessible E η ls W ps s a

  E[Γ] ⊢ a ↠ .ctor η s c ls qs fs rs
  ∀ p, E[Γ] ⊢ qs p ⇓ ps p : (E.get η).block.paramType ls qs p
  ∀ f, E[Γ] ⊢ fs f ⇓ fs' f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls qs fs f
  ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls qs fs r
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
    (W.atExt hσ s c).ordinary (Subst.comp fs σ)
  ∀ r {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (hf : (W.atExt hσ s c).ordinary (Subst.comp fs σ))
    {p : Nat} {Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)}
    (hΞ : Tele.Initial Ξ (((E.get η).block.ctors s c).recursive r).tele{ls}) xs,
    (W.atExt hσ s c).recursive _ hf r hΞ xs →
    ∃ t, E[Δ] ⊢ ((rs r).subst σ).apps xs ↠ t
  ∀ r {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (hf : (W.atExt hσ s c).ordinary (Subst.comp fs σ)) xs,
    (W.atExt hσ s c).recursive _ hf r .refl xs →
    Accessible E η ls (W.map hσ) (fun p => (ps p).rename hσ.index)
      ((ι.ctors s c).recursiveTarget r) (((rs r).subst σ).apps xs)
  ──────────────────── ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {W : FieldDomains E Γ (E.get η).block ls}
    {ps s c a qs fs rs : _} {fs' : Fin (ι.ctors s c).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s c).nrecFields → Form E ℓ n .normal}
  Accessible E η ls W ps s a

namespace Accessible

theorem head (h : Accessible E η ls W ps s a) : ∃ b, E[Γ] ⊢ a ↠ b := by
  cases h with
  | neutral hh | ctor hh => exact ⟨_, hh⟩

theorem map (hσ : Embedding E Γ Δ σ) (ha : Accessible E η ls W ps s a) :
    Accessible E η ls (W.map hσ) (fun p => (ps p).rename hσ.index) s (a.subst σ) := by
  cases ha with
  | neutral h ht hn => exact .neutral (h.map hσ) (ht.map hσ) (hn.map hσ)
  | @ctor _ _ _ _ _ c _ qs fs rs fs' rs' h hp hf hr hw hh hc =>
    refine .ctor (qs := Subst.comp qs σ) (fs := Subst.comp fs σ) (rs := Subst.comp rs σ)
      (fs' := fun f => (fs' f).rename hσ.index) (rs' := fun r => (rs' r).rename hσ.index)
      (h.map hσ) (fun p => ?_) (fun f => ?_) (fun r => ?_) (fun hτ => ?_) ?_ ?_
    · simpa [Subst.comp] using (hp p).map hσ
    · simpa [Subst.comp] using (hf f).map hσ
    · simpa [Subst.comp] using (hr r).map hσ
    · rw [Subst.comp_assoc]
      exact hw (hσ.comp hτ)
    · intro r k Θ τ hτ
      rw [Subst.comp_assoc]
      intro hw p Ξ hΞ xs hx
      simpa [Subst.comp] using hh r (hσ.comp hτ) hw hΞ xs hx
    intro r k Θ τ hτ
    rw [Subst.comp_assoc]
    intro hw xs hx
    simpa [Subst.comp] using hc r (hσ.comp hτ) hw xs hx

theorem expand {A : Expr ζ ℓ n} (hs : E[Γ] ⊢ a ↝ b) (he : E[Γ] ⊢ a ≡ b : A)
    (ha : Accessible E η ls W ps s b) : Accessible E η ls W ps s a := by
  cases ha with
  | neutral h ht hn => exact .neutral (.step hs he h) ht hn
  | ctor h hp hf hr ho hh hc => exact .ctor (.step hs he h) hp hf hr ho hh hc

theorem heads (hb : E[Γ] ⊢ a ↠ b) (ha : Accessible E η ls W ps s a) :
    Accessible E η ls W ps s b := by
  cases ha with
  | neutral h ht hn =>
    obtain rfl := hb.unique h
    exact .neutral hb.target ht hn
  | ctor h hp hf hr ho hh hc =>
    cases hb.unique h
    exact .ctor hb.target hp hf hr ho hh hc

end Accessible

end Metalean.Normalisation
