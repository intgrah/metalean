/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Candidates
public import Metalean.Normalisation.Inductive.Model.FieldDomains
import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}
  {s : Fin ι.nsorts} {a b : Expr ζ ℓ n} {ps : Fin ι.nparams → Form E ℓ n .normal}
  {W W₁ W₂ : FieldDomains E Γ ι} {σ : Subst ζ ℓ n m}

theorem Normalises.indParams {qs : Fin ι.nparams → Expr ζ ℓ n}
    {js : Fin (ι.nindices s) → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
    {is : Fin (ι.nindices s) → Form E ℓ n .normal}
    (ht : E[Γ] ⊢ .ind η s ls qs js ⇓ .ind η s ls ps is : .sort (E.get η).block.level{ls})
    (hp : ∀ p, E[Γ] ⊢ qs p ⇓ ps' p : (E.get η).block.paramType ls qs p) :
    ps = ps' := by
  cases ht.canonical_type .ind with
  | ind hq => exact funext fun p => (hq p).unique (hp p)

judgement Accessible (E : Env ζ) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) :
    {n : Nat} → {Γ : Ctx ζ ℓ 0 n} → FieldDomains E Γ ι →
    (Fin ι.nparams → Form E ℓ n .normal) → Fin ι.nsorts → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ a ↠ a₀
  E[Γ] ⊢ A ⇓ .ind η s ls ps is : .sort (E.get η).block.level{ls}
  E[Γ] ⊢ a₀ ⇓ₙₑ z : A
  ──────────────────── neutral {n : Nat} {Γ : Ctx ζ ℓ 0 n} {W : FieldDomains E Γ ι}
    {ps s a a₀ A z is : _}
  Accessible E η ls W ps s a

  E[Γ] ⊢ a ↠ .ctor η s c ls qs fs rs
  ∀ p, E[Γ] ⊢ qs p ⇓ ps p : (E.get η).block.paramType ls qs p
  ∀ f, E[Γ] ⊢ fs f ⇓ fs' f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls qs fs f
  ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get η).block.ctors s c).recursiveFieldExpr η ls qs fs r
  ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ),
    W.ordinary hσ s c (Subst.comp fs σ)
  ∀ r {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    {p : Nat} {Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)},
    Initial Ξ (((E.get η).block.ctors s c).recursive r).tele{ls} →
    ∀ xs, W.recursive hσ s c (Subst.comp fs σ) r Ξ xs →
    ∃ t, E[Δ] ⊢ ((rs r).subst σ).apps xs ↠ t
  ∀ r {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) xs,
    let Ξ := (((E.get η).block.ctors s c).recursive r).tele{ls}
    W.recursive hσ s c (Subst.comp fs σ) r Ξ xs →
    Accessible E η ls (W.map hσ) (fun p => (ps p).rename hσ.index)
      ((ι.ctors s c).recursiveTarget r) (((rs r).subst σ).apps xs)
  ──────────────────── ctor {n : Nat} {Γ : Ctx ζ ℓ 0 n} {W : FieldDomains E Γ ι}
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
    · intro r k Θ τ hτ p Ξ hΞ xs hx
      rw [Subst.comp_assoc] at hx
      simpa [Subst.comp] using hh r (hσ.comp hτ) hΞ xs hx
    intro r k Θ τ hτ xs Ξ hx
    rw [Subst.comp_assoc] at hx
    simpa [Subst.comp] using hc r (hσ.comp hτ) xs hx

theorem congr (hw : W₁.Agree W₂ η ls) (ha : Accessible E η ls W₁ ps s a) :
    Accessible E η ls W₂ ps s a := by
  induction ha with
  | neutral h ht hn => exact .neutral h ht hn
  | ctor h hp hf hr ho hh _ ih =>
    refine .ctor h hp hf hr (fun hσ => (hw.ordinary hσ _ _ ▸ ho hσ)) ?_ ?_
    · intro r m Δ σ hσ p Ξ hΞ xs hx
      rw [← hw.recursive hσ _ _ _ (ho hσ) r Ξ hΞ] at hx
      exact hh r hσ hΞ xs hx
    intro r m Δ σ hσ xs Ξ hx
    rw [← hw.recursive hσ _ _ _ (ho hσ) r Ξ .refl] at hx
    exact ih r hσ xs hx (hw.map hσ)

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
