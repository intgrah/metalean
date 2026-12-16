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

inductive Initial (Ξ : Ctx ζ ℓ m (m + p)) : {n : Nat} → Ctx ζ ℓ m n → Prop where
  | refl : Initial Ξ Ξ
  | snoc {n : Nat} {Δ : Ctx ζ ℓ m n} {A : Expr ζ ℓ n} :
    Initial Ξ Δ → Initial Ξ (Δ.snoc A)

abbrev Args (ζ : Sigs) (ℓ n p : Nat) := Subst ζ ℓ p n → Prop

structure FieldDomains (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (ι : IndSig) where
  ordinary {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Args ζ ℓ m (ι.ctors s c).nfields
  recursive {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (fs : Subst ζ ℓ (ι.ctors s c).nfields m)
    (r : Fin (ι.ctors s c).nrecFields) {p : Nat}
    (Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)) :
    Args ζ ℓ m p

variable {W : FieldDomains E Γ ι} {σ : Subst ζ ℓ n m}

def FieldDomains.map (hσ : Embedding E Γ Δ σ) (W : FieldDomains E Γ ι) : FieldDomains E Δ ι where
  ordinary hτ := W.ordinary (hσ.comp hτ)
  recursive hτ := W.recursive (hσ.comp hτ)

@[simp] theorem FieldDomains.map_map {p : Nat} {Θ : Ctx ζ ℓ 0 p} {τ : Subst ζ ℓ m p}
    (hσ : Embedding E Γ Δ σ) (hτ : Embedding E Δ Θ τ) :
    (W.map hσ).map hτ = W.map (hσ.comp hτ) := by
  simp only [FieldDomains.map, FieldDomains.mk.injEq]
  constructor <;> funext k Ξ ρ hρ
  all_goals
    congr 1
    · exact (Subst.comp_assoc σ τ ρ).symm
    · exact Subsingleton.helim (by rw [Subst.comp_assoc]) _ _

structure FieldDomains.Agree (W₁ W₂ : FieldDomains E Γ ι)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ) : Prop where
  ordinary : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) s c,
    W₁.ordinary hσ s c = W₂.ordinary hσ s c
  recursive : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) s c fs,
    W₁.ordinary hσ s c fs →
    ∀ r {p : Nat}
      (Ξ : Ctx ζ ℓ (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + p)),
    Initial Ξ (((E.get η).block.ctors s c).recursive r).tele{ls} →
    W₁.recursive hσ s c fs r Ξ = W₂.recursive hσ s c fs r Ξ

variable {W₁ W₂ : FieldDomains E Γ ι}

theorem FieldDomains.Agree.symm (h : W₁.Agree W₂ η ls) : W₂.Agree W₁ η ls where
  ordinary hσ s c := (h.ordinary hσ s c).symm
  recursive {_ _ _} hσ s c fs hf r {_} Ξ hΞ :=
    (h.recursive hσ s c fs ((h.ordinary hσ s c).symm ▸ hf) r Ξ hΞ).symm

theorem FieldDomains.Agree.map (hσ : Embedding E Γ Δ σ) (h : W₁.Agree W₂ η ls) :
    (W₁.map hσ).Agree (W₂.map hσ) η ls where
  ordinary hτ := h.ordinary (hσ.comp hτ)
  recursive hτ := h.recursive (hσ.comp hτ)

variable {s : Fin ι.nsorts} {a b : Expr ζ ℓ n} {ps : Fin ι.nparams → Form E ℓ n .normal}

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
