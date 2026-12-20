/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.NbE.Eval

@[expose] public section

namespace Metalean.Checker.NbE

open Shared Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}

variable [Shortcuts E]

def quick (hE : EnvWF E) :
    (v₁ v₂ : Value ζ ℓ n) → Option (PLift (Convertible E v₁.denote v₂.denote))
  | .term x, .term y =>
    if h : x = y then some ⟨show Convertible E x y from h ▸ Convertible.refl⟩
    else if sameDefinition x y then congruent hE (compareHeads hE 64) x y
    else none
  | _, _ => none

variable {Γ : Ctx ζ ℓ 0 n}

def defeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t x y : Expr ζ ℓ n)
    (hx : E[Γ] ⊢ x : t) (hy : E[Γ] ⊢ y : t) : Decidable (E[Γ] ⊢ x ≡ y : t) :=
  if let some ⟨h⟩ := Shortcuts.refute (E := E) x y then .isFalse (h hΓ)
  else if let some ⟨h⟩ := compareHeads hE 128 x y then
    .isTrue (h.eq hΓ hx hy)
  else
    decideObservations ((normalisation hE ℓ).defeq_iff hΓ hx hy)
      (sampleTerm hE hΓ x t hx) (sampleTerm hE hΓ y t hy)

def equalAtoms (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (x y : Expr ζ ℓ n)
    (hx : E[Γ] ⊢ x typ) (hy : E[Γ] ⊢ y typ) : Decidable (E[Γ] ⊢ x ≡ y typ) :=
  if h : x = y then .isTrue (h ▸ hx.typeEq)
  else if let some ⟨h⟩ := refuteInd hE hΓ x y then .isFalse h
  else if let some ⟨h⟩ := congruent hE (compareHeads hE 128) x y then
    .isTrue (.ofDefEq (h.eq hΓ hx.choose_spec hy.choose_spec))
  else
    decideObservations ((normalisation hE ℓ).typeEq_iff hΓ hx hy)
      (sampleType hE hΓ x hx) (sampleType hE hΓ y hy)

omit [Shortcuts E] in
theorem notPi (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A t : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hw : E[Γ] ⊢ t whnf) (hn : ∀ A B, t ≠ .forallE A B) :
    ¬E[Γ] ⊢ t ≡ .forallE A B typ := by
  intro h
  have ⟨_, ht⟩ := h.right
  have he := h.symm.sortEq hE hΓ ht
  have h₁ := computes hE hΓ ht
  have ⟨_, _, _, _, _, _, hp⟩ := forallE_inv h₁
  have hc := (computes hE hΓ he.right).canonical_type hw
  have eq : reify E Γ (.forallE A B) = reify E Γ t := (normalisation hE ℓ).complete hΓ he
  rw [← eq, hp] at hc
  cases hc
  exact hn _ _ rfl

noncomputable abbrev Depth (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) :=
  sizeOf (reify E Γ t)

abbrev Recur (E : Env ζ) (ℓ d : Nat) :=
  ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → (x y : Value ζ ℓ n) →
    E[Γ] ⊢ x.denote typ → E[Γ] ⊢ y.denote typ → Depth E Γ x.denote < d →
    Decidable (E[Γ] ⊢ x.denote ≡ y.denote typ)

@[instance_reducible] def compareViews (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    (w₁ w₂ : View ζ (Value ζ) ℓ n) →
    let t₁ := w₁.denote Value.denote
    let t₂ := w₂.denote Value.denote
    E[Γ] ⊢ t₁ typ → E[Γ] ⊢ t₂ typ → E[Γ] ⊢ t₁ whnf → E[Γ] ⊢ t₂ whnf →
    Recur E ℓ (Depth E Γ t₁) → Decidable (E[Γ] ⊢ t₁ ≡ t₂ typ)
  | .atom x _, .atom y _ => fun hx hy _ _ _ => equalAtoms hE hΓ x y hx hy
  | .atom _ hn, .pi _ _ => fun _ _ hw _ _ => .isFalse (notPi hE hΓ hw hn)
  | .pi _ _, .atom _ hn => fun _ _ _ hw _ => .isFalse fun h => notPi hE hΓ hw hn h.symm
  | .pi A₁ B₁, .pi A₂ B₂ => fun ht₁ ht₂ _ _ go =>
    have ⟨ha₁, hb₁⟩ := ht₁.elim fun _ h => h.forallE_inv
    have ⟨ha₂, hb₂⟩ := ht₂.elim fun _ h => h.forallE_inv
    have hd : Depth E Γ A₁ + Depth E (Γ.snoc A₁) B₁.denote <
        Depth E Γ (.forallE A₁ B₁.denote) := by
      have he : reify E Γ (.forallE A₁ B₁.denote) =
          .forallE (reify E Γ A₁) (reify E (Γ.snoc A₁) B₁.denote) :=
        (normalisation hE ℓ).forallE hΓ ht₁
      unfold Depth
      rw [he]
      simp only [Form.forallE.sizeOf_spec]
      omega
    letI : Decidable ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁.denote ≡ B₂.denote typ) :=
      decideAnd (go hΓ (.term A₁) (.term A₂) ha₁ ha₂
        (lt_of_le_of_lt (Nat.le_add_right _ _) hd)) fun ha =>
        go (hΓ.snoc ha₁) B₁ B₂ hb₁ (ha.symm.snocConvTy hb₂.typeEq).left
          (lt_of_le_of_lt (Nat.le_add_left _ _) hd)
    decidable_of_iff ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁.denote ≡ B₂.denote typ)
      ⟨fun ⟨ha, hb⟩ => .forallE_congr ha hb, fun h =>
        have ⟨ha, hb, _⟩ := TypeEq.forallE_inj hE hΓ h
        ⟨ha, hb⟩⟩

def equal (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    (x y : Value ζ ℓ n) (hx : E[Γ] ⊢ x.denote typ) (hy : E[Γ] ⊢ y.denote typ) :
    Decidable (E[Γ] ⊢ x.denote ≡ y.denote typ) :=
  if let some ⟨h⟩ := quick hE x y then
    .isTrue (.ofDefEq (h.eq hΓ hx.choose_spec hy.choose_spec))
  else
    let ⟨w₁, h₁, hw₁⟩ := force hE hΓ x hx
    let ⟨w₂, h₂, hw₂⟩ := force hE hΓ y hy
    letI := compareViews hE hΓ w₁ w₂ h₁.right h₂.right hw₁ hw₂ fun hΔ v₁ v₂ hv₁ hv₂ _h =>
      equal hE hΔ v₁ v₂ hv₁ hv₂
    decidable_of_iff (E[Γ] ⊢ w₁.denote Value.denote ≡ w₂.denote Value.denote typ)
      ⟨fun h => h₁.trans (h.trans h₂.symm), fun h => h₁.symm.trans (h.trans h₂)⟩
termination_by Depth E Γ x.denote
decreasing_by
  have he : reify E Γ x.denote = reify E Γ (w₁.denote Value.denote) :=
    (normalisation hE ℓ).typeEq hΓ h₁
  unfold Depth
  rw [he]
  exact _h

@[instance_reducible] def engine : Engine E where
  V := Value ζ
  meaning := .mk (@Value.denote ζ)
  realize v := ⟨v.denote, by rw [Erased.out_mk]⟩
  term := .term
  closed := .susp Fin.elim0
  pi := .pi
  inst := Value.inst
  term_eq _ := by rw [Erased.out_mk]; rfl
  closed_eq _ := by rw [Erased.out_mk, Value.denote, Expr.subst_closed]
  pi_eq _ _ := by rw [Erased.out_mk]; rfl
  inst_eq _ _ _ := by rw [Erased.out_mk]; exact Value.denote_applyBody _ _
  force := by rw [Erased.out_mk]; exact force
  equal := by
    rw [Erased.out_mk]
    exact fun hE hΓ v t hv ht => equal hE hΓ v (.term t) hv ht
  defeq := defeq

end Metalean.Checker.NbE
