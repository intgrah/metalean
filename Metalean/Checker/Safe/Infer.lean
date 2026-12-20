/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Shared.Infer
public import Metalean.Checker.Safe.Normalise

@[expose] public section

namespace Metalean.Checker.Safe

open Normalisation
open Shared

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
variable {e t A T : Expr ζ ℓ n} {u : Level ℓ} {x : Nf E ℓ n}
variable [Shortcuts E]

def isDefEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t e₁ e₂ : Expr ζ ℓ n)
    (he₁ : E[Γ] ⊢ e₁ : t) (he₂ : E[Γ] ⊢ e₂ : t) :
    Decidable (E[Γ] ⊢ e₁ ≡ e₂ : t) :=
  if let some ⟨h⟩ := Shortcuts.refute (E := E) e₁ e₂ then .isFalse (h hΓ)
  else if let some ⟨h⟩ := compareHeads hE 64 e₁ e₂ then .isTrue (h.eq hΓ he₁ he₂)
  else
    let r₁ := normalise hE hΓ e₁ t he₁
    let r₂ := normalise hE hΓ e₂ t he₂
    decidable_of_iff (r₁.val = r₂.val)
      ⟨fun h => r₁.property.defeq hE hΓ (h.symm ▸ r₂.property),
        fun h => r₁.property.eq_of_defeq hE hΓ h r₂.property⟩

def typeHead (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) :
    Nat → (t : Expr ζ ℓ n) → E[Γ] ⊢ t typ → {T // (E[Γ] ⊢ t ≡ T typ) ∧ E[Γ] ⊢ T whnf}
  | 0 => fun t ht =>
    let ⟨T, hr⟩ := whnfType hE hΓ t ht
    ⟨T, hr.elim fun _ h => ⟨.ofDefEq h.defeq, h.reduct.2⟩⟩
  | k + 1 => fun
    | .forallE .. => fun ht => ⟨_, ht.typeEq, .pi⟩
    | .sort .. => fun ht => ⟨_, ht.typeEq, .sort⟩
    | .ind .. => fun ht => ⟨_, ht.typeEq, .ind⟩
    | t => fun ht =>
      if let some ⟨t', r⟩ := tryStep hE t then
        have he : E[Γ] ⊢ t ≡ t' typ := ht.elim fun _ h => .ofDefEq (r.eq hΓ h)
        let ⟨T, hr, hw⟩ := typeHead hE hΓ k t' he.right
        ⟨T, he.trans hr, hw⟩
      else typeHead hE hΓ 0 t ht

def checkTypeEq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t₁ t₂ : Expr ζ ℓ n)
    (ht₁ : E[Γ] ⊢ t₁ typ) (ht₂ : E[Γ] ⊢ t₂ typ) :
    Decidable (E[Γ] ⊢ t₁ ≡ t₂ typ) :=
  if h : t₁ = t₂ then .isTrue (h ▸ ht₁.typeEq)
  else
    let w₁ := typeHead hE hΓ 32 t₁ ht₁
    let w₂ := typeHead hE hΓ 32 t₂ ht₂
    have h₁ := w₁.property.1
    have h₂ := w₂.property.1
    letI : Decidable (E[Γ] ⊢ w₁.val ≡ w₂.val typ) :=
      match refuteInd hE hΓ w₁.val w₂.val with
      | some ⟨h⟩ => .isFalse h
      | none => go hΓ (w₁.val, w₂.val) h₁.right h₂.right
    decidable_of_iff (E[Γ] ⊢ w₁.val ≡ w₂.val typ)
      ⟨fun h => h₁.trans (h.trans h₂.symm), fun h => h₁.symm.trans (h.trans h₂)⟩
where
  go {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
      (ts : Expr ζ ℓ n × Expr ζ ℓ n) → E[Γ] ⊢ ts.1 typ → E[Γ] ⊢ ts.2 typ →
      Decidable (E[Γ] ⊢ ts.1 ≡ ts.2 typ)
    | (.forallE A₁ B₁, .forallE A₂ B₂) => fun ht₁ ht₂ =>
      have ⟨ha₁, hb₁⟩ := ht₁.elim fun _ h => h.forallE_inv
      have ⟨ha₂, hb₂⟩ := ht₂.elim fun _ h => h.forallE_inv
      letI : Decidable ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ) :=
        decideAnd (go hΓ (A₁, A₂) ha₁ ha₂) fun ha =>
          go (hΓ.snoc ha₁) (B₁, B₂) hb₁ (ha.symm.snocConvTy hb₂.typeEq).left
      decidable_of_iff ((E[Γ] ⊢ A₁ ≡ A₂ typ) ∧ E[Γ.snoc A₁] ⊢ B₁ ≡ B₂ typ)
        ⟨fun ⟨ha, hb⟩ => .forallE_congr ha hb, fun h =>
          have ⟨ha, hb, _⟩ := TypeEq.forallE_inj hE hΓ h
          ⟨ha, hb⟩⟩
    | (t₁, t₂) => fun ht₁ ht₂ =>
      if let some ⟨h⟩ := compareHeads hE 128 t₁ t₂ then
        .isTrue (ht₁.elim fun _ h₁ => ht₂.elim fun _ h₂ => .ofDefEq (h.eq hΓ h₁ h₂))
      else
        let ⟨((x₁, _), _), h₁, _⟩ := normaliseType hE hΓ t₁ ht₁
        let ⟨((x₂, _), _), h₂, _⟩ := normaliseType hE hΓ t₂ ht₂
        decidable_of_iff (x₁ = x₂)
          ⟨fun h => .ofDefEq (h₁.defeq hE hΓ (h.symm ▸ h₂)),
            fun h => h₁.eq_of_defeq hE hΓ (h.sortEq hE hΓ h₁.typed) h₂⟩
  termination_by ts => sizeOf ts.1

variable {m : Nat}

def instArg (B : Expr ζ ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m) : Expr ζ ℓ n :=
  B.inst (a.subst σ)

def instArgImpl (B : Expr ζ ℓ (n + 1)) (σ : Subst ζ ℓ m n) (a : Expr ζ ℓ m) : Expr ζ ℓ n :=
  let v : Thunk (Expr ζ ℓ n) := ⟨fun _ => a.subst σ⟩
  B.subst fun i => if h : i.val < n then .var ⟨i.val, h⟩ else v.get

omit [Shortcuts E] in
@[csimp] theorem instArg_eq_instArgImpl : @instArg = @instArgImpl := by
  funext ζ ℓ n m B σ a
  unfold instArg Expr.inst instArgImpl
  apply congrArg (fun τ => B.subst τ)
  funext i
  cases i using Fin.lastCases with
  | last => simp [Thunk.get]
  | cast i => simp [Subst.id]

def syntaxView (t : Expr ζ ℓ n) : {w : View ζ (Expr ζ) ℓ n // w.denote id = t} := by
  cases t
  case forallE A B => exact ⟨.pi A B, rfl⟩
  all_goals exact ⟨.atom _ (by intros _ _ h; cases h), rfl⟩

instance syntaxEngine : Engine E where
  V := Expr ζ
  meaning := .mk fun {_ _} => id
  realize t := ⟨t, by simp⟩
  term := id
  closed := Expr.subst Fin.elim0
  pi := .forallE
  inst := instArg
  term_eq _ := by simp
  closed_eq _ := by rw [Erased.out_mk]; exact Expr.subst_closed _ _
  pi_eq _ _ := by simp
  inst_eq _ _ _ := by rw [Erased.out_mk]; rfl
  force := by
    rw [Erased.out_mk]
    exact fun hE hΓ t ht =>
      let ⟨T, hr, hw⟩ := typeHead hE hΓ 32 t ht
      let ⟨w, he⟩ := syntaxView T
      ⟨w, by rw [he]; exact ⟨hr, hw⟩⟩
  equal := by rw [Erased.out_mk]; exact checkTypeEq
  defeq := isDefEq

def infer (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (e : Expr ζ ℓ n) :
    DecidableExists fun t => E[Γ] ⊢ e : t := by
  have he (t : Expr ζ ℓ n) : (syntaxEngine (E := E)).meaning.out t = t :=
    (syntaxEngine (E := E)).term_eq t
  simpa [Inferred, he] using! inferValue (k := syntaxEngine) hE hΓ e

end Metalean.Checker.Safe
