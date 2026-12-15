/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Slow.Infer
import Metalean.Typing.Env
import Metalean.Typing.Inversion

public section

namespace Metalean.Checker.Slow

inductive Conversion.Decides {P : Prop} : Conversion (PLift P) → Prop where
  | yes (h : P) : Decides (pure ⟨h⟩)
  | no {err : Failure} : ¬P → Decides (throw err)

namespace Conversion.Decides

variable {P Q : Prop} {x : Conversion (PLift P)}

theorem spec (h : Decides x) : ∃ r, x.run = some r ∧ (r.isOk ↔ P) := by
  cases h with
  | yes hp => exact ⟨.ok ⟨hp⟩, rfl, fun _ => hp, fun _ => rfl⟩
  | @no err hn => exact ⟨.error err, rfl, by simp [Except.isOk, Except.toBool, hn]⟩

theorem terminates (h : Decides x) : x.run.isSome := by
  cases h <;> rfl

theorem complete (h : Decides x) (hp : P) : x.result.isOk := by
  cases h with
  | yes => rfl
  | no hn => exact (hn hp).elim

theorem bind {f : PLift P → Conversion (PLift Q)} (hx : Decides x)
    (hp : Q → P) (hf : ∀ a, Decides (f a)) : Decides (x >>= f) := by
  cases hx with
  | yes h => exact hf ⟨h⟩
  | @no err hn => exact no (err := err) (mt hp hn)

theorem sequenceLt {k : Nat} {P : Fin k → Prop}
    {f : (i : Fin k) → (∀ j < i, P j) → Conversion (PLift (P i))}
    (hf : ∀ i h, Decides (f i h)) : Decides (Fin.sequenceLtM f) := by
  have go (j : Nat) (hj : j ≤ k) (h : ∀ i : Fin k, i.val < j → P i) :
      Decides (Fin.sequenceLtM.go f j hj h) := by
    induction j, hj, h using Fin.sequenceLtM.go.induct with
    | case1 j hj h hlt ih =>
      rw [Fin.sequenceLtM.go, dite_eq_left hlt]
      exact bind (hf _ _) (fun hp => hp _) fun x => ih x.down
    | case2 j hj h hlt =>
      rw [Fin.sequenceLtM.go, dite_eq_right hlt]
      exact yes _
  exact go _ _ _

theorem sequence {k : Nat} {P : Fin k → Prop}
    {f : (i : Fin k) → Conversion (PLift (P i))}
    (hf : ∀ i, Decides (f i)) : Decides (Fin.sequenceM f) :=
  sequenceLt fun i _ => hf i

end Conversion.Decides

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem isDefEq_self (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e t : Expr ζ ℓ n}
    (he : E[Γ] ⊢ e : t) : Conversion.Decides (isDefEq hE hΓ t e e he he) := by
  rw [isDefEq, Expr.decEq?_self]
  exact .yes he

theorem isDefEq_of_prop_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t e₁ e₂ : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ t : .prop) (h₁ : E[Γ] ⊢ e₁ : t) (h₂ : E[Γ] ⊢ e₂ : t)
    (hs : sortOf hE hΓ t h₁.regular = pure ⟨.zero, ht⟩) :
    isDefEq hE hΓ t e₁ e₂ h₁ h₂ = pure ⟨.proofIrrel ht h₁ h₂⟩ := by
  rw [isDefEq]
  split
  · rfl
  rw [hs, pure_bind]
  simp

theorem checkTypeEq_of_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u v : Level ℓ}
    {t₁ t₂ : Expr ζ ℓ n} (h₁ : E[Γ] ⊢ t₁ : .sort u) (h₂ : E[Γ] ⊢ t₂ : .sort v)
    (hs₁ : sortOf hE hΓ t₁ ⟨_, h₁⟩ = pure ⟨u, h₁⟩)
    (hs₂ : sortOf hE hΓ t₂ ⟨_, h₂⟩ = pure ⟨v, h₂⟩)
    (ih : ∀ h, Conversion.Decides (isDefEq hE hΓ (.sort u) t₁ t₂ h₁ h)) :
    Conversion.Decides (checkTypeEq hE hΓ t₁ t₂ ⟨_, h₁⟩ ⟨_, h₂⟩) := by
  rw [checkTypeEq]
  split
  · exact .yes _
  simp only [hs₁, hs₂, pure_bind]
  split
  · subst v
    refine .bind (ih h₂) ?_ fun _ => .yes _
    intro ht
    have ⟨_, he⟩ := ht.sort_uniq hE hΓ
    exact he.retype hE hΓ h₁
  · rename_i hn
    apply Conversion.Decides.no
    intro ht
    have ⟨_, he⟩ := ht.sort_uniq hE hΓ
    exact hn (((Defeq.uniqTy hE hΓ h₁ he.left).trans
      (Defeq.uniqTy hE hΓ he.right h₂)).sort_inj hE hΓ)

theorem isDefEqParams_decides (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp₁ : ∀ p, E[Γ] ⊢ ps₁ p : (E.get η).block.paramType ls ps₁ p)
    (hp₂ : ∀ p, E[Γ] ⊢ ps₂ p : (E.get η).block.paramType ls ps₂ p)
    (ih : ∀ p h, Conversion.Decides (isDefEq hE hΓ _ (ps₁ p) (ps₂ p) (hp₁ p) h)) :
    Conversion.Decides (isDefEqParams hE hΓ η ls ps₁ ps₂ hp₁ hp₂) := by
  rw [isDefEqParams]
  exact .sequenceLt fun p _ => ih p _

theorem isDefEqIndices_decides (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (hi₁ : ∀ i, E[Γ] ⊢ is₁ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (hi₂ : ∀ i, E[Γ] ⊢ is₂ i : (E.get η).block.indexType ls s ps₂ is₂ i)
    (ih : ∀ i h, Conversion.Decides (isDefEq hE hΓ _ (is₁ i) (is₂ i) (hi₁ i) h)) :
    Conversion.Decides (isDefEqIndices hE hΓ η s ls is₁ is₂ hp hi₁ hi₂) := by
  rw [isDefEqIndices]
  exact .sequenceLt fun i _ => ih i _

theorem isDefEqCore_ind {t : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h₁ : E[Γ] ⊢ .ind η s ls ps₁ is₁ : t) (h₂ : E[Γ] ⊢ .ind η s ls ps₂ is₂ : t)
    (ip : ∀ p h, Conversion.Decides
      (isDefEq hE hΓ _ (ps₁ p) (ps₂ p) ((Defeq.ind_typed hE h₁).1 p) h))
    (ii : ∀ i h, Conversion.Decides
      (isDefEq hE hΓ _ (is₁ i) (is₂ i) ((Defeq.ind_typed hE h₁).2 i) h)) :
    Conversion.Decides (isDefEqCore hE hΓ t (.ind η s ls ps₁ is₁, .ind η s ls ps₂ is₂) h₁ h₂) := by
  have ⟨hp₁, hi₁⟩ := Defeq.ind_typed hE h₁
  have ⟨hp₂, hi₂⟩ := Defeq.ind_typed hE h₂
  rw [isDefEqCore.eq_def]
  simp only [dite_true, eq_self]
  refine .bind (isDefEqParams_decides hE hΓ hp₁ hp₂ ip) (fun h => (h.ind_inj hE hΓ).2.1) ?_
  intro hp
  exact .bind (isDefEqIndices_decides hE hΓ hp.down hi₁ hi₂ ii) (fun h => (h.ind_inj hE hΓ).2.2)
    fun _ => .yes _

theorem whnf_fixed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {e : Expr ζ ℓ n}
    (he : ∃ t, E[Γ] ⊢ e : t) (hc : headStep E e = none)
    (hs : whnfStep hE hΓ e he = throw (.reject .notDefEq)) :
    whnf hE hΓ e he = pure ⟨e, fun h => h⟩ := by
  have lift_some {α : Type} (x : α) : (liftM (some x) : Conversion α) = pure x := rfl
  rw [whnf, (Evaluates.done hc).complete]
  simp only [lift_some, pure_bind, hs]
  rfl

private theorem sortOf_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (u : Level ℓ)
    (ht : E[Γ] ⊢ .sort u typ) :
    sortOf hE hΓ (.sort u) ht = pure ⟨u.succ, .sortDF⟩ := by
  rw [sortOf, inferTyped, pure_bind]
  dsimp only
  rw [ensureSort, whnfType, whnf_fixed hE hΓ _ rfl (by rw [whnfStep.eq_def])]
  rfl

private theorem unitLike_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (u : Level ℓ)
    {e₁ e₂ : Expr ζ ℓ n} (h₁ : E[Γ] ⊢ e₁ : .sort u) (h₂ : E[Γ] ⊢ e₂ : .sort u) :
    isDefEqUnitLike hE hΓ (.sort u) e₁ e₂ h₁ h₂ = throw (.reject .notDefEq) := by
  rw [isDefEqUnitLike, sortOf_sort, pure_bind]
  simp only [Level.succ_ne_zero, ↓reduceDIte]
  rw [whnfType, whnf_fixed hE hΓ _ rfl (by rw [whnfStep.eq_def])]
  rfl

private inductive Former : Expr ζ ℓ n → Prop where
  | sort {u} : Former (.sort u)
  | forallE {d b} : Former (.forallE d b)
  | ind {ι : IndSig} {η : Head ζ (.inductive ι)} {s ls ps is} : Former (.ind η s ls ps is)
  | quot {η u α r} : Former (.quot η u α r)

private theorem Former.whnf (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {a : Expr ζ ℓ n}
    (ha : ∃ t, E[Γ] ⊢ a : t) (h : Former a) :
    Slow.whnf hE hΓ a ha = pure ⟨a, fun he => he⟩ := by
  cases h <;> exact whnf_fixed hE hΓ _ rfl (by rw [whnfStep.eq_def])

private theorem Former.eta (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (side : Side) {a b t : Expr ζ ℓ n}
    (ha : E[Γ] ⊢ a : t) (hb : E[Γ] ⊢ b : t) (h : Former a) :
    isDefEqEta hE hΓ side t b hb a ha = throw (.reject .notDefEq) ∧
    isDefEqStruct hE hΓ side t b hb a ha = throw (.reject .notDefEq) := by
  cases h <;> rw [isDefEqEta.eq_def, isDefEqStruct.eq_def] <;> exact ⟨rfl, rfl⟩

private theorem isDefEq_former (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u : Level ℓ}
    {a b : Expr ζ ℓ n} (h₁ : E[Γ] ⊢ a : .sort u) (h₂ : E[Γ] ⊢ b : .sort u)
    (ha : Former a) (hb : Former b)
    (hc : Conversion.Decides (isDefEqCore hE hΓ (.sort u) (a, b) h₁ h₂)) :
    Conversion.Decides (isDefEq hE hΓ (.sort u) a b h₁ h₂) := by
  rw [isDefEq]
  cases hd : a.decEq? b
  case «ok» hp => exact .yes (hp.down ▸ h₁)
  dsimp only
  rw [sortOf_sort, pure_bind]
  simp only [Level.succ_ne_zero, ↓reduceDIte]
  rw [ha.whnf hE hΓ ⟨_, h₁⟩, pure_bind]
  dsimp only
  rw [hb.whnf hE hΓ ⟨_, h₂⟩, pure_bind]
  dsimp only
  have ⟨he₁, hs₁⟩ := ha.eta hE hΓ .left h₁ h₂
  have ⟨he₂, hs₂⟩ := hb.eta hE hΓ .right h₂ h₁
  rw [hd, unitLike_sort, he₁, he₂, hs₁, hs₂]
  generalize isDefEqCore hE hΓ _ (a, b) h₁ h₂ = x at hc ⊢
  cases hc with
  | yes h => exact .yes h
  | @no err h => exact .no (err := .reject .notDefEq) h

theorem isDefEq_ind (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u : Level ℓ}
    (h₁ : E[Γ] ⊢ .ind η s ls ps₁ is₁ : .sort u)
    (h₂ : E[Γ] ⊢ .ind η s ls ps₂ is₂ : .sort u)
    (ip : ∀ p h, Conversion.Decides
      (isDefEq hE hΓ _ (ps₁ p) (ps₂ p) ((Defeq.ind_typed hE h₁).1 p) h))
    (ii : ∀ i h, Conversion.Decides
      (isDefEq hE hΓ _ (is₁ i) (is₂ i) ((Defeq.ind_typed hE h₁).2 i) h)) :
    Conversion.Decides (isDefEq hE hΓ (.sort u)
      (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) h₁ h₂) :=
  isDefEq_former hE hΓ h₁ h₂ .ind .ind (isDefEqCore_ind hE hΓ h₁ h₂ ip ii)

theorem isDefEqCore_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {v₁ v₂ : Level ℓ}
    {t : Expr ζ ℓ n} (h₁ : E[Γ] ⊢ .sort v₁ : t) (h₂ : E[Γ] ⊢ .sort v₂ : t) :
    Conversion.Decides (isDefEqCore hE hΓ t (.sort v₁, .sort v₂) h₁ h₂) := by
  rw [isDefEqCore.eq_def]
  by_cases hv : v₁ = v₂
  · subst v₂
    simp only [guardProofOr, eq_self, dite_true, pure_bind]
    exact .yes h₁
  simp only [guardProofOr, hv, ↓reduceDIte]
  exact .no (err := .reject .notDefEq) fun he =>
    hv ((TypeEq.ofDefEq (h₁.sort_inv.conv he)).sort_inj hE hΓ)

theorem isDefEq_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u v₁ v₂ : Level ℓ}
    (h₁ : E[Γ] ⊢ .sort v₁ : .sort u) (h₂ : E[Γ] ⊢ .sort v₂ : .sort u) :
    Conversion.Decides (isDefEq hE hΓ (.sort u) (.sort v₁) (.sort v₂) h₁ h₂) :=
  isDefEq_former hE hΓ h₁ h₂ .sort .sort (isDefEqCore_sort hE hΓ h₁ h₂)

theorem isDefEqCore_quot (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {v : Level ℓ} {t : Expr ζ ℓ n}
    {η : Head ζ .quot} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (h₁ : E[Γ] ⊢ .quot η v α₁ r₁ : t) (h₂ : E[Γ] ⊢ .quot η v α₂ r₂ : t)
    (ia : Conversion.Decides (isDefEq hE hΓ (.sort v) α₁ α₂
      h₁.quot_formation_inv.1 h₂.quot_formation_inv.1))
    (ir : ∀ h, Conversion.Decides (isDefEq hE hΓ (Quot.relType α₁) r₁ r₂
      h₁.quot_formation_inv.2 h)) :
    Conversion.Decides (isDefEqCore hE hΓ t (.quot η v α₁ r₁, .quot η v α₂ r₂) h₁ h₂) := by
  rw [isDefEqCore.eq_def]
  simp only [dite_true, eq_self]
  refine .bind ia (fun h => ((TypeEq.ofDefEq (h₁.quot_inv.conv h)).quot_inj hE hΓ).2.1) ?_
  intro ha
  exact .bind (ir _) (fun h => ((TypeEq.ofDefEq (h₁.quot_inv.conv h)).quot_inj hE hΓ).2.2)
    fun _ => .yes _

theorem isDefEq_quot (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u v : Level ℓ}
    {η : Head ζ .quot} {α₁ α₂ r₁ r₂ : Expr ζ ℓ n}
    (h₁ : E[Γ] ⊢ .quot η v α₁ r₁ : .sort u) (h₂ : E[Γ] ⊢ .quot η v α₂ r₂ : .sort u)
    (ia : Conversion.Decides (isDefEq hE hΓ (.sort v) α₁ α₂
      h₁.quot_formation_inv.1 h₂.quot_formation_inv.1))
    (ir : ∀ h, Conversion.Decides (isDefEq hE hΓ (Quot.relType α₁) r₁ r₂
      h₁.quot_formation_inv.2 h)) :
    Conversion.Decides (isDefEq hE hΓ (.sort u) (.quot η v α₁ r₁) (.quot η v α₂ r₂) h₁ h₂) :=
  isDefEq_former hE hΓ h₁ h₂ .quot .quot (isDefEqCore_quot hE hΓ h₁ h₂ ia ir)

theorem isDefEqCore_forallE (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t : Expr ζ ℓ n}
    {d₁ d₂ : Expr ζ ℓ n} {b₁ b₂ : Expr ζ ℓ (n + 1)}
    (h₁ : E[Γ] ⊢ .forallE d₁ b₁ : t) (h₂ : E[Γ] ⊢ .forallE d₂ b₂ : t)
    (ihd : Conversion.Decides (checkTypeEq hE hΓ d₁ d₂ h₁.forallE_inv.1 h₂.forallE_inv.1))
    (ihb : ∀ h, Conversion.Decides (checkTypeEq hE (hΓ.snoc h₁.forallE_inv.1)
      b₁ b₂ h₁.forallE_inv.2 h)) :
    Conversion.Decides (isDefEqCore hE hΓ t (.forallE d₁ b₁, .forallE d₂ b₂) h₁ h₂) := by
  rw [isDefEqCore.eq_def]
  dsimp only
  have ⟨_, _, _, _, ht⟩ := h₁.forallE_ty_inv
  refine .bind ?_ (fun h => TypeEq.ofDefEq (ht.conv h)) fun _ => .yes _
  rw [isForallEq]
  refine .bind ihd (fun h => (h.forallE_inj hE hΓ).1) ?_
  intro hd
  exact .bind (ihb _) (fun h => (h.forallE_inj hE hΓ).2.1) fun _ => .yes _

theorem isDefEq_forallE (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {u : Level ℓ}
    {d₁ d₂ : Expr ζ ℓ n} {b₁ b₂ : Expr ζ ℓ (n + 1)}
    (h₁ : E[Γ] ⊢ .forallE d₁ b₁ : .sort u) (h₂ : E[Γ] ⊢ .forallE d₂ b₂ : .sort u)
    (ihd : Conversion.Decides (checkTypeEq hE hΓ d₁ d₂ h₁.forallE_inv.1 h₂.forallE_inv.1))
    (ihb : ∀ h, Conversion.Decides (checkTypeEq hE (hΓ.snoc h₁.forallE_inv.1)
      b₁ b₂ h₁.forallE_inv.2 h)) :
    Conversion.Decides (isDefEq hE hΓ (.sort u)
      (.forallE d₁ b₁) (.forallE d₂ b₂) h₁ h₂) :=
  isDefEq_former hE hΓ h₁ h₂ .forallE .forallE (isDefEqCore_forallE hE hΓ h₁ h₂ ihd ihb)

end Metalean.Checker.Slow
