/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Lifting

import Metalean.Injectivity.Inversion
import Metalean.Meta.Judgement
import Metalean.Typing.Inductive

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {A x : Expr ζ ℓ n} {ι : IndSig} {F : Eliminator ζ ℓ n ι}

judgement Reflected (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A x : Expr ζ ℓ n) : Prop where

  E[Γ] ⊢ x ⇓ₙₑ z : A
  ──────────────────── neutral {z}
  Reflected E Γ A x

  E[Γ] ⊩ A : .prop
  ──────────────────── proof
  Reflected E Γ A x

structure Reflects (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a : Lifting ζ ℓ n) : Prop where
  apply : ∀ x, E[Γ] ⊩ x : a.type → Reflected E Γ a.type x →
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x

structure ReflectsInputs (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F : Eliminator ζ ℓ n ι) : Prop where
  input : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
    ∀ xs : Subst ζ ℓ (ι.arity i) m,
    (∀ j, E[Δ] ⊩ xs j : (E.get F.args.head).block.inputType F.args.levels (F.args.params.comp σ) i xs j) →
    Reflects E Δ ((inputLifting F i).subst (Fin.append σ xs))

theorem ReflectsInputs.map (hσ : Embedding E Γ Δ σ) (h : ReflectsInputs E Γ F) :
    ReflectsInputs E Δ (F.subst σ) := by
  constructor
  intro i k Θ τ hτ xs hx
  rw [inputLifting_subst, Lifting.subst_subst, Subst.liftN_comp_append]
  exact h.input i (hσ.comp hτ) xs (fun j => by
    simpa [Eliminator.subst, IndArgs.subst, Subst.comp_assoc] using hx j)

theorem ReflectsInputs.sectionAt (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get F.args.head).block) (ha : ComputableArgs E Γ F.args)
    (h : ReflectsInputs E Γ F) (i : Fin ι.nnestables) :
    let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)
    E[Ξ] ⊩ F.predicates i : .sort (F.predLevels i) ∧ E[Ξ] ⊩ F.sections i : F.predicates i := by
  let k := ι.arity i
  let xs : Subst ζ ℓ k (n + k) := Expr.boundVars n k 0
  have ⟨hΔ, hx⟩ := hb.inputArgs hE hΓ ha.params i
  have ht := ha.input hE hΓ hb i
  have hw := Embedding.wk hΔ ⟨_, ht.typed⟩
  have hr := h.input i ((Embedding.wkN hΔ).comp hw) (xs.comp Subst.wk) fun j => by
    have hj := (hx j).map hw
    rw [Inductive.inputType_subst] at hj
    simpa [Subst.comp_assoc] using hj
  have he' : Fin.append ((Subst.wkN k).comp Subst.wk) (xs.comp Subst.wk) = Subst.wk := by
    rw [← Subst.append_comp, Subst.append_wkN_boundVars, Subst.id_comp]
  rw [he'] at hr
  have hy := Computable.last hE hΔ ht
  rw [← Expr.subst_wk] at hy
  let Ξ := (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc (F.args.inputs i)
  have hn : E[Ξ] ⊢ Expr.var (Fin.last (n + k)) ⇓ₙₑ .var (Fin.last (n + k)) :
      (F.args.inputs i).subst Subst.wk := by
    simpa [Expr.subst_wk] using Neutral.var (hw.target.get (Fin.last (n + k)))
  have hh := hr.apply _ hy (.neutral hn)
  simpa [inputLifting, Lifting.subst, Expr.inst_subst_lift] using hh

theorem Reflects.const {u : Level ℓ} (ht : E[Γ] ⊩ A : .sort u) :
    Reflects E Γ (.const A u) := by
  constructor
  intro x hx _
  simpa [Lifting.const, Expr.inst, Expr.wk_subst_extend] using And.intro ht hx

theorem Reflects.pi {t : Expr ζ ℓ n} {u v : Level ℓ} {b : Lifting ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ t : .sort u)
    (hb : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ x, E[Δ] ⊩ x : t.subst σ → E[Δ] ⊩ b.type.subst (σ.extend x) : .sort v)
    (h : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ x, E[Δ] ⊩ x : t.subst σ → Reflects E Δ (b.subst (σ.extend x))) :
    Reflects E Γ (.pi t u b) := by
  have hπ := Computable.forallE (B := b.type) hE hΓ ht hb
  constructor
  intro f hf hr
  apply Computable.piValue hE hΓ ht
  intro m Δ σ hσ x hx
  have hc := hb hσ x hx
  have hc' := hc
  rw [← Expr.inst_subst_lift] at hc'
  have hp := hπ.map hσ
  rw [Expr.subst] at hp
  have hy := Computable.app hE hσ.target hp hc' (hf.map hσ) hx
  rw [Expr.inst_subst_lift] at hy
  apply (h hσ x hx).apply _ hy
  cases hr with
  | neutral hn =>
    have ⟨_, hx'⟩ := hx.reify hE hσ.target
    have hn' := Neutral.app (hn.map hσ) (.refl .pi hp.typed) hx' ⟨_, hc'.typed⟩
    rw [Expr.inst_subst_lift] at hn'
    exact .neutral hn'
  | proof hz =>
    have he := (Defeq.uniqTy hE hΓ hπ.typed hz.typed).sort_inj hE hΓ
    rw [(Level.imax_eq_zero_iff u v).mp he] at hc
    exact .proof hc

end Metalean.Normalisation
