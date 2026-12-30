/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Reification

import Metalean.Meta.Judgement

public section

namespace Metalean

open Normalisation
open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} {a b A B : Expr ζ ℓ n}

theorem reflectDefeq (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (w : Extension E Γ Δ σ)
    (ha : E[Γ] ⊢ a : A) (hb : E[Γ] ⊢ b : B)
    (he : E[Δ] ⊢ a.subst σ ≡ b.subst σ : A.subst σ) :
    E[Γ] ⊢ a ≡ b : A := by
  have ha' := computes hE hΓ ha
  have hb' := computes hE hΓ hb
  have eq := Form.rename_injective w.inj
    (((ha'.read hE).map w).eq_of_defeq hE w.target he ((hb'.read hE).map w))
  exact ha'.defeq hE hΓ (eq.symm ▸ hb')

theorem reflectSubst (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (w : Extension E Γ Δ σ)
    {Ξ : Ctx ζ ℓ 0 k} {τ : Subst ζ ℓ k n} (hΞ : E[Ξ] ⊢ ok)
    (hτ : ∀ i, ∃ T, E[Γ] ⊢ τ i : T) (hs : E[Δ] ⊢ τ.comp σ ⊣ Ξ) :
    E[Γ] ⊢ τ ⊣ Ξ := by
  induction hΞ with
  | nil => exact nofun
  | @snoc k Ξ t hΞ ht ih =>
    have h := ih (τ := Subst.wk.comp τ) (fun i => hτ i.castSucc)
      (by rw [Subst.comp_assoc]; exact hs.wk_comp)
    have ⟨_, he⟩ := hτ (Fin.last k)
    have ⟨_, hT⟩ := he.regular
    have ⟨_, ht⟩ := ht
    have hU := ht.substitution h
    have hy : E[Δ] ⊢ (τ (Fin.last k)).subst σ : (t.subst (Subst.wk.comp τ)).subst σ := by
      simpa [Expr.wk_subst, Subst.comp_assoc] using hs (Fin.last k)
    have ht' := Defeq.uniqTy hE w.target (he.substitution w.typed) hy
    have hconv := reflectDefeq hE hΓ w hT hU
      (ht'.sortEq hE w.target (hT.substitution w.typed))
    have hx := SubstEq.extend (Defeq.defeqDF hconv he) h
    rwa [Subst.extend_wk_comp] at hx

/-- If the image of `a` under the embedding is typable in `Δ`, then `a` is typable in `Γ`. -/
structure Strengthens (w : Embedding E Γ Δ σ) (a : Expr ζ ℓ n) : Prop where
  infer : ∀ {T}, E[Δ] ⊢ a.subst σ : T → ∃ A, E[Γ] ⊢ a : A

namespace Strengthens

variable {w : Embedding E Γ Δ σ} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)

include hE

theorem inferType {T : Expr ζ ℓ m} (h : Strengthens w a) (ha : E[Δ] ⊢ a.subst σ : T) :
    ∃ A u, E[Γ] ⊢ a : A ∧ E[Γ] ⊢ A : .sort u ∧ E[Δ] ⊢ A.subst σ ≡ T : .sort u := by
  have ⟨_, hb⟩ := h.infer ha
  have ⟨_, ht⟩ := hb.regular
  have he := Defeq.uniqTy hE w.target (hb.substitution w.typed) ha
  exact ⟨_, _, hb, ht, he.sortEq hE w.target (ht.substitution w.typed)⟩

include hΓ

theorem check (h : Strengthens w a) (hA : E[Γ] ⊢ A typ)
    (ha : E[Δ] ⊢ a.subst σ : A.subst σ) :
    E[Γ] ⊢ a : A := by
  have ⟨_, _, hb, ht, he⟩ := h.inferType hE ha
  have ⟨_, hA⟩ := hA
  exact .defeqDF (reflectDefeq hE hΓ w.toExtension ht hA he) hb

theorem family {es As : Fin k → Expr ζ ℓ n} (ih : ∀ i, Strengthens w (es i))
    (ht : ∀ i, (∀ j, j < i → E[Γ] ⊢ es j : As j) → E[Γ] ⊢ As i typ)
    (he : ∀ i, E[Δ] ⊢ (es i).subst σ : (As i).subst σ) (i : Fin k) :
    E[Γ] ⊢ es i : As i := by
  induction i using WellFoundedLT.induction with
  | ind i hlt => exact (ih i).check hE hΓ (ht i hlt) (he i)

theorem quotient {α r : Expr ζ ℓ n} {u : Level ℓ}
    (iα : Strengthens w α) (ir : Strengthens w r)
    (hα : E[Δ] ⊢ α.subst σ : .sort u) (hr : E[Δ] ⊢ r.subst σ : Quot.relType (α.subst σ)) :
    E[Γ] ⊢ α : .sort u ∧ E[Γ] ⊢ r : Quot.relType α := by
  have hα' := iα.check hE hΓ ⟨_, .sortDF (l := u)⟩ hα
  exact ⟨hα', ir.check hE hΓ ⟨_, Quot.relType_congr hα'⟩ (by simpa [Quot.relType] using hr)⟩

end Strengthens

theorem liftTypable {τ : Subst ζ ℓ k n}
    (hΓ : E[Γ.snoc A] ⊢ ok) (hτ : ∀ i, ∃ T, E[Γ] ⊢ τ i : T) :
    ∀ i, ∃ T, E[Γ.snoc A] ⊢ τ.lift i : T := by
  simp only [Fin.forall_fin_succ', Subst.lift_castSucc, Subst.lift_last]
  exact ⟨fun i => (hτ i).imp' Expr.wk (fun _ h => h.wk A), _, hΓ.varLast⟩

theorem liftTypableN {j : Nat} {τ : Subst ζ ℓ k n} {Ξ : Ctx ζ ℓ n (n + j)}
    (hΓ : E[Γ ++ Ξ] ⊢ ok) (hτ : ∀ i, ∃ T, E[Γ] ⊢ τ i : T) :
    ∀ i, ∃ T, E[Γ ++ Ξ] ⊢ τ.liftN j i : T := by
  induction Ξ using Tele.addInduction with
  | nil => exact hτ
  | snoc j Ξ A ih => exact liftTypable hΓ (ih hΓ.init)

/--
A choice that checks after embedding also checks at the original field when the field,
predicates and motives are well formed.
-/
structure StrengthensChoice (w : Embedding E Γ Δ σ) {α : IndArity} {d : FieldSig α}
    (q : FieldElim ζ ℓ n d) : Prop where
  check : ∀ {fields} {F : Eliminator ζ ℓ n ⟨α, fields⟩}
    {r : Nat} {Ξ : Ctx ζ α.nlevels 0 r} {ps : Subst ζ α.nlevels α.nparams r}
    {fd : PosField ζ α.nlevels r d} {ρ : Subst ζ ℓ r n},
    E[Ξ] ⊢[(E.get F.args.head).block; ps] fd pos →
    E[Ξ] ⊢ ok →
    E[Γ] ⊢ ok →
    Subst.comp ps{F.args.levels} ρ = F.args.params →
    PredicatesWF E Γ F →
    (∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) →
    E[Γ] ⊢ ρ ⊣ Ξ{F.args.levels} →
    letI b := fd{F.args.levels}.subst ρ
    E[Δ] ⊢ [F.subst σ; b.subst σ] q.subst σ ≡ [F.subst σ; b.subst σ] q.subst σ →
    E[Γ] ⊢ [F; b] q ≡ [F; b] q

variable {w : Embedding E Γ Δ σ} {ι : IndSig} {F : Eliminator ζ ℓ n ι}

/--
The motives and methods strengthen along `w`, and the choices strengthen under
the ordinary field telescopes.
-/
judgement StrengthensBlock (w : Embedding E Γ Δ σ) : BlockElim ζ ℓ n ι → Prop where

  ∀ s, Strengthens w (ms s)
  ∀ s c, Strengthens w (cs s c)
  ∀ s c j {Θ : Ctx ζ ℓ n (n + (ι.ctors s c).nfields)} (h : E[Γ ++ Θ] ⊢ ok),
    StrengthensChoice (w.liftN h) (qs s c j)
  ──────────────────── mk {u} {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n}
    {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nposFields) →
      FieldElim ζ ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
  StrengthensBlock w (.mk u ms cs qs)

theorem StrengthensBlock.check (ib : StrengthensBlock w F.blockElim)
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hP : PredicatesWF E Γ F)
    (hm : ∀ s, E[Δ] ⊢ (F.subst σ).motive s : (F.subst σ).motiveType s E)
    (hc : ∀ s c, E[Δ] ⊢ (F.subst σ).minor s c : (F.subst σ).caseFnType E s c)
    (hq : ∀ s c j,
      letI G := F.subst σ
      E[Δ ++ ((E.get G.args.head).block.ctors s c).ordinaryFieldTele G.args.levels G.args.params] ⊢
        [G.subst (Subst.wkN _); G.args.posField E s c j] G.choices s c j ≡
        [G.subst (Subst.wkN _); G.args.posField E s c j] G.choices s c j) :
    (∀ s, E[Γ] ⊢ F.motive s : F.motiveType s E) ∧
    (∀ s c, E[Γ] ⊢ F.minor s c : F.caseFnType E s c) ∧
    (∀ s c j,
      E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊢
        [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j ≡
        [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j) := by
  have ⟨im, ic, iq⟩ := ib
  have hI := (hE.entryWF F.args.head).block
  have hmot s := (im s).check hE hΓ (hI.motiveType hΓ hP.params fun i =>
    (hP.inputs i).type)
    (by simpa using! hm s)
  have hchoices s c j :
      E[Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params] ⊢
        [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j ≡
        [F.subst (Subst.wkN _); F.args.posField E s c j] F.choices s c j := by
    have hC := hI.ctors s c
    have h := (hC.ordinaryFieldTele hP.params).appendCtxWF hΓ
    have hΞ := hC.ordinaryTele F.args.levels
    have hρ := (paramSubstEq hP.params).liftN hΞ
    rw [← Ctx.instL_append] at hρ
    apply (iq s c j h).check (hC.positive j) (hC.ordinaryCtx hI)
      h (by simp) hP.wkN (Defeq.motives_wkN hmot) hρ
    change E[_] ⊢
      [_; (F.args.posField E s c j).subst _] _ ≡
      [_; (F.args.posField E s c j).subst _] _
    simpa using! hq s c j
  have hmin s c := (ic s c).check hE hΓ
    (Eliminator.caseFnType_congr hE hΓ s c rfl rfl hP.params hP.inputs rfl hmot (hchoices s c)).left
    (by simpa using! hc s c)
  exact ⟨hmot, hmin, hchoices⟩

end Metalean
