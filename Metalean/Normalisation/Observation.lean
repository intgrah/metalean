/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Renaming
import Metalean.Typing.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {A B a b : Expr ζ ℓ n} {x y : Form E ℓ n .normal}

private theorem observeApp {Γ : Ctx ζ ℓ 0 n} (he : E[Γ] ⊢ a ≡ b : A) :
    E[Γ.snoc (.forallE A .prop)] ⊢ .app (.var (Fin.last n)) a.wk ≡
      .app (.var (Fin.last n)) b.wk : .prop := by
  have ⟨_, ht⟩ := he.regular
  have hd := Defeq.forallEDF (t₁' := .prop) ht .sortDF .sortDF
  have hv := Defeq.var (Γ := Γ.snoc (.forallE A .prop)) (v := Fin.last n)
    (by rw [Ctx.get_last]; exact hd.wk _)
  rw [Ctx.get_last] at hv
  exact hv.app (he.wk _)

private theorem observe (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a ⇓ x : A) :
    ∃ u d, E[Γ] ⊢ .forallE (.forallE A .prop) (.app (.var (Fin.last n)) a.wk) ⇓
      .forallE d (.ne (.app (.var (Fin.last n)) (x.rename Fin.castSucc))) : .sort u := by
  have ⟨_, _, ht⟩ : ∃ v z, E[Γ] ⊢ A ⇓ z : .sort v := by
    cases ha with
    | proof _ hr hc | term _ hr hc => exact ⟨_, _, hr.normal_type hc⟩
  have hd := normal_forallE ht (normal_sort _ _ .zero)
  let hσ := Embedding.wk hΓ ⟨_, hd.typed⟩
  have hw : E[Γ.snoc (.forallE A .prop)] ⊢ a.wk ⇓ x.rename Fin.castSucc : A.wk := by
    simpa [Expr.subst_wk] using! ha.map hσ
  have hΔ : E[Γ.snoc (.forallE A .prop)] ⊢ ok := hσ.target
  have hv := Neutral.var (hΔ.get (Fin.last n))
  have ⟨_, hf⟩ := hΔ.get (Fin.last n)
  rw [Ctx.get_last] at hv hf
  have hn := Neutral.app (B := .prop) hv (.refl .pi hf) hw ⟨_, .sortDF⟩
  refine ⟨_, _, normal_forallE hd (normal_type (observeApp ha.typed) (.ne hn.whne) ?_)⟩
  exact .ne .sort (by intro _ _ e; cases e) (by intros; contradiction) hn.whne hn
    (.ofDefEq .sortDF) (by intro u hu; cases hu; exact .refl .sort .sortDF)

theorem Coherent.terms (h : Coherent E ℓ) (hΓ : E[Γ] ⊢ ok)
    (he : E[Γ] ⊢ a ≡ b : A) (ht : E[Γ] ⊢ A ≡ B typ)
    (ha : E[Γ] ⊢ a ⇓ x : A) (hb : E[Γ] ⊢ b ⇓ y : B) : x = y := by
  have ⟨_, _, hx⟩ := observe hΓ ha
  have ⟨_, _, hy⟩ := observe hΓ hb
  have hd := ht.forallE_dom (Defeq.sortDF (l := .zero))
  have e := h.types hΓ (hd.forallE_congr (.ofDefEq (observeApp he))) hx hy
  exact Form.rename_injective (Fin.castSucc_injective _)
    (Form.app.inj (Form.ne.inj (Form.forallE.inj e).2)).2

end Metalean.Normalisation
