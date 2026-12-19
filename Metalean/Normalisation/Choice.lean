/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Read

import Metalean.Syntax.Inductive.Iota.Substitution
import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ Θ₁ Θ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {I : Inductive ζ ι} {d : FieldSig ι.toIndArity}
  {Ξ : Ctx ζ ι.nlevels 0 p} {ps : Subst ζ ι.nlevels ι.nparams p} {fd : RecField ζ ι.nlevels p d}
  {ls : Fin ι.nlevels → Level ℓ} {ρ : Subst ζ ℓ p n} {τ : Subst ζ ℓ p m}
  {fd₀ : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d} {x : Form.Choice E ℓ n d}

theorem ChoiceRead.normal (hE : EnvWF E) (hσ : Extension E Γ Δ σ)
    (hΞ : E[Ξ] ⊢ ok) (hd : RecFieldWF E I Ξ ps fd)
    (he : fd{ls}.subst ρ = fd₀)
    (hτ : E[Δ] ⊢ τ ≡ ρ.comp σ ⊣ Ξ{ls})
    (h : ChoiceRead E Γ F fd₀ q x) :
    ChoiceNormal Δ (fd{ls}.subst τ) (x.rename hσ.index) := by
  induction h generalizing m p with
  | skip => exact .skip
  | leaf =>
    cases hd with
    | leaf => exact .leaf
  | input =>
    cases hd with
    | input => exact .input
  | pi _ ih =>
    cases hd with
    | @pi _ _ _ t _ _ _ ht hb =>
      cases he
      have ht' := ht.instLevel ls
      have hdom := ht'.substitution_congr (hΞ.instLevel ls) hτ
      have hdom' : E[Δ] ⊢ ((t{ls}).subst ρ).subst σ ≡ (t{ls}).subst τ typ := by
        simpa using TypeEq.ofDefEq hdom.symm
      have hτ' := hτ.lift ⟨_, ht'⟩
      rw [← Subst.lift_comp ρ σ] at hτ'
      exact .pi (ih (hσ.snoc hdom') (hΞ.snoc ⟨_, ht⟩) hb rfl hτ')
  | @nested n Γ ι F κ fields t θ ds args₀ ls₀ ps₀ is₀ u ms cs qs es ms' cs' qs' es'
      _ hm hc _ _ ihq ihe =>
    cases hd with
    | @nested _ _ _ _ _ _ η _ args us rs is hrs hargs _ _ =>
      cases he
      let J := (E.get θ).block
      have hB := (hE.entryWF θ).block
      let r₁ := Subst.comp rs{ls} ρ
      let r₂ := Subst.comp rs{ls} τ
      have h₀ := hB.paramClosedWF us{ls}
      have hpar : E[Δ] ⊢ r₂ ≡ r₁.comp σ ⊣ J.params{us{ls}} := by
        apply Inductive.paramSubstEq
        intro i
        simpa [r₁, r₂, Subst.comp_assoc] using!
          ((hrs i).instLevel ls).substitution_congr (hΞ.instLevel ls) hτ
      have hpar' := hpar.symm h₀
      let ext {k : Nat} {Θ : Ctx ζ ℓ κ.nparams (κ.nparams + k)}
          (hΘ : TeleWF E (fun _ => True) J.params{us{ls}} Θ) :
          Extension E (Γ ++ Θ.substN r₁ k) (Δ ++ Θ.substN r₂ k) (σ.liftN k) :=
        (hσ.liftN (Θ.substN r₁ k) (by
          rw [Ctx.substN_substN]
          exact (hΘ.substitution hpar'.left).appendCtxWF hσ.target)).conv
          ((hΘ.substitution hpar.left).appendCtxWF hσ.target) (by
            rw [Ctx.substN_substN]
            exact ((hΘ.substN_congr h₀ hpar).append_id (.id hσ.target) (.id hσ.target)).1)
      apply ChoiceNormal.nested (fun s => ((hm s).atExt hσ).1) (fun s c => ((hc s c).atExt hσ).1)
      · intro s c j
        have hC := hB.ctors s c
        have hΘ := hC.ordinaryTele us{ls}
        have hτ' := hpar.liftN hΘ
        rw [← Ctx.instL_append, ← Subst.liftN_comp r₁ σ] at hτ'
        exact ihq s c j (ext hΘ) (hC.ordinaryCtx hB) (hC.recursive j) rfl hτ'
      · intro i
        have hΘ := hB.inputTele i hrs
        have hΘ' := (hB.inputs i).instLevel (Q := fun _ => True) us{ls} fun _ => trivial
        have hτ' := hB.liftInput i hrs hτ
        rw [← Subst.liftN_comp ρ σ] at hτ'
        exact ihe i (ext hΘ') (hΘ.appendCtxWF hΞ) (hargs i) rfl hτ'

theorem ChoiceRead.sound (G : Eliminator ζ ℓ m ι) (hE : EnvWF E)
    (hσ : Extension E Γ Δ σ) (hΞ : E[Ξ] ⊢ ok) (hd : RecFieldWF E I Ξ ps fd)
    (he : fd{ls}.subst ρ = fd₀)
    (hρ : E[Δ] ⊢ ρ.comp σ ⊣ Ξ{ls})
    (hτ : E[Θ₁] ⊢ ρ.comp σ ≡ τ ⊣ Ξ{ls})
    (h₁ : E[Θ₁] ⊢ Subst.id ⊣ Δ)
    (h₁₂ : E[Θ₂] ⊢ Subst.id ⊣ Θ₁) (h₂₁ : E[Θ₁] ⊢ Subst.id ⊣ Θ₂)
    (h : ChoiceRead E Γ F fd₀ q x) :
    ChoiceEq E Θ₁ (F.subst σ) G (fd₀.subst σ) (fd{ls}.subst τ)
      (q.subst σ) ((x.rename hσ.index).denote Θ₂ (fd{ls}.subst τ)) := by
  induction h generalizing m p with
  | skip =>
    cases fd <;> exact .skip
  | leaf =>
    cases hd with
    | leaf =>
      cases he
      exact .leaf
  | input =>
    cases hd with
    | input =>
      cases he
      exact .input
  | @pi n Γ ι F d t u b q x _ ih =>
    cases hd with
    | @pi _ _ _ t₀ _ _ b₀ ht hb =>
      cases he
      have hti := ht.instLevel ls
      have hdom := hti.substitution_congr (hΞ.instLevel ls) hτ
      have hdom' : E[Δ] ⊢ ((t₀{ls}.subst ρ).subst σ) ≡ t₀{ls}.subst (ρ.comp σ) typ := by
        rw [Expr.subst_subst]
        exact .ofDefEq (hti.substitution hρ)
      let hσ' := hσ.snoc hdom'
      have hρ' := SubstEq.lift ⟨_, hti⟩ hρ
      have hτ' := SubstEq.lift ⟨_, hti⟩ hτ
      have h₁' := h₁.snoc_id ⟨_, hti.substitution hρ⟩
      have ⟨h₂₁', h₁₂'⟩ := h₂₁.snoc_congr_id h₁₂ hdom
      have hq := ih (G.subst Subst.wk) hσ' (hΞ.snoc ⟨_, ht⟩) hb rfl
        (by simpa [SubstWF] using hρ') (by simpa using hτ') h₁' h₁₂' h₂₁'
      exact .pi (by simpa [hσ', Extension.snoc] using! hq)
  | @nested n Γ ι F κ fields t η ds args₀ lv ps₀ is u ms cs qs es ms' cs' qs' es'
      hr hm hc _ _ ihq ihe =>
    cases hd with
    | @nested _ _ _ _ _ _ _ _ args lv₀ ps₁ _ hps hargs _ _ =>
      cases he
      let B := (E.get η).block
      let lv₁ := lv₀{ls}
      let ps₀ := Subst.comp ps₁{ls} ρ
      let ps₂ := ps₀.comp σ
      let ps₃ := Subst.comp ps₁{ls} τ
      let r₀ := Eliminator.ofLiftings η lv₁ ps₀
        (fun i => ((args i){ls}.subst (ρ.liftN _)).interpret E (F.subst (Subst.wkN _)) (es i))
        ⟨u, ms, cs, qs⟩
      let r₁ := r₀.subst σ
      let r₂ := Eliminator.ofLiftings η lv₁ ps₃
        (fun i => ((args i){ls}.subst (τ.liftN _)).interpret E (G.subst (Subst.wkN _))
          (((es' i).rename (Ren.liftN hσ.index _)).denote
            (Θ₂ ++ B.inputTele lv₁ ps₃ i) ((args i){ls}.subst (τ.liftN _))))
        (Form.BlockElim.denote Θ₂ B lv₁ ps₃ ((Form.BlockElim.mk u ms' cs' qs').rename hσ.index))
      have hB := (hE.entryWF η).block
      have hps₂ (p) : E[Δ] ⊢ ps₂ p : B.paramType lv₁ ps₂ p := by
        simpa [ps₂, ps₀, Subst.comp_assoc, B, lv₁] using!
          ((hps p).instLevel ls).substitution hρ
      have hps₃ (p) : E[Θ₁] ⊢ ps₂ p ≡ ps₃ p : B.paramType lv₁ ps₂ p := by
        simpa [ps₂, ps₀, ps₃, Subst.comp_assoc, B, lv₁] using!
          ((hps p).instLevel ls).substitution_congr (hΞ.instLevel ls) hτ
      have hlift (i : Fin κ.nnestables) := by
        let k := κ.arity i
        let Θ := B.inputTele lv₁ ps₀ i
        have hΔ' := hB.inputTele i hps₂
        let hσ' := hσ.liftN Θ (by
          rw [Inductive.inputTele_subst]
          exact hΔ'.appendCtxWF hσ.target)
        have hΞ' := (hB.inputTele i hps).appendCtxWF hΞ
        have hρ' := hB.liftInput i hps hρ
        have hτ' := hB.liftInput i hps hτ
        have hΩ := (hB.inputs i).instLevel (Q := fun _ => True) lv₁ fun _ => trivial
        have he := hΩ.substN_congr (hB.paramClosedWF lv₁) (Inductive.paramSubstEq hps₃)
        have ⟨h₂₁', h₁₂'⟩ := he.append_id h₂₁ h₁₂
        have hq := ihe i (G.subst (Subst.wkN k)) hσ' hΞ' (hargs i) rfl
          (by simpa [B, Θ, Inductive.inputTele, ps₂, ps₀, lv₁, Subst.comp_assoc, SubstWF] using! hρ')
          (by simpa [ps₂, ps₀, Subst.comp_assoc] using! hτ')
          (by simpa [B, Θ, Inductive.inputTele] using h₁.append_id hΔ') h₁₂' h₂₁'
        rw [Eliminator.wkN_subst] at hq
        simpa [B, Θ, hσ', Extension.liftN] using! hq
      have hcases (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) (j : Fin (κ.ctors s c).nrecFields) :
          ChoiceEq E (Θ₁ ++ (B.ctors s c).ordinaryFieldTele lv₁ ps₂)
            (r₁.subst (Subst.wkN _)) (r₂.subst (Subst.wkN _))
            (r₁.args.recField E s c j) (r₂.args.recField E s c j)
            ((qs s c j).subst (σ.liftN _)) (r₂.choices s c j) := by
        let k := (κ.ctors s c).nfields
        let Θ := (B.ctors s c).ordinaryFieldTele lv₁ ps₀
        have hC := hB.ctors s c
        have hΔ' := hC.ordinaryFieldTele hps₂
        let hσ' := hσ.liftN Θ (by
          rw [Ctor.ordinaryFieldTele_subst]
          exact hΔ'.appendCtxWF hσ.target)
        have hΩ := hC.ordinaryTele lv₁
        have hρ' := (Inductive.paramSubstEq hps₂).liftN hΩ
        have hτ' := (Inductive.paramSubstEq hps₃).liftN hΩ
        rw [← Ctx.instL_append] at hρ' hτ'
        have he := hΩ.substN_congr (hB.paramClosedWF lv₁) (Inductive.paramSubstEq hps₃)
        have ⟨h₂₁', h₁₂'⟩ := he.append_id h₂₁ h₁₂
        have hq := ihq s c j (r₂.subst (Subst.wkN k)) hσ' (hC.ordinaryCtx hB)
          (hC.recursive j) rfl
          (by simpa [B, Θ, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, ps₂, SubstWF, k] using! hρ')
          (by simpa [ps₂, k] using! hτ')
          (by simpa [B, Θ, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] using h₁.append_id hΔ')
          h₁₂' h₂₁'
        rw [Eliminator.wkN_subst, IndArgs.recField_subst] at hq
        change ChoiceEq E _ (r₁.subst (Subst.wkN k)) _ _ _ _ _ at hq
        simp only [hσ', Extension.liftN] at hq
        exact hq
      have hm' (s : Fin κ.nsorts) :=
        (((hm s).atExt hσ).2.sound (by simpa using h₁.comp h₁₂)).substitution h₂₁
      have hc' (s : Fin κ.nsorts) (c : Fin (κ.nctors s)) :=
        (((hc s c).atExt hσ).2.sound (by simpa using h₁.comp h₁₂)).substitution h₂₁
      exact .nested (fun i => by simpa using! hlift i) hr
        (fun s => by simpa [r₀] using! hm' s)
        (fun s c => by simpa [r₀] using! hc' s c)
        (fun s c j => by simpa [r₀, r₁, r₂, Subst.wkN_comp_liftN] using! hcases s c j)

end Metalean.Normalisation
