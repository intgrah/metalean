/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Heads
public import Metalean.Normalisation.Inductive.InputSections
public import Metalean.Normalisation.Inductive.SectionReflection

import Metalean.Injectivity.Inversion
import Metalean.Typing.Env
import Metalean.Typing.Inductive

public section

namespace Metalean.Normalisation

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
  {is : Subst ζ ℓ (ι.nindices s) n} {A x : Expr ζ ℓ n} {a : Lifting ζ ℓ n}

theorem FieldAccessible.sectionAt (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : FieldAccessible E (fun Γ => ComputableAt E Γ) Γ A x)
    (ha : Section E Γ a) (he : E[Γ] ⊢ A ≡ a.type typ) (hx : E[Γ] ⊩ x : a.type) :
    E[Γ] ⊩ a.predicate.inst x : .sort a.level ∧ E[Γ] ⊩ a.value.inst x : a.predicate.inst x := by
  induction h using FieldAccessible.rec
    (motive_1 := fun {n} Γ {ι} η s ls ps as x _ =>
      ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ m n} {F : Eliminator ζ ℓ m ι}
        {is : Subst ζ ℓ (ι.nindices s) n},
      E[Δ] ⊨ ok → ValidEliminator E Δ F → ComputableSubst E Δ Γ σ → InputSections E Γ (F.subst σ) →
      F.args.head = η → F.args.levels = ls →
      F.level ≠ .zero → (E.get η).block.level{ls} ≠ .zero →
      (∀ p, E[Γ] ⊢ (F.args.params.comp σ) p ⇓ ps p :
        (E.get η).block.paramType ls (F.args.params.comp σ) p) →
      (∀ i, E[Γ ++ (E.get η).block.inputTele ls (F.args.params.comp σ) i] ⊢
        (F.args.subst σ).inputs i ⇓ as i : .sort ((E.get η).block.inputLevels i){ls}) →
      (∀ i, E[Γ] ⊩ is i : (E.get F.args.head).block.indexType
        F.args.levels s (F.args.params.comp σ) is i) →
      E[Γ] ⊩ x : (F.args.subst σ).ind s is →
      E[Γ] ⊩ (F.subst σ).apply s is x : motiveResult ((F.motive s).subst σ) is x) with
  | @neutral n Γ ι η s ls ps as _ _ _ _ _ hh _ hn m Δ σ F is hΔ hF w hs hη hl _ hz _ _ hi hx =>
    subst η ls
    have hf := hF.computable hE hΔ w (hs.reflects hE)
    exact hf.ofHeads hE w.target hi hz hx hh fun hy =>
      hF.reflected hE hΔ w (hs.reflects hE) s is hi _ hy (fun _ => ⟨_, _, hn⟩)
  | @ctor n Γ ι b s c ps as x fs rs _ _ hh hq hj _ hr ho hc ih m Δ σ F is hΔ hF w hs hη hl hu hz hp ha hi hx =>
    cases b with
    | mk η ls qs bs =>
      change F.args.head = η at hη
      change F.args.levels = ls at hl
      subst η ls
      let b : IndArgs ζ ℓ n ι := ⟨F.args.head, F.args.levels, qs, bs⟩
      let G := F.subst σ
      have hΓ := w.target
      have hf := hF.computable hE hΔ w (hs.reflects hE)
      have hI := (hE.entryWF F.args.head).block
      have ep p := (hp p).defeq hE hΓ (hq p)
      have ei := Normalises.inputs_defeq hE hI hΓ ep ha hj
      have hP := Computes.computable (ℓ := ℓ) hE (rank (E.get F.args.head).block.level{F.args.levels})
      have hfs f := (hP.ordinary
        hI hf.block hΓ hz le_rfl hP hf.args.params ep
        (fun f => by simpa using ho (.id hΓ) f) f).1
      have et j := (hI.ctors s c).recursiveFieldExpr_congr (a₁ := G.args) (a₂ := b)
        hE (.id hΓ) j rfl rfl ep ei (fun f => (hfs f).typed)
      have hrs j : E[Γ] ⊩ rs j : ((E.get F.args.head).block.ctors s c).recursiveFieldExpr G.args fs j := by
        have ht := hf.block.recursive hE hΓ hf.args hfs j
        have hj := hc (.id hΓ) j
        simp only [Expr.subst_id] at hj
        exact ((ht.decode hE hΓ).fieldAccessible hE hP hΓ ((hI.ctors s c).recursiveBound hz j)).mpr
          ⟨.defeqDF (et j).symm (hr j).typed, hj.conv (.ofDefEq (et j).symm)⟩
      have wf := w.extendOrdinary hfs
      apply hf.ofHeads hE hΓ hi hz hx hh
      intro hy
      apply hf.ctor hE hΓ hi hz hu hy ep ei hfs hrs
      intro j
      have hs' := hF.field hE hΔ w hs wf j
      have ih' := ih (.id hΓ) j hΓ hs'
      simp only [Expr.subst_id] at ih'
      exact (ih' (by rw [Eliminator.field_subst_type]; exact .ofDefEq (et j).symm)
        (by rw [Eliminator.field_subst_type]; exact hrs j)).2
  | atom ht hn hy _ => exact ha.atomic hE hΓ hn hy (ht.symm.trans he) hx
  | @pi n Γ A D B d c u f ht hn hu _ _ ih =>
    have e := ht.symm.trans he
    cases ha with
    | computed h => exact h _ hx
    | @pi _ _ t v w b hd hb hs =>
      have ⟨ed, _, eb⟩ := e.forallE_inj hE hΓ
      have hπ := Computable.forallE hE hΓ hd hb
      apply Computable.piValue hE hΓ hd
      intro m Δ σ hσ y hy
      have ed' := ed.substitution hσ.typed
      have eb' := eb.substitution (SubstEq.extend hy.typed hσ.typed)
      have hp := hπ.map hσ
      rw [Expr.subst] at hp
      have hc := hb hσ y hy
      rw [← Expr.inst_subst_lift] at hc
      have hz := Computable.app hE hσ.target hp hc (hx.map hσ) hy
      rw [Expr.inst_subst_lift] at hz
      have hd' := ComputableAt.intro (eq_typeName hy.typed.regular).symm hy
      exact ih hσ y (by rw [CandidateFamily.conv _ ed']; exact hd') hσ.target
        (hs hσ y hy) eb' hz
    | eliminate hΔ hF w hi hs =>
      have .intro hM _ _ _ := hF
      have hA := Computable.ind hE hΓ hM.args.block
        (.of_valid w hM.args.params hM.args.inputs) hi
      have ⟨_, hy⟩ := hA.reify hE hΓ
      have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
      have ⟨_, _, _, _, ey⟩ := hy.ind_inv
      cases ex.trans ey
  | @ind n Γ _ _ _ _ _ _ _ _ _ x ht hn hz _ ih =>
    have e := ht.symm.trans he
    cases ha with
    | computed h => exact h _ hx
    | @pi _ _ _ _ _ b hd hb _ =>
      have hπ := Computable.forallE hE hΓ hd hb
      have ⟨_, hy⟩ := hπ.reify hE hΓ
      have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
      have ⟨_, _, _, _, _, _, ey⟩ := forallE_inv hy
      cases ex.trans ey
    | @eliminate m _ Δ _ σ ι F s is hΔ hF w hi hs =>
      have hs' : InputSections E _ (F.subst σ) := ⟨hs⟩
      have hf := hF.computable hE hΔ w (hs'.reflects hE)
      have hA := Computable.ind
        hE hΓ hf.block hf.args hi
      have ⟨y, hy⟩ := hA.reify hE hΓ
      have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
      subst y
      have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s is x
      rw [hp, hv]
      have ht := Computable.motiveResult hE hΓ (hf.motives s) hi hx
      refine ⟨ht, ?_⟩
      by_cases hu : F.level = .zero
      · change E[Γ] ⊩ _ : Expr.sort F.level at ht
        rw [hu] at ht
        exact .of_proof hE hΓ ht (hf.typed hE hΓ hi hx)
      cases hy.canonical_type .ind with
      | ind hp ha _ => exact ih hΔ hF w hs' rfl rfl hu hz hp ha hi hx

theorem Valid.recr (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : ValidEliminator E Γ F)
    (hs : ∀ i, E[(Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)] ⊨ F.sections i : F.predicates i)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get F.args.head).block.indexType F.args.levels s F.args.params is i)
    (hx : E[Γ] ⊨ x : F.args.ind s is) :
    E[Γ] ⊨ F.apply s is x : Inductive.motiveResult (F.motive s) is x := by
  constructor
  intro m Δ σ w
  have .intro hm _ _ _ := h
  have hs' := InputSections.of_valid w hm hs
  have hi' i : E[Δ] ⊩ (is.comp σ) i :
      (E.get F.args.head).block.indexType F.args.levels s (F.args.params.comp σ) (is.comp σ) i := by
    have h := (hi i).subst w
    rw [Inductive.indexType_subst] at h
    exact h
  have hA := Computable.ind
    hE w.target hm.args.block (.of_valid w hm.args.params hm.args.inputs) hi'
  have hx' := hx.subst w
  rw [IndArgs.ind_subst] at hx'
  have ha := ((hA.decode hE w.target).fieldAccessible hE (Computes.computable hE _) w.target le_rfl).mp hx'
  have hsec := h.sectionAt hΓ w hs' hi'
  have hc := (ha.2.sectionAt hE w.target hsec (.ofDefEq hA.typed) hx').2
  have ⟨hp, hv⟩ := ofEliminator_inst (F.subst σ) s (is.comp σ) (x.subst σ)
  rw [hp, hv] at hc
  rw [Eliminator.apply_subst, Inductive.motiveResult_subst]
  exact hc

end Metalean.Normalisation
