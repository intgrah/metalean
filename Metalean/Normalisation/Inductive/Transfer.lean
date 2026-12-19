/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Ordinary
public import Metalean.Normalisation.Inductive.Positive

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n} {P Q : CandidateFamily ζ ℓ}
  {A B a : Expr ζ ℓ n} {u v : Level ℓ} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {ls : Fin ι.nlevels → Level ℓ} {s : Fin ι.nsorts}
  {ps : Fin ι.nparams → Form E ℓ n .normal}
  {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}

private theorem FieldAccessible.of_computable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hP : Computes E P k) (hQ : Computes E Q k) (ha : E[Γ] ⊢ a : A)
    (he : E[Γ] ⊢ A ≡ B typ) (hu : rank u ≤ k) (ht : E[Γ] ⊩ B : .sort u)
    (h : FieldAccessible E P Γ A a) :
    FieldAccessible E Q Γ A a := by
  have hr := ht.decode hE hΓ
  have hc := (hr.fieldAccessible hE hP hΓ hu).mpr ⟨he.conv ha, h.conv he⟩
  exact ((hr.fieldAccessible hE hQ hΓ hu).mp hc).2.conv he.symm

private theorem Positive.atomic {x : Form E ℓ n .normal}
    (h : Positive E Γ u A) (hn : E[Γ] ⊢ A ⇓ x : .sort u) (hx : Atomic u x) :
    E[Γ] ⊩ A : .sort u := by
  by_cases hz : u = .zero
  · subst u
    exact .universe (Reducible.proof hn)
  cases h with
  | computed ht => exact ht
  | pi =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv hn
    generalize he : Level.imax _ _ = w at hx hz
    cases hx
    exact (hz rfl).elim
  | @ind _ _ _ η ls =>
    obtain ⟨_, _, _, _, rfl⟩ := hn.ind_inv
    generalize he : (E.get η).block.level{ls} = w at hx hz
    cases hx
    exact (hz rfl).elim

private theorem Computable.elimType_ind {b : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (ht : E[Γ] ⊩ A : .sort v) (hh : E[Γ] ⊢ A ↠ b.ind s is : .sort u)
    (hz : u ≠ .zero) (hu : rank u ≤ k) :
    ElimType E P (fun Δ T w => rank w ≤ k ∧ E[Δ] ⊩ T : .sort w) Γ (b.ind s is) := by
  obtain rfl := (Defeq.uniqTy hE hΓ ht.typed hh.defeq.left).sort_inj hE hΓ
  have ⟨_, hred⟩ := ht.sort_inv hE hΓ
  have .intro hr hc hs := hred
  obtain rfl := hr.unique hh
  cases b with
  | mk η ls ps as =>
    cases hc with
    | ne _ _ _ hn => cases hn
    | ind =>
      generalize he : (E.get η).block.level{ls} = w at hs
      cases hs with
      | proof => exact (hz he).elim
      | ind _ hb hd _ _ he =>
        refine he.mono (fun hΔ h => ⟨(hb h).trans hu, .universe (hd hΔ h).reducible⟩) ?_
        exact fun hΔ h => (hP.layer hE hΔ ((hb h).trans hu) (hd hΔ h)).symm

private theorem Computable.elimType_app {D : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (ht : E[Γ] ⊩ A : .sort v) (hh : E[Γ] ⊢ A ↠ .forallE D B : .sort u)
    (hz : u ≠ .zero) (hu : rank u ≤ k) :
    (∃ v, rank v ≤ k ∧ E[Γ] ⊩ D : .sort v) ∧
    ∀ x, P.atType E Γ D x →
      (∃ y, E[Γ] ⊢ x ⇓ y : D) ∧ ∃ v, rank v ≤ k ∧ E[Γ] ⊩ B.inst x : .sort v := by
  obtain rfl := (Defeq.uniqTy hE hΓ ht.typed hh.defeq.left).sort_inj hE hΓ
  have ⟨_, hred⟩ := ht.sort_inv hE hΓ
  have .intro hr hc hs := hred
  obtain rfl := hr.unique hh
  cases hc with
  | ne _ _ _ hn => cases hn
  | @pi _ _ _ _ _ _ u₁ u₂ =>
    generalize he : Level.imax u₁ u₂ = w at hs
    cases hs with
    | proof => exact (hz he).elim
    | @pi _ _ u₁ u₂ _ _ _ _ S Q hv hd hc =>
      rw [he, rank_imax _ hv] at hu
      have hd' : E[Γ] ⊩ D : .sort u₁ := by simpa using Computable.universe (hd (.id hΓ)).reducible
      have h₁ := (le_max_left (rank u₁) (rank u₂)).trans hu
      have h₂ := (le_max_right (rank u₁) (rank u₂)).trans hu
      refine ⟨⟨_, h₁, hd'⟩, fun x hx => ⟨(hP.eq hΓ h₁ hd' ▸ hx).reify hE hΓ, _, h₂, ?_⟩⟩
      have he := hP.layer hE hΓ h₁ (hd (.id hΓ))
      have hx' : S (.id hΓ) x := he ▸ (by simpa using hx)
      simpa [Expr.inst] using Computable.universe (hc (.id hΓ) x hx').reducible

private theorem Computes.projectedOrdinary {b : IndArgs ζ ℓ n ι} {c : Fin (ι.nctors s)}
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {q : Nat}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (h : (E.get b.head).block.Projection E s c) (hu : rank (E.get b.head).block.level{b.levels} ≤ k)
    (hb : ValidBlock E ℓ (E.get b.head).block)
    (hp : ∀ p, E[Γ] ⊩ b.params p : (E.get b.head).block.paramType b.levels b.params p)
    (hf : ∀ f : Fin (ι.ctors s c).nfields, f.val < q →
      P.atType E Γ (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f) (fs f))
    (f : Fin (ι.ctors s c).nfields) (hq : f.val < q) :
    E[Γ] ⊩ fs f : ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs f := by
  induction f using WellFoundedLT.induction with
  | ind f ih =>
    have ht := hb.fieldTypeAt (s := s) (c := c) hΓ hp f
      (fun g hg => ih g hg (Nat.lt_trans (show g.val < f.val from hg) hq))
    have hv : rank (((E.get b.head).block.ctors s c).ordinary f).level{b.levels} ≤
        rank (E.get b.head).block.level{b.levels} := by
      simp only [rank, Level.eval_inst]
      exact (hE.entryWF b.head).block.projection_field_level h f _
    exact hP.eq hΓ (hv.trans hu) ht ▸ hf f hq

theorem Positive.elimType (hE : EnvWF E) (_ : E[Γ] ⊢ ok) (hP : Computes E P k)
    (hu : rank u ≤ k) (h : Positive E Γ u A) :
    ElimType E P (fun Δ T v => rank v ≤ k ∧ E[Δ] ⊩ T : .sort v) Γ A := by
  let D : TypeFamily ζ ℓ := fun Δ T v => rank v ≤ k ∧ E[Δ] ⊩ T : .sort v
  let R : TypePredicate ζ ℓ := fun Δ T =>
    (∃ v, rank v ≤ k ∧ Positive E Δ v T) ∨ ElimType E P D Δ T
  have hc : ClosedUnderElim E P D (fun Δ T => ElimType E P D Δ T) := ElimType.closed
  refine .intro (R := R) ⟨?_, ?_, ?_, ?_, ?_⟩ (.inl ⟨u, hu, h⟩)
  · intro n Γ T hΓ hT
    rcases hT with ⟨u, _, ht⟩ | ht
    · have ⟨x, hn⟩ := ht.normal hE hΓ
      exact ⟨u, x, hn⟩
    · exact hc.normal hΓ ht
  · intro n m Γ Δ σ T hσ hT
    rcases hT with ⟨u, hu, ht⟩ | ht
    · exact .inl ⟨u, hu, ht.map hσ⟩
    · exact .inr (hc.map hσ ht)
  · intro n Γ T A B u hΓ hT hh hz
    rcases hT with ⟨v, hv, ht⟩ | ht
    · have ⟨_, hn⟩ := ht.normal hE hΓ
      obtain rfl := (Defeq.uniqTy hE hΓ hn.typed hh.defeq.left).sort_inj hE hΓ
      cases ht with
      | computed ht =>
        have ⟨hd, hb⟩ := ht.elimType_app hE hΓ hP hh hz hv
        refine ⟨hd, fun x _ hx => ?_⟩
        have ⟨hn, v, hv, ht⟩ := hb x hx
        exact ⟨hn, .inl ⟨v, hv, .computed ht⟩⟩
      | @pi _ _ u₁ u₂ A' B' hd hb =>
        have he := hh.unique (.refl .pi hh.defeq.left)
        cases he
        have hz' := (Level.imax_eq_zero_iff u₁ u₂).not.mp hz
        rw [rank_imax _ hz'] at hv
        have h₁ := (le_max_left (rank u₁) (rank u₂)).trans hv
        have h₂ := (le_max_right (rank u₁) (rank u₂)).trans hv
        refine ⟨⟨_, h₁, hd⟩, fun x _ hx => ?_⟩
        have hx' := hP.eq hΓ h₁ hd ▸ hx
        refine ⟨hx'.reify hE hΓ, .inl ⟨_, h₂, ?_⟩⟩
        simpa [Expr.inst] using hb (.id hΓ) x (by simpa using hx')
      | ind => cases hh.unique (.refl .ind hh.defeq.left)
    · have ⟨hd, hb⟩ := hc.app hΓ ht hh hz
      exact ⟨hd, fun x hx hx' => ⟨(hb x hx hx').1, .inr (hb x hx hx').2⟩⟩
  · intro n Γ ι b s c T is u hΓ hT hh hz h _ fs f hfs hf
    rcases hT with ⟨v, hv, ht⟩ | ht
    · have ⟨_, hn⟩ := ht.normal hE hΓ
      obtain rfl := (Defeq.uniqTy hE hΓ hn.typed hh.defeq.left).sort_inj hE hΓ
      cases ht with
      | computed ht =>
        have he := ht.elimType_ind hE hΓ hP hh hz hv
        have ⟨hd, ht⟩ := hc.field hΓ he (.refl .ind hh.defeq.right) hz h fs f hfs hf
        exact ⟨hd, .inr ht⟩
      | pi => cases hh.unique (.refl .pi hh.defeq.left)
      | @ind _ _ _ η ls ps _ _ as hb hp _ _ =>
        cases b with
        | mk η' ls' ps' as' =>
          have he := hh.unique (.refl .ind hh.defeq.left)
          cases he
          let b : IndArgs ζ ℓ n ι := ⟨η', ls', ps', as'⟩
          have hfs' g hg := hP.projectedOrdinary (b := b) hE hΓ h hv hb hp hf g hg
          have ht := hb.fieldTypeAt (s := s) (c := c) hΓ hp f hfs'
          have hv' : rank (((E.get η').block.ctors s c).ordinary f).level{ls'} ≤
              rank (E.get η').block.level{ls'} := by
            simp only [rank, Level.eval_inst]
            exact (hE.entryWF η').block.projection_field_level h f _
          exact ⟨⟨_, hv'.trans hv, ht⟩, .inl ⟨_, hv'.trans hv, .computed ht⟩⟩
    · have ⟨hd, hb⟩ := hc.field hΓ ht hh hz h fs f hfs hf
      exact ⟨hd, .inr hb⟩
  · intro n Γ ι b s c T is u hΓ hT hh hz h _ fs hfs hf j
    rcases hT with ⟨v, hv, ht⟩ | ht
    · have ⟨_, hn⟩ := ht.normal hE hΓ
      obtain rfl := (Defeq.uniqTy hE hΓ hn.typed hh.defeq.left).sort_inj hE hΓ
      cases ht with
      | computed ht =>
        have he := ht.elimType_ind hE hΓ hP hh hz hv
        exact .inr (hc.recursive hΓ he (.refl .ind hh.defeq.right) hz h fs hfs hf j)
      | pi => cases hh.unique (.refl .pi hh.defeq.left)
      | @ind _ _ _ η ls ps _ _ as hb hp ha _ =>
        cases b with
        | mk η' ls' ps' as' =>
          have he := hh.unique (.refl .ind hh.defeq.left)
          cases he
          let b : IndArgs ζ ℓ n ι := ⟨η', ls', ps', as'⟩
          have hfs' f := hP.projectedOrdinary (b := b) hE hΓ h hv hb hp (fun g _ => hf g) f f.isLt
          have hw := ComputableSubst.ofOrdinary _ hΓ hp hfs'
          have .intro _ _ _ _ _ hrec _ := hb
          have ht := (hrec ls' j).positive (a := b) hb hw rfl rfl (by simp [b]) hp ha
          have hv' := ((hE.entryWF η').block.ctors s c).recursiveBound hz j
          simp at hv'
          exact .inl ⟨_, hv'.trans hv, by simpa [Ctor.recursiveFieldExpr, RecField.instantiatedType] using ht⟩
    · exact .inr (hc.recursive hΓ ht hh hz h fs hfs hf j)

theorem Accessible.transfer {qs : Subst ζ ℓ ι.nparams n}
    {bs : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    (hE : EnvWF E) (hP : Computes E P k) (hQ : Computes E Q k)
    (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hu : rank (E.get η).block.level{ls} ≤ k)
    (hb : ValidBlock E ℓ (E.get η).block)
    (hp : ∀ p, E[Γ] ⊩ qs p : (E.get η).block.paramType ls qs p)
    (hi : ∀ i, ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ xs : Subst ζ ℓ (ι.arity i) m,
      (∀ j, E[Δ] ⊩ xs j : (E.get η).block.inputType ls (qs.comp σ) i xs j) →
      Positive E Δ ((E.get η).block.inputLevels i){ls} ((bs i).subst (Fin.append σ xs)))
    (hn : ∀ p, E[Γ] ⊢ qs p ⇓ ps p : (E.get η).block.paramType ls qs p)
    (hm : ∀ i, E[Γ ++ (E.get η).block.inputTele ls qs i] ⊢ bs i ⇓ as i :
      .sort ((E.get η).block.inputLevels i){ls})
    (h : Accessible E P Γ η s ls ps as a) :
    Accessible E Q Γ η s ls ps as a := by
  induction h using Accessible.rec
    (motive_2 := fun Γ A a _ => ∀ {B u}, E[Γ] ⊢ ok → E[Γ] ⊢ a : A →
      E[Γ] ⊢ A ≡ B typ → rank u ≤ k → Positive E Γ u B → FieldAccessible E Q Γ A a) with
  | @neutral n Γ ι η s ls ps as is a a₀ A z hh ht ha he =>
    refine .neutral hh ht ha ?_
    by_cases hpj : ∃ c, (E.get η).block.Projection E s c
    · have ⟨c, hj⟩ := hpj
      rw [hj.indices_eq is] at ht
      have hB := Positive.ind (s := s) (is := hj.indices) hb hp hi hj.no_indices.elim
      have hn' := normal_ind (is := hj.indices) (is' := hj.indices) hn hm hj.no_indices.elim
      have heq := TypeEq.ofDefEq (ht.defeq hE hΓ hn')
      exact he.transfer hE hΓ (hB.elimType hE hΓ hQ hu) heq
        (fun hΔ hT => (hP.eq hΔ hT.1 hT.2).trans (hQ.eq hΔ hT.1 hT.2).symm)
    let R : TypePredicate ζ ℓ := fun Δ A =>
      ∃ ps' as' is', E[Δ] ⊢ A ⇓ .ind η s ls ps' as' is' : .sort (E.get η).block.level{ls}
    refine .intro (R := R) ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨_, _, _, ht⟩
    · intro m Δ T _ hT
      have ⟨_, _, _, hT⟩ := hT
      exact ⟨_, _, hT⟩
    · intro m p Δ Θ τ T hw hT
      have ⟨_, _, _, hT⟩ := hT
      exact ⟨_, _, _, hT.map hw⟩
    · intro m Δ T D B v _ hT hr _
      have ⟨_, _, _, hT⟩ := hT
      have ⟨_, ht, hc⟩ := hT.type_inv
      cases hc with
      | ind => cases ht.unique hr
    · intro m Δ κ b t d T is' v _ hT hr _ hj
      have ⟨_, _, _, hT⟩ := hT
      have ⟨_, ht, hc⟩ := hT.type_inv
      cases hc with
      | ind =>
        cases b
        have hx := ht.unique hr
        cases hx
        exact (hpj ⟨d, hj⟩).elim
    · intro m Δ κ b t d T is' v _ hT hr _ hj
      have ⟨_, _, _, hT⟩ := hT
      have ⟨_, ht, hc⟩ := hT.type_inv
      cases hc with
      | ind =>
        cases b
        have hx := ht.unique hr
        cases hx
        exact (hpj ⟨d, hj⟩).elim
  | @ctor n Γ ι b s c ps as a fs rs fs' rs' hh hq hj hf hr ho hc ih =>
    let I := (E.get b.head).block
    let d : IndArgs ζ ℓ n ι := ⟨b.head, b.levels, qs, bs⟩
    have hI := (hE.entryWF b.head).block
    have ep p := (hn p).defeq hE hΓ (hq p)
    have ei := Normalises.inputs_defeq hE hI hΓ ep hm hj
    have hfields {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) :=
      hP.ordinary (s := s) (c := c) (fs := fs.comp σ) (qs := b.params.comp σ)
        (ps := qs.comp σ) hI hb hσ.target hz hu hQ
        (fun p => by simpa using (hp p).map hσ)
        (fun p => by simpa using (ep p).substitution hσ.typed)
        (fun f => by simpa using ho hσ f)
    apply Accessible.ctor hh hq hj hf hr (fun hσ f => by simpa using (hfields hσ f).2)
    intro m Δ σ hσ r
    have .intro _ _ _ _ _ hrec _ := hb
    have hw := ComputableSubst.ofOrdinary (s := s) (j := c) (fs := fs.comp σ)
      (ps := qs.comp σ) I hσ.target (fun p => by simpa using (hp p).map hσ)
      (fun f => (hfields hσ f).1)
    have ht := (hrec b.levels r).positive (a := d.subst σ) hb hw rfl rfl (by simp [d, IndArgs.subst])
      (fun p => by simpa [d, IndArgs.subst] using (hp p).map hσ)
      (fun i _ _ τ hτ xs hx => by
        simpa [d, IndArgs.subst] using hi i (hσ.comp hτ) xs
          (by simpa [d, IndArgs.subst, Subst.comp_assoc] using hx))
    have hu' := ((hI.ctors s c).recursiveBound hz r).trans hu
    simp at hu'
    have he := (hI.ctors s c).recursiveFieldExpr_congr (a₁ := d) (a₂ := b)
      (fds₁ := fs) (fds₂ := fs) hE (.id hΓ) r rfl rfl ep ei
      (fun f => by simpa [d] using (hfields (.id hΓ) f).1.typed)
    have he' := he.symm.substitution hσ.typed
    rw [Ctor.recursiveFieldExpr_subst (a := d)] at he'
    exact ih hσ r hσ.target ((hr r).typed.substitution hσ.typed) (.ofDefEq he') hu' ht
  | atom he hn hx hp hΓ ha ht hu hb =>
    have ⟨y, hy⟩ := hb.normal hE hΓ
    have e := he.symm.trans ht
    have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
    have eu := e.level_eq hE hΓ hn.typed hy.typed
    exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu
      (hb.atomic hy (eu ▸ ex ▸ hx)) (.atom he hn hx hp)
  | @pi n Γ A D C d c v f he hn hv hh hf ih B u hΓ ha ht hu hb =>
    have ⟨y, hy⟩ := hb.normal hE hΓ
    have e := he.symm.trans ht
    have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
    subst y
    cases hb with
    | computed hb =>
      exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu hb (.pi he hn hv hh hf)
    | ind => obtain ⟨_, _, _, _, h⟩ := hy.ind_inv; cases h
    | @pi _ _ u₁ u₂ D' C' hd hc =>
      have hz := (e.level_eq hE hΓ hn.typed hy.typed) ▸ hv
      have hz' := (Level.imax_eq_zero_iff u₁ u₂).not.mp hz
      rw [rank_imax _ hz'] at hu
      have ⟨ed, _, ec⟩ := e.forallE_inj hE hΓ
      apply FieldAccessible.pi he hn hv hh
      intro m Δ σ hσ x hx
      have hk := (le_max_left _ _).trans hu
      have hd' := ed.substitution hσ.typed
      rw [Q.conv hd', hQ.eq hσ.target hk (hd.map hσ)] at hx
      have he' := ec.substitution (SubstEq.extend hx.typed hσ.typed)
      have ht' := Defeq.app ((he.conv ha).substitution hσ.typed) (hd'.symm.conv hx.typed)
      rw [Expr.inst_subst_lift] at ht'
      exact ih hσ x (by rw [P.conv hd', hP.eq hσ.target hk (hd.map hσ)]; exact hx)
        hσ.target ht' he' ((le_max_right _ _).trans hu) (hc hσ x hx)
  | ind he hn hv h ih hΓ ha ht hu hb =>
    have ⟨y, hy⟩ := hb.normal hE hΓ
    have e := he.symm.trans ht
    have ex := hn.eq_of_defeq hE hΓ (e.sortEq hE hΓ hn.typed) hy
    subst y
    cases hb with
    | computed hb =>
      exact FieldAccessible.of_computable hE hΓ hP hQ ha ht hu hb (.ind he hn hv h)
    | pi => obtain ⟨_, _, _, _, _, _, h⟩ := forallE_inv hy; cases h
    | ind hb hp hi _ =>
      cases hy.canonical_type .ind with
      | ind hq hj _ => exact .ind he hn hv (ih hΓ hv hu hb hp hi hq hj)

end Metalean.Normalisation
