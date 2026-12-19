/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
  {s : Fin ι.nsorts} {a : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}

theorem ValidBlock.ind_of_fields (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get a.head).block.indexType a.levels s a.params is i)
    (hr : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m},
      let C := (E.get a.head).block.ctors s c
      (∀ f, E[Δ] ⊩ fs f : C.ordinaryFieldExpr a.levels (a.params.comp σ) fs f) →
      ∀ j, (ι.fields s c j).Nonrecursive →
      E[Δ] ⊩ C.recursiveFieldExpr (a.subst σ) fs j :
        .sort ((C.recursive j).level E (E.get a.head).block Level.param){a.levels}) :
    E[Γ] ⊩ a.ind s is : .sort (E.get a.head).block.level{a.levels} ∧
    ∀ {ps : Fin ι.nparams → Form E ℓ n .normal}
      {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal},
    (E.get a.head).block.level{a.levels} ≠ .zero →
    (∀ p, E[Γ] ⊢ a.params p ⇓ ps p : (E.get a.head).block.paramType a.levels a.params p) →
    (∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢ a.inputs i ⇓ as i :
      .sort ((E.get a.head).block.inputLevels i){a.levels}) →
    Computable E Γ (a.ind s is) = Terms E Γ (a.ind s is)
      (Accessible E (fun Γ => ComputableAt E Γ) Γ a.head s a.levels ps as) := by
  let u := (E.get a.head).block.level{a.levels}
  let P : CandidateFamily ζ ℓ := fun Γ => ComputableAt E Γ
  let D : TypeFamily ζ ℓ := fun Δ T v => rank v ≤ rank u ∧ E[Δ] ⊩ T : .sort v
  have hP : Computes E P (rank u) := Computes.computable hE _
  have ⟨ps, as, hp, hs⟩ := ha.reify hE hΓ hb
  have ⟨js, hj⟩ := Fin.exists_forall fun i => (hi i).reify hE hΓ
  have hn : E[Γ] ⊢ a.ind s is ⇓ .ind a.head s a.levels ps as js : .sort u :=
    normal_ind hp hs hj
  by_cases hz : u = .zero
  · have ht : E[Γ] ⊩ a.ind s is : .sort u :=
      hz.symm ▸ Computable.universe (Reducible.proof (hz ▸ hn))
    exact ⟨ht, fun h => (h hz).elim⟩
  have hm {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) p :
      E[Δ] ⊢ (a.subst σ).params p ⇓ (ps p).rename hσ.index :
        (E.get a.head).block.paramType a.levels (a.subst σ).params p := by
    simpa [IndArgs.subst] using (hp p).map hσ
  have hk {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) i :
      E[Δ ++ (E.get a.head).block.inputTele a.levels (a.subst σ).params i] ⊢
        (a.subst σ).inputs i ⇓ (as i).rename (Ren.liftN hσ.index (ι.arity i)) :
          .sort ((E.get a.head).block.inputLevels i){a.levels} := by
    simpa [IndArgs.subst] using (hs i).map_liftN hσ
  have he (Q : CandidateFamily ζ ℓ)
      (hq : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {T v}, E[Δ] ⊢ ok → D Δ T v →
        Q.atType E Δ T = P.atType E Δ T)
      {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ) :
      Accessible E P Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) =
        Accessible E Q Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) := by
    have hQ : Computes E Q (rank u) :=
      ⟨fun hΔ hv ht => (hq hΔ ⟨hv, ht⟩).trans (hP.eq hΔ hv ht)⟩
    have ht {R S : CandidateFamily ζ ℓ} (hR : Computes E R (rank u)) (hS : Computes E S (rank u)) {b}
        (h : Accessible E R Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) b) :
        Accessible E S Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
          (fun i => (as i).rename (Ren.liftN hσ.index _)) b :=
      h.transfer hE hR hS hσ.target hz le_rfl hb (ha.map hσ).params
        (fun i {_ _ _} hτ xs hx => .computed ((ha.map hσ).inputs i hτ xs hx)) (hm hσ) (hk hσ)
    exact funext fun b => propext ⟨ht hP hQ, ht hQ hP⟩
  have hc {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (hσ : Embedding E Γ Δ σ)
      {b : Expr ζ ℓ m} (ht : E[Δ] ⊢ b : (a.ind s is).subst σ)
      (hw : E[Δ] ⊢ b whnf)
      (hx : Accessible E P Δ a.head s a.levels (fun p => (ps p).rename hσ.index)
        (fun i => (as i).rename (Ren.liftN hσ.index _)) b) :
      ∃ y, E[Δ] ⊢ b ⇓ᵥ y : (a.ind s is).subst σ :=
    Accessible.canonical hE hσ.target hb hz (ha.map hσ).params (hm hσ) (hk hσ)
      (hr hσ) ht hw hx
  have hred : Reducible E Γ u (a.ind s is)
      (Terms E Γ (a.ind s is) (Accessible E P Γ a.head s a.levels ps as)) :=
    .intro (.refl .ind hn.typed) (hn.canonical_type .ind) (.ind hz (fun h => h.1)
      (fun hΔ h => by
        rw [hP.eq hΔ h.1 h.2]
        exact (h.2.decode hE hΔ).mono h.1) he hc
      ((Positive.ind (s := s) (is := is) hb ha.params (fun i _ _ _ hw xs hx =>
        .computed (ha.inputs i hw xs hx)) hi).elimType hE hΓ hP le_rfl))
  exact ⟨.universe hred, fun {_ _} _ hq ht => by
    rw [← funext fun p => (hp p).unique (hq p), ← funext fun i => (hs i).unique (ht i)]
    exact hred.eq_computable hE hΓ⟩

theorem ValidField.computable {ps : Subst ζ ℓ ι.nparams m} {σ : Subst ζ ℓ m n}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ m d}
    (hE : EnvWF E) (h : ValidField E ℓ I ls Δ ps fd)
    (w : ComputableSubst E Δ Γ σ) (he : (E.get a.head).block = I)
    (hl : a.levels = ls) (hps : ps.comp σ = a.params)
    (ha : ComputableArgs E Γ a)
    (hd : ¬ d.Nonrecursive → ∀ {n} {Γ : Ctx ζ ℓ 0 n} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
      {is : Subst ζ ℓ (ι.nindices s) n},
      (E.get b.head).block = I → E[Γ] ⊢ ok → ComputableArgs E Γ b →
      (∀ i, E[Γ] ⊩ is i : I.indexType b.levels s b.params is i) →
      E[Γ] ⊩ b.ind s is : .sort I.level{b.levels}) :
    E[Γ] ⊩ (fd.subst σ).type a : .sort (fd.level E I ls) := by
  induction h using ValidField.rec
    (motive_1 := fun {ι} I _ =>
      ∀ {n} {Γ : Ctx ζ ℓ 0 n} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
      {is : Subst ζ ℓ (ι.nindices s) n},
      (E.get b.head).block = I → E[Γ] ⊢ ok → ComputableArgs E Γ b →
      (∀ i, E[Γ] ⊩ is i : I.indexType b.levels s b.params is i) →
      E[Γ] ⊩ b.ind s is : .sort I.level{b.levels}) generalizing n with
  | @intro ι I jp ja ji jt jo jr jf ih n Γ b s is he hΓ ha hi =>
    subst I
    have hB := ValidBlock.intro jp ja ji jt jo jr jf
    exact (hB.ind_of_fields hE hΓ ha hi (fun {_ _ τ} hτ {c fs} hf j hj => by
      have ha' := ha.map hτ
      have w := ComputableSubst.ofOrdinary _ hτ.target
        ha'.params hf
      have h := ih b.levels j w rfl rfl (by simp) ha'
        (fun hn => (hn hj).elim)
      have hl : (b.subst τ).levels = b.levels := rfl
      simpa [Ctor.recursiveFieldExpr, RecField.instantiatedType, hl] using h)).1
  | const ht => exact ht.subst w
  | @pi ι I ls m Δ ps d t u b ht _ ih =>
    apply Computable.forallE hE w.target (ht.subst w)
    intro p Θ τ hτ x hx
    have hw := (w.map hτ).snoc (by simpa using hx)
    rw [RecField.type_subst, RecField.subst_subst, Subst.lift_comp_extend,
      IndArgs.subst_subst, Subst.wk_comp_extend]
    exact ih hw he hl (by
      rw [Subst.comp_assoc, Subst.wk_comp_extend, ← Subst.comp_assoc, hps]
      rfl) (ha.map hτ) (fun hn => hd fun | .pi h => hn h)
  | @leaf ι I ls m Δ ps s is hi =>
    simpa [RecField.level, RecField.subst, RecField.type, hl] using
      hd (is := is.comp σ) (fun h => nomatch h) he w.target ha (fun i => by
        simpa [← hps, hl] using (hi i).subst w)
  | @input ι I ls m Δ ps i xs hx =>
    simpa [RecField.level, RecField.subst, RecField.type, he, hl] using
      ha.inputs i (Embedding.id w.target) (xs.comp σ) (fun j => by
        simpa [hps, he, hl] using (hx j).subst w)
  | @nested ι I ls m Δ ps κ fields t η ds args us qs is _ hq _ hu hi ib ih =>
    let b : IndArgs ζ ℓ n ⟨κ, fields⟩ := ⟨η, us, qs.comp σ,
      fun i => ((args i).subst (σ.liftN _)).type (a.subst (Subst.wkN _))⟩
    have hargs : ComputableArgs E Γ b := ⟨fun p => by simpa [b] using (hq p).subst w,
      fun i _ Θ τ hτ xs hx => by
        have hw := (w.map hτ).extendFamily fun j => by
          rw [Inductive.inputTele_entry_subst, ← Subst.comp_assoc]
          exact hx j
        have hparam : (ps.comp (Subst.wkN (κ.arity i))).comp (Fin.append (σ.comp τ) xs) =
            (a.subst τ).params := by
          rw [Subst.comp_assoc, Subst.wkN_comp_append, ← Subst.comp_assoc, hps]
          rfl
        have hc := ih i hw he hl hparam (ha.map hτ) (fun hn => hd fun | .nested h => hn (h i))
        rw [hu i] at hc
        simpa [b] using hc⟩
    exact ib rfl w.target hargs
      (fun i => by simpa [b] using (hi i).subst w)

theorem ValidBlock.nonrecursive {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (ha : ComputableArgs E Γ a)
    (hf : ∀ f, E[Γ] ⊩ fs f : ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f)
    (j : Fin (ι.ctors s c).nrecFields) (hj : (ι.fields s c j).Nonrecursive) :
    let C := (E.get a.head).block.ctors s c
    E[Γ] ⊩ C.recursiveFieldExpr a fs j :
      .sort ((C.recursive j).level E (E.get a.head).block Level.param){a.levels} := by
  have .intro _ _ _ _ _ hr _ := hb
  have w := ComputableSubst.ofOrdinary _ hΓ ha.params hf
  simp only [RecField.level_instL, Level.inst_param_tuple]
  exact (hr a.levels j).computable hE w rfl rfl (by simp) ha (fun h => (h hj).elim)

theorem Computable.ind (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hb : ValidBlock E ℓ (E.get a.head).block) (ha : ComputableArgs E Γ a)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get a.head).block.indexType a.levels s a.params is i) :
    E[Γ] ⊩ a.ind s is : .sort (E.get a.head).block.level{a.levels} :=
  (hb.ind_of_fields hE hΓ ha hi (fun hσ => hb.nonrecursive hE hσ.target (ha.map hσ))).1

theorem Computable.ind_eq {ps : Fin ι.nparams → Form E ℓ n .normal}
    {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hb : ValidBlock E ℓ (E.get a.head).block)
    (ha : ComputableArgs E Γ a)
    (hi : ∀ i, E[Γ] ⊩ is i : (E.get a.head).block.indexType a.levels s a.params is i)
    (hz : (E.get a.head).block.level{a.levels} ≠ .zero)
    (hn : ∀ p, E[Γ] ⊢ a.params p ⇓ ps p : (E.get a.head).block.paramType a.levels a.params p)
    (hm : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢ a.inputs i ⇓ as i :
      .sort ((E.get a.head).block.inputLevels i){a.levels}) :
    Computable E Γ (a.ind s is) = Terms E Γ (a.ind s is)
      (Accessible E (fun Γ => ComputableAt E Γ) Γ a.head s a.levels ps as) :=
  (hb.ind_of_fields hE hΓ ha hi (fun hσ => hb.nonrecursive hE hσ.target (ha.map hσ))).2 hz hn hm

theorem Valid.ind (hE : EnvWF E) (hb : ValidBlock E ℓ (E.get a.head).block)
    (hp : ∀ p, E[Γ] ⊨ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊨ a.inputs i :
      .sort ((E.get a.head).block.inputLevels i){a.levels})
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get a.head).block.indexType a.levels s a.params is i) :
    E[Γ] ⊨ a.ind s is : .sort (E.get a.head).block.level{a.levels} := by
  constructor
  intro m Δ σ w
  rw [IndArgs.ind_subst]
  exact .ind hE w.target hb (.of_valid w hp ha) (fun i => by
    have h := (hi i).subst w
    rw [Inductive.indexType_subst] at h
    exact h)

variable {ps : Subst ζ ℓ ι.nparams n}

theorem ValidSubst.params {D : Inductive ζ ι}
    (hp : ∀ p, E[Γ] ⊨ ps p : D.paramType ls ps p) :
    ValidSubst E D.params{ls} Γ ps :=
  .of_valid ((D.forall_paramSubst ls (ps₂ := ps) (fun a _ => Valid E Γ a)).mpr hp)


end Metalean.Normalisation
