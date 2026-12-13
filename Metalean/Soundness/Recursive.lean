/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Projection

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {ms : Fin ι.nsorts → Expr ζ ℓ m}
  {cs : (i : Fin ι.nsorts) → Fin (ι.nctors i) → Expr ζ ℓ m}
  {is : Fin (ι.nindices s) → Expr ζ ℓ m} {a : Expr ζ ℓ m}

theorem canonical_eq {σ τ : Args ζ ℓ n s} (hE : EnvWF E)
    (h : E[Δ] ⊢ σ ≡ τ ⊣ (E.get η).block.recrTele η s ls l) :
    canonical E Δ η s ls l σ = canonical E Δ η s ls l τ := by
  have ht : E[(E.get η).block.recrTele η s ls l] ⊢ ok := by
    simpa using ((hE.entryWF η).block.recrTele (s := s) (ls := ls) (l := l)).appendCtxWF .nil
  funext i
  have ⟨_, e⟩ := h.get i ht
  exact name_eq (.ofDefEq e) (h i)

theorem motive_agrees (hE : EnvWF E) (hw : E[Γ] ⊢ ok) (e : E[Δ] ⊢ σ ≡ τ ⊣ Γ)
    (hp : ∀ i, E[Γ] ⊢ ps i : (E.get η).block.paramType ls ps i)
    (hi : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (ha : E[Γ] ⊢ a : .ind η s ls ps is)
    {t : Expr ζ ℓ n}
    (hm : project E Δ t (eval E Δ ((E.get η).block.motiveType η ls ps l s) σ ρ,
      eval E Δ (ms s) σ ρ) = eval E Δ (ms s) σ ρ)
    (em : eval E Δ (ms s) σ ρ = eval E Δ (ms s) τ ρ)
    (ei : ∀ i, eval E Δ (is i) σ ρ = eval E Δ (is i) τ ρ)
    (ea : eval E Δ a σ ρ = eval E Δ a τ ρ) :
    eval E Δ (Inductive.motiveResult (ms s) is a) σ ρ =
      eval E Δ (Inductive.motiveResult (ms s) is a) τ ρ := by
  have hb := (hE.entryWF η).block
  have ht := hb.motiveTele (s := s) hw hp
  have hj := SubstEq.extendFamily (hb.indexTele (s := s) hp) e.left
    (xs₁ := fun i => (is i).subst σ) (xs₂ := fun i => (is i).subst τ)
    (fun i => by
      rw [Inductive.indexTele_entry_subst _ _ s ps σ (fun i => (is i).subst σ) i]
      simpa using (hi i).substitution_congr hw e)
  have q := (Spine.nil (σ := σ) (z := eval E Δ (ms s) σ ρ) σ).append
    ((E.get η).block.indexTele ls s ps) (fun i => (is i).subst σ)
    (fun i => (is i).subst τ) (fun i => eval E Δ (is i) σ ρ)
  rw [Tele.nil_append] at q
  have k := ((q.snoc (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
    (fun i => .var ⟨m + i.val, by omega⟩)) (a.subst σ) (a.subst τ) (eval E Δ a σ ρ)).agree
    (A := .sort l) (ht.appendCtxWF hw) (by
      refine SubstEq.extend ?_ hj
      have hz (i : Fin (ι.nindices s)) :
          Fin.append σ (fun i => (is i).subst σ) ⟨m + i.val, by omega⟩ = (is i).subst σ :=
        Fin.append_right σ (fun i => (is i).subst σ) i
      simpa [hz] using ha.substitution_congr hw e) hm).1
  simp only [Inductive.motiveResult, eval_app, eval_apps, ← em, ← ea, ← ei]
  exact k

variable (hE : EnvWF E) (hw : E[Γ] ⊢ ok) (e : E[Δ] ⊢ σ ≡ τ ⊣ Γ)
    (hal : (E.get η).block.RecAllowed ls l)
    (hp : ∀ i, E[Γ] ⊢ ps i : (E.get η).block.paramType ls ps i)
    (hm : ∀ i, E[Γ] ⊢ ms i : (E.get η).block.motiveType η ls ps l i)
    (hc : ∀ i k, E[Γ] ⊢ cs i k : (E.get η).block.caseFnType η ls ps ms i k)
    (ep : ∀ i, eval E Δ (ps i) σ ρ = eval E Δ (ps i) τ ρ)
    (em : ∀ i, eval E Δ (ms i) σ ρ = eval E Δ (ms i) τ ρ)
    (ec : ∀ i k, eval E Δ (cs i k) σ ρ = eval E Δ (cs i k) τ ρ)

include hE hw e hal hp hm hc ep em ec

theorem recursive_agrees
    (hi : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (ha : E[Γ] ⊢ a : .ind η s ls ps is)
    {t : Expr ζ ℓ n}
    (hf : project E Δ t (eval E Δ ((E.get η).block.motiveType η ls ps l s) σ ρ,
      eval E Δ (ms s) σ ρ) = eval E Δ (ms s) σ ρ)
    (ei : ∀ i, eval E Δ (is i) σ ρ = eval E Δ (is i) τ ρ)
    (ea : eval E Δ a σ ρ = eval E Δ a τ ρ) :
    eval E Δ (.recr η s ls l ps ms cs is a) σ ρ = eval E Δ (.recr η s ls l ps ms cs is a) τ ρ := by
  have ht := (hE.entryWF η).block.motiveResult_congr hw hp hm hi ha
  have h := Defeq.recrDF hal hp hm hc hi ha ht
  have en := name_eq (.ofDefEq (ht.substitution_congr hw e)) (h.substitution_congr hw e)
  have d := motive_agrees hE hw e hp hi ha hf (em s) ei ea
  let ψ := Inductive.recrSubst ps ms cs is a
  have hs : E[Γ] ⊢ ψ ≡ ψ ⊣ (E.get η).block.recrTele η s ls l :=
    Inductive.forall_recrSubst (motive := fun _ => Defeq E Γ) hp hm hc hi ha
  have eg := canonical_eq hE (hs.comp hw e)
  have r := funext (Inductive.forall_recrSubst_image
    (motive := fun b => eval E Δ b σ ρ = eval E Δ b τ ρ) ep em ec ei ea)
  rw [eval_eq, eval_eq, evaluate, evaluate]
  simp only [recursor, ← Expr.subst_subst, ← eval_subst, IndSig.recrBody_subst]
  rw [en, d, eg, r]

theorem ih_agrees {k r : Nat} {Ξ : Ctx ζ ι.nlevels 0 (ι.nparams + k)}
    {F : RecField ζ ι k r s} {ψ : Subst ζ ℓ (ι.nparams + k) m}
    (h : RecFieldWF E (E.get η).block Ξ F)
    (j : Context E Δ (Ξ{ls} ++ F.tele{ls}) ∧
      ∀ i, ∃ A, Judgment E Δ (Ξ{ls} ++ F.tele{ls}) (F.indices i){ls} (F.indices i){ls} A)
    (hψ : E[Γ] ⊢ ψ ⊣ Ξ{ls}) (he : ∀ i, ψ (i.castAdd k) = ps i)
    (ha : E[Γ] ⊢ a : F.instantiatedType η ls ps ψ)
    {t : Expr ζ ℓ n}
    (hf : project E Δ t (eval E Δ ((E.get η).block.motiveType η ls ps l s) σ ρ,
      eval E Δ (ms s) σ ρ) = eval E Δ (ms s) σ ρ)
    (ea : eval E Δ a σ ρ = eval E Δ a τ ρ)
    {y : Val ζ ℓ n (ι.nparams + k)} (v : Related E Δ Ξ{ls} (ψ.comp σ) (ψ.comp τ) y)
    (hy : y = fun i => eval E Δ (ψ i) σ ρ) (hy' : y = fun i => eval E Δ (ψ i) τ ρ) :
    eval E Δ (F.iotaIH η ls l ps ms cs ψ a) σ ρ =
      eval E Δ (F.iotaIH η ls l ps ms cs ψ a) τ ρ := by
  have hΓ := ((h.tele.instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hψ).appendCtxWF hw
  have hi := (h.instantiatedIndices he · hψ)
  have p := Inductive.paramsWkN (Θ := F.instantiatedTelescope ls ψ) hp
  have b := Ctx.pi_applyBound hΓ (Defeq.indDF p hi) ha
  refine lam_agree v e j.1 _ ?_ hy hy'
  intro ts xs w d
  refine recursive_agrees (t := t) hE hΓ d hal p (Inductive.motivesWkN hm)
    (Inductive.casesWkN hc) (by simp [eval_wkN, ep]) (by simp [eval_wkN, em])
    (by simp [eval_wkN, ec]) hi b ?_ ?_ ?_
  · rw [← Inductive.motiveType_wkN, eval_wkN, eval_wkN]
    exact hf
  · intro i
    have ⟨_, q⟩ := j.2 i
    rw [RecField.instantiatedIndices, eval_liftN, eval_liftN, ← hy, ← hy']
    exact q.agrees w
  · simp [Expr.applyBound_eq_apps, eval_apps, eval_wkN, ea,
      eval_eq E Δ (.var _), evaluate]

theorem rhs_agrees {c : Fin (ι.nctors s)} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
    {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}
    (j : Block E Δ (E.get η).block)
    (hf : ∀ i, E[Γ] ⊢ fs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    (hg : ∀ i, E[Γ] ⊢ gs i : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i)
    (fm : ∀ i, ∃ t, project E Δ t (eval E Δ ((E.get η).block.motiveType η ls ps l i) σ ρ,
      eval E Δ (ms i) σ ρ) = eval E Δ (ms i) σ ρ)
    (fc : ∃ t, project E Δ t (eval E Δ ((E.get η).block.caseFnType η ls ps ms s c) σ ρ,
      eval E Δ (cs s c) σ ρ) = eval E Δ (cs s c) σ ρ)
    (ef : ∀ i, eval E Δ (fs i) σ ρ = eval E Δ (fs i) τ ρ)
    (eg : ∀ i, eval E Δ (gs i) σ ρ = eval E Δ (gs i) τ ρ)
    {y : Val ζ ℓ n (ι.nparams + (ι.ctors s c).nfields)}
    (v : Related E Δ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls}
      (Subst.comp (Fin.append ps fs) σ) (Subst.comp (Fin.append ps fs) τ) y)
    (hy : y = fun i => eval E Δ (Fin.append ps fs i) σ ρ) :
    eval E Δ ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs) σ ρ =
      eval E Δ ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs) τ ρ := by
  let C := (E.get η).block.ctors s c
  let hs := (E.get η).block.iotaIHs η ls l ps ms cs s c fs gs
  have hb := (hE.entryWF η).block
  have hψ := Ctor.forall_ordinarySubst (ctor := C) le_rfl hp hf
  have he (i : Fin ι.nparams) : Fin.append ps fs (i.castAdd (ι.ctors s c).nfields) = ps i :=
    Fin.append_left ps fs i
  have eh (i) : eval E Δ (hs i) σ ρ = eval E Δ (hs i) τ ρ := by
    have ⟨_, d⟩ := fm ((ι.ctors s c).recursiveTarget i)
    exact ih_agrees (ψ := Fin.append ps fs) (a := gs i) hE hw e hal hp hm hc ep em ec
      ((hb.ctors s c).recursive i) (j.recursive ls i) hψ he (hg i) d (eg i) v hy (by
        rw [hy, Fin.append_comp _ _ (fun t => eval E Δ t σ ρ),
          Fin.append_comp _ _ (fun t => eval E Δ t τ ρ), funext ep, funext ef])
  have hhs (i) := ((hb.ctors s c).recursive i).iotaIH (σ := Fin.append ps fs) hb rfl hal he hw hp hm hc hψ (hg i)
  have hsub : E[Γ] ⊢ (ι.ctors s c).caseSubst fs gs hs ⊣
      Γ ++ (E.get η).block.caseTele η ls ps ms s c :=
    Ctor.forall_caseSubst (motive := fun _ a A => E[Γ] ⊢ a : A) hw.var hf hg hhs
  have eq := SubstEq.comp hw hsub e
  simp only [CtorSig.caseSubst, Subst.append_comp, Fin.append_comp,
    Subst.id, Expr.subst] at eq
  have q := (Spine.nil (σ := σ) (z := eval E Δ (cs s c) σ ρ) τ).append
    (C.ordinaryFieldTele η ls ps) (fun i => (fs i).subst σ) (fun i => (fs i).subst τ)
    (fun i => eval E Δ (fs i) σ ρ)
  rw [Tele.nil_append] at q
  have r := q.append (C.recursiveFieldTele η ls (fun i => (ps i).wkN (ι.ctors s c).nfields)
    (Expr.boundVars m (ι.ctors s c).nfields 0)) (fun i => (gs i).subst σ) (fun i => (gs i).subst τ)
    (fun i => eval E Δ (gs i) σ ρ)
  have b := r.append (C.ihTele ls ps ms) (fun i => (hs i).subst σ) (fun i => (hs i).subst τ)
    (fun i => eval E Δ (hs i) σ ρ)
  have ⟨_, fix⟩ := fc
  have a := b.agree (A := (E.get η).block.caseType η ls ps ms s c)
    ((hb.caseTele hw hp hm).appendCtxWF hw) eq fix
  simp only [Inductive.iotaRhs, eval_apps, ← ec, ← ef, ← eg]
  unfold hs at eh
  simp only [← eh]
  exact a.1

end Metalean
