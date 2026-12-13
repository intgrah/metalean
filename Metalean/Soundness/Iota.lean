/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Erased
import Metalean.Typing.Structure

@[expose] public noncomputable section

namespace Metalean

open IndSig

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}

theorem eliminate_case (hE : EnvWF E) (hw : E[Δ] ⊢ ok)
    {ps : Fin ι.nparams → Expr ζ ℓ n} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {xs : Val ζ ℓ n (ι.ctors s c).nfields} {ys : Val ζ ℓ n (ι.ctors s c).nrecFields}
    {β : Args ζ ℓ n s} {y : Val ζ ℓ n (ι.recrEnd s)} {d : V ζ ℓ n}
    (ha : E[Δ] ⊢ .ctor η s c ls ps fs gs :
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs))
    (q : indName E Δ η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) =
      .ind η s ls (fun i => β (RecrBinder.param i).resolve) (fun i => β (RecrBinder.index i).resolve))
    (x : y RecrBinder.major.resolve = constructorValue E Δ η s ls ps c fs gs xs ys)
    (hs : ¬ (E.get η).block.level{ls}.rel → (E.get η).block.Subsingleton)
    (hr : ∀ (h : (E.get η).block.Subsingleton) ts us,
      recovered E η s ls y h ⟨c, ts, us⟩ = xs)
    (hy : ¬ (E.get η).block.level{ls}.rel → ys = ⊥)
    (k : ∀ ts us,
      (∀ i, E[Δ] ⊢ fs i ≡ ts i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i) →
      (∀ i, E[Δ] ⊢ gs i ≡ us i : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i) →
      runCase E η s ls l β (fun _ => eval E Δ) y ⟨c, ts, us⟩ xs ys = d) :
    eliminate E Δ η s ls l β (fun _ => eval E Δ) y = d := by
  have ⟨hp, hf, hg⟩ := ha.ctor_typed hE
  dsimp only [eliminate]
  split
  · rename_i hl
    rw [x, constructorValue, ite_eq_left hl, unpack_pack, dataCase]
    simpa [runAt] using k _ _ (fun i => eq_name (hf i)) (fun i => eq_name (hg i))
  · rename_i hl
    have h := hs hl
    have he : ∃ b, Matches E Δ η s ls β b := ⟨⟨c, fs, gs⟩, ps, ha, q⟩
    rw [dite_eq_left (And.intro h he)]
    generalize eb : he.choose = b
    have hb := he.choose_spec
    rw [eb] at hb
    have ⟨c', ts, us⟩ := b
    obtain rfl := h.unique s c c'
    have ⟨ps', ht, eq⟩ := hb
    have ⟨f, g⟩ := erased_fields hE h hw ha ht (q.trans eq.symm)
    rw [hr, ← hy hl]
    exact k ts us f g

variable {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {ms : Fin ι.nsorts → Expr ζ ℓ m}
  {cs : (i : Fin ι.nsorts) → Fin (ι.nctors i) → Expr ζ ℓ m}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}

theorem runCase_subst (is : Fin (ι.nindices s) → Expr ζ ℓ m) (a : Expr ζ ℓ m) :
    let ψ := Inductive.recrSubst ps ms cs is a
    runCase E η s ls l (ψ.comp σ) (fun _ => eval E Δ) (fun i => eval E Δ (ψ i) σ ρ)
      ⟨c, fun i => (fs i).subst σ, fun i => (gs i).subst σ⟩
      (fun i => eval E Δ (fs i) σ ρ) (fun i => eval E Δ (gs i) σ ρ) =
      eval E Δ ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs) σ ρ := by
  let ψ := Inductive.recrSubst ps ms cs is a
  have e := eval_subst E Δ (caseBody E η s ls l c) (Fin.append (Fin.append ψ fs) gs) σ ρ
  rw [Fin.append_comp _ _ (fun t => eval E Δ t σ ρ), Fin.append_comp _ _ (fun t => eval E Δ t σ ρ)] at e
  simp only [caseBody, Inductive.iotaRhs_subst, CtorSig.fieldOrdinary, CtorSig.fieldRecursive,
    Expr.wkN_subst_append, Expr.subst, Fin.append_right, ψ, RecrBinder.resolve,
    Inductive.recrSubst_param, Inductive.recrSubst_motive, Inductive.recrSubst_case,
    Subst.append_comp, Fin.append_comp] at e
  exact e.symm

variable (hE : EnvWF E) (j : Block E Δ (E.get η).block)
    (hal : (E.get η).block.RecAllowed ls l)
    (hp : ∀ i, Judgment E Δ Γ (ps i) (ps i) ((E.get η).block.paramType ls ps i))
    (hm : ∀ i, Judgment E Δ Γ (ms i) (ms i) ((E.get η).block.motiveType η ls ps l i))
    (hc : ∀ i k, Judgment E Δ Γ (cs i k) (cs i k) ((E.get η).block.caseFnType η ls ps ms i k))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i))
    (hg : ∀ i, Judgment E Δ Γ (gs i) (gs i)
      (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i))

include hE j hal hp hm hc hf hg

theorem iota_eliminate (w : Admissible E Δ Γ σ ρ) (hl : l ≠ .zero)
    (ha : E[Γ] ⊢ (E.get η).block.iotaLhs η ls l ps ms cs s c fs gs :
      (E.get η).block.iotaType η ls ps ms s c fs gs) :
    let ψ := Inductive.recrSubst ps ms cs (((E.get η).block.ctors s c).targetIndex ls ps fs)
      (.ctor η s c ls ps fs gs)
    eliminate E Δ η s ls l (canonical E Δ η s ls l (ψ.comp σ)) (fun _ => eval E Δ)
      (fun i => eval E Δ (ψ i) σ ρ) =
      eval E Δ ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs) σ ρ := by
  let C := (E.get η).block.ctors s c
  let is := C.targetIndex ls ps fs
  let a := Expr.ctor η s c ls ps fs gs
  let ψ := Inductive.recrSubst ps ms cs is a
  let β := canonical E Δ η s ls l (ψ.comp σ)
  let y := fun i => eval E Δ (ψ i) σ ρ
  have ⟨_, _, _, _, hi, ht⟩ := Defeq.recr_typed hE w.source ha
  have t := w.refl.sub ht
  simp only [Expr.subst, Ctor.targetIndex_subst] at t
  have u := canonical_at (η := η) (ls := ls) (E := E) (Δ := Δ) l ps ms cs is a σ
  have p (i) := u (.param i)
  have q (i) := u (.index i)
  have qi (i) : ψ (RecrBinder.index i).resolve = is i := by simp [ψ]
  have pp (i) : ψ (RecrBinder.param i).resolve = ps i := by simp [ψ]
  unfold ψ at qi pp
  simp only [Inductive.recrBinderType, Inductive.paramType_subst, Inductive.indexType_subst,
    pp, qi, is, C, Ctor.targetIndex_subst] at p q
  refine eliminate_case (β := β) (y := y) (xs := fun i => eval E Δ (fs i) σ ρ)
    (ys := fun i => eval E Δ (gs i) σ ρ) hE w.target t
    (congr(Expr.ind η s ls $((funext p).symm) $((funext q).symm))) ?_ ?_ ?_ (fun e => erased_recursive w e hg) ?_
  · simp [y, ψ, a, eval_eq E Δ (.ctor ..), evaluate]
  · intro e
    simp at e
    rcases hal with h | h
    · exact h
    rw [e, Level.imax_zero] at h
    exact (hl (Level.ext fun ν => Nat.eq_zero_of_le_zero (h ν))).elim
  · intro h ts us
    apply recovered_values j h w hp hf
    intro i
    simp [y, ψ, is, C]
  intro ts us f g
  have hψ : E[Γ] ⊢ ψ ≡ ψ ⊣ (E.get η).block.recrTele η s ls l :=
    Inductive.forall_recrSubst (motive := fun _ => Defeq E Γ) (fun i => (hp i).eq)
      (fun i => (hm i).eq) (fun i k => (hc i k).eq) hi ht
  have e : E[Δ] ⊢ ψ.comp σ ≡ β ⊣ (E.get η).block.recrTele η s ls l :=
    fun i => eq_name (SubstEq.comp w.source hψ w.typed i)
  have v := w.comp (ψ := Fin.append ps fs) (j.ordinaryTele ls s c).wf
    (Ctor.forall_ordinarySubst le_rfl hp hf)
  rw [Subst.append_comp, Fin.append_comp _ _ (fun t => eval E Δ t σ ρ)] at v
  have pv : (fun i => ψ.comp σ (RecrBinder.param i).resolve) = fun i => (ps i).subst σ :=
    funext fun i => congrArg (Expr.subst σ) (pp i)
  have ev (b : RecrBinder ι s) :
      eval E Δ (((E.get η).block.recrTele η s ls l).get b.resolve) (ψ.comp σ) y =
      eval E Δ ((E.get η).block.recrBinderType η ls l ps ms is b) σ ρ := by
    unfold y ψ
    rw [← eval_subst, Inductive.recrTele_get_subst]
  refine Eq.trans (case_agrees (β := ψ.comp σ) (ρ := y) hE j _ hal e ?_ ?_ ?_ ?_ ?_).symm
    (runCase_subst is a)
  · rwa [pv]
  · rwa [pv]
  · intro i
    rw [ev (.motive i)]
    simp [ψ, y, Inductive.recrBinderType]
    exact ⟨_, (hm i).fixed w⟩
  · rw [ev (.case s c)]
    simp [ψ, y, Inductive.recrBinderType]
    exact ⟨_, (hc s c).fixed w⟩
  · rw [pv]
    simpa [ψ, y] using v

theorem Judgment.iota
    (ht : Judgment E Δ Γ ((E.get η).block.iotaType η ls ps ms s c fs gs)
      ((E.get η).block.iotaType η ls ps ms s c fs gs) (.sort l))
    (ha : Judgment E Δ Γ ((E.get η).block.iotaLhs η ls l ps ms cs s c fs gs)
      ((E.get η).block.iotaLhs η ls l ps ms cs s c fs gs)
      ((E.get η).block.iotaType η ls ps ms s c fs gs))
    (hb : Judgment E Δ Γ ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs)
      ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs)
      ((E.get η).block.iotaType η ls ps ms s c fs gs)) :
    Judgment E Δ Γ ((E.get η).block.iotaLhs η ls l ps ms cs s c fs gs)
      ((E.get η).block.iotaRhs η ls l ps ms cs s c fs gs)
      ((E.get η).block.iotaType η ls ps ms s c fs gs) := by
  have h := Defeq.iota hal (fun i => (hp i).eq) (fun i => (hm i).eq) (fun i k => (hc i k).eq)
    (fun i => (hf i).eq) (fun i => (hg i).eq) ht.eq ha.eq hb.eq
  apply ofRight h hb
  intro σ ρ w
  by_cases hl : l = .zero
  · subst l
    exact (ha.empty ht w).trans (hb.empty ht w).symm
  have d := iota_eliminate hE j hal hp hm hc hf hg w hl ha.eq
  have e := w.refl.name h
  unfold Inductive.iotaType Inductive.iotaLhs at e
  rw [Inductive.iotaLhs, eval_eq, evaluate]
  simp only [recursor]
  rw [← Expr.subst_subst, ← eval_subst, IndSig.recrBody_subst, e, d]
  exact hb.fixed w

end Metalean
