/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Case
import Metalean.Typing.ProofFields
import Metalean.Typing.InstLevel

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}

theorem recovery_type (hE : EnvWF E)
    (hp : ∀ i, E[Γ] ⊢ ps i : (E.get η).block.paramType ls ps i)
    (hf : ∀ i, E[Γ] ⊢ fs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    {f : Fin (ι.ctors s c).nfields} {i : Fin (ι.nindices s)}
    (h : ((E.get η).block.ctors s c).recoveryIndex f = some i) :
    E[Γ] ⊢ (E.get η).block.indexType ls s ps
      (((E.get η).block.ctors s c).targetIndex ls ps fs) i ≡
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs f typ := by
  have a := (((hE.entryWF η).block.ctors s c).targetIndices i).instLevel ls
  rw [Ctor.recoveryIndex_spec h] at a
  have d := a.var_inv.substitution (Ctor.forall_ordinarySubst le_rfl hp hf)
  rw [Ctx.get_subst _ _ _ (ι.nparams + f.val) (by omega) rfl,
    ← Ctx.entry_instL, Ctx.entry_append_right _ _ (by omega) (by simp) (by omega)] at d
  have p : (fun j : Fin ι.nparams => Fin.append ps fs ⟨j.val, by omega⟩) = ps :=
    funext (Fin.append_left ps fs)
  simp [p, Ctor.ordinaryTele] at d
  exact d

theorem recursive_prop (hE : EnvWF E) (h : (E.get η).block.Subsingleton)
    (hw : E[Γ] ⊢ ok)
    (hp : ∀ i, E[Γ] ⊢ ps i : (E.get η).block.paramType ls ps i)
    (hf : ∀ i, E[Γ] ⊢ fs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    (i : Fin (ι.ctors s c).nrecFields) :
    E[Γ] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i : .prop := by
  have r := ((hE.entryWF η).block.ctors s c).recursive i
  have hψ := Ctor.forall_ordinarySubst le_rfl hp hf
  have he (p : Fin ι.nparams) : Fin.append ps fs (p.castAdd (ι.ctors s c).nfields) = ps p :=
    Fin.append_left ps fs p
  have ht := (r.tele.instLevel (Q := fun _ => True) ls fun _ => trivial).substitution hψ
  apply Ctx.pi_prop _ (ht.appendCtxWF hw)
  have a := Defeq.indDF (η := η) (Inductive.paramsWkN (Θ := _) hp) (r.instantiatedIndices he · hψ)
  rw [(h.eligible s c).recursive i] at a
  exact a

theorem erased_fields (hE : EnvWF E) (h : (E.get η).block.Subsingleton)
    (hw : E[Γ] ⊢ ok)
    {qs : Fin ι.nparams → Expr ζ ℓ m} {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
    {us : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}
    (ha : E[Γ] ⊢ .ctor η s c ls ps fs gs : .ind η s ls ps
      (((E.get η).block.ctors s c).targetIndex ls ps fs))
    (hb : E[Γ] ⊢ .ctor η s c ls qs ts us : .ind η s ls qs
      (((E.get η).block.ctors s c).targetIndex ls qs ts))
    (eq : indName E Γ η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) =
      indName E Γ η s ls qs (((E.get η).block.ctors s c).targetIndex ls qs ts)) :
    (∀ i, E[Γ] ⊢ fs i ≡ ts i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i) ∧
    ∀ i, E[Γ] ⊢ gs i ≡ us i : ((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i := by
  have ⟨hp, hf, hg⟩ := ha.ctor_typed hE
  have ⟨hq, ht, hu⟩ := hb.ctor_typed hE
  have k := hE.entryWF η
  have ⟨_, p, d⟩ := indName_inj hE (k.ctorType s c hp hf) (k.ctorType s c hq ht) eq
  have f (i) : E[Γ] ⊢ fs i ≡ ts i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i := by
    induction i using Fin.strong_induction_on with
    | h i ih =>
      by_cases e : (((E.get η).block.ctors s c).ordinary i).level{ls}.rel
      · have ⟨j, hj⟩ := Ctor.recoveryIndex_exists (h.eligible s c) ls i e
        have r := (recovery_type hE hp hf hj).conv (d j)
        rwa [Ctor.targetIndex_recovery hj, Ctor.targetIndex_recovery hj] at r
      · have a := (k.block.ctors s c).fieldType i (previous := fun j => fs (j.castLE i.isLt.le))
          hp fun j => hf (j.castLE i.isLt.le)
        have b := (k.block.ctors s c).ordinaryFieldExpr_congr k.block.params i p ih
        simp at e
        rw [e] at a
        exact .proofIrrel a (hf i) (.defeqDF b.symm (ht i))
  refine ⟨f, fun i => ?_⟩
  have ⟨_, a⟩ := (k.block.ctors s c).recursiveFieldExpr_congr k.block.params rfl i p f
  exact .proofIrrel (recursive_prop hE h hw hp hf i) (hg i) (.defeqDF a.symm (hu i))

theorem decode_pi_tele {k} (Θ : Ctx ζ ℓ m k) (A : Expr ζ ℓ k)
    (h : ∀ (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k),
      decodeProp E (eval E Δ A σ ρ) = eval E Δ A σ ρ)
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    decodeProp E (eval E Δ (Θ.pi A) σ ρ) = eval E Δ (Θ.pi A) σ ρ := by
  induction Θ with
  | nil => exact h σ ρ
  | snoc Θ B ih =>
    apply ih (.forallE B A)
    intro τ y
    rw [eval_pi, decodeProp_pi]
    apply congrArg (pi _ _ _)
    ext t z : 2
    unfold body family bind
    split
    · exact h _ _
    · exact decodeProp_bot E

variable {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem erased_recursive (w : Admissible E Δ Γ σ ρ)
    (h : ¬ (E.get η).block.level{ls}.rel)
    (hg : ∀ i, Judgment E Δ Γ (gs i) (gs i)
      (((E.get η).block.ctors s c).recursiveFieldExpr η ls ps fs i)) :
    (fun i => eval E Δ (gs i) σ ρ) = ⊥ := by
  funext i
  apply (hg i).erased w
  apply decode_pi_tele
  intro τ y
  rw [eval_eq E Δ (.ind ..), evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict,
    ite_eq_right h]

theorem recovered_values (j : Block E Δ (E.get η).block) (h : (E.get η).block.Subsingleton)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ i, Judgment E Δ Γ (ps i) (ps i) ((E.get η).block.paramType ls ps i))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i))
    {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {us : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {y : Val ζ ℓ n (ι.recrEnd s)}
    (hy : ∀ i, y (IndSig.RecrBinder.index i).resolve =
      eval E Δ (((E.get η).block.ctors s c).targetIndex ls ps fs i) σ ρ) :
    recovered E η s ls y h ⟨c, ts, us⟩ = fun i => eval E Δ (fs i) σ ρ := by
  funext i
  dsimp only [recovered]
  split
  · rename_i e
    rw [hy, Ctor.targetIndex_recovery (Ctor.recoveryIndex_exists (h.eligible s c) ls i e).choose_spec]
  · rename_i e
    symm
    apply (hf i).erased w
    have ⟨hw, q⟩ := j.ordinary ls i
    let ψ := Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le)
    have v := w.comp (ψ := ψ) hw.wf (Ctor.forall_ordinarySubst i.isLt.le hp
      fun k => hf (k.castLE i.isLt.le))
    have d := q.fixed v
    simp at e
    rw [e, eval_eq E Δ (.sort ..), evaluate, project_unfold] at d
    simp [next, reflect] at d
    rw [Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst]
    exact d

end Metalean
