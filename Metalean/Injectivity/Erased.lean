/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Block

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}

theorem erased_fields {a b : IndArgs ζ ℓ m ι}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get a.head).block.Subsingleton E)
    (hz : (E.get a.head).block.level{a.levels} = .zero)
    {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ m} {us : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}
    (ha : E[Γ] ⊢ a.ctor s c fs gs : a.ind s
      (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs))
    (hb : E[Γ] ⊢ b.ctor s c ts us : b.ind s
      (((E.get b.head).block.ctors s c).targetIndex b.levels b.params ts))
    (eq : indName E Γ a s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) =
      indName E Γ b s (((E.get b.head).block.ctors s c).targetIndex b.levels b.params ts)) :
    let C := (E.get a.head).block.ctors s c
    (∀ i, E[Γ] ⊢ fs i ≡ ts i : C.ordinaryFieldExpr a.levels a.params fs i) ∧
    ∀ i, E[Γ] ⊢ gs i ≡ us i : C.recursiveFieldExpr a fs i := by
  have ⟨hp₁, ha₁, hf₁, hg₁⟩ := ha.ctor_typed hE hΓ
  have ⟨hp₂, ha₂, hf₂, hg₂⟩ := hb.ctor_typed hE hΓ
  have h₁ := (hE.entryWF a.head).ctorType (a₁ := a) (a₂ := a) s c rfl rfl hp₁ ha₁ hf₁
  have h₂ := (hE.entryWF b.head).ctorType (a₁ := b) (a₂ := b) s c rfl rfl hp₂ ha₂ hf₂
  have ⟨hη, hl, hp, ha, _⟩ := indName_inj hE hΓ eq h₁ h₂
  rw [← hη, ← hl] at hf₂
  rw [← hη] at hg₂
  let C := (E.get a.head).block.ctors s c
  have hI := (hE.entryWF a.head).block
  have hC := hI.ctors s c
  have hf (i : Fin (ι.ctors s c).nfields) : E[Γ] ⊢ fs i ≡ ts i : C.ordinaryFieldExpr a.levels a.params fs i := by
    induction i using Fin.strong_induction_on with
    | ind i ih =>
      have he := hC.ordinaryFieldExpr_congr hI.params i hp ih
      rw [h.field_zero hz i] at he
      exact .proofIrrel he.left (hf₁ i) (.defeqDF he.symm (hf₂ i))
  refine ⟨hf, fun i => ?_⟩
  have he := hC.recursiveFieldExpr_congr (a₁ := a) (a₂ := b) hE (.id hΓ) i hη hl hp ha hf
  rw [h.recursive_zero hz i] at he
  exact .proofIrrel he.left (hg₁ i) (.defeqDF he.symm (hg₂ i))

variable {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem erased_values (j : Block E Δ (E.get η).block) (h : (E.get η).block.Subsingleton E)
    (hz : (E.get η).block.level{ls} = .zero)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ i, Judgment E Δ Γ (ps i) (ps i) ((E.get η).block.paramType ls ps i))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)) :
    (fun i => eval E Δ (fs i) σ ρ) = ⊥ := by
  funext i
  apply (hf i).erased w
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have ⟨hw, q⟩ := ho ls i
  let ψ := Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le)
  have v := w.comp (ψ := ψ) hw.wf (Ctor.forall_ordinarySubst i.isLt.le hp
    fun k => hf (k.castLE i.isLt.le))
  have d := q.fixed v
  rw [h.field_zero hz i, eval_eq E Δ (.sort ..), evaluate, project_unfold] at d
  simp [next, reflect] at d
  rw [Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst]
  exact d

theorem eliminate_case {a : IndArgs ζ ℓ m ι}
    {F : Eliminator ζ ℓ m ι} {is : Subst ζ ℓ (ι.nindices s) m}
    {cases : Fin (ι.nctors s) → V ζ ℓ m} {t : Expr ζ ℓ m}
    {xs : Val ζ ℓ m (ι.ctors s c).nfields} {ys : Val ζ ℓ m (ι.ctors s c).nrecFields} {d : V ζ ℓ m}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hη : F.args.head = a.head) (hl : F.args.levels = a.levels)
    (ha : E[Γ] ⊢ a.ctor s c fs gs : a.ind s
      (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs))
    (q : indName E Γ a s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) =
      F.args.ind s is)
    (hs : (E.get a.head).block.level{a.levels} = .zero →
      (E.get a.head).block.Subsingleton E ∧ xs = ⊥ ∧ ys = ⊥)
    (k : ∀ ts us,
      (∀ i, E[Γ] ⊢ fs i ≡ ts i :
        ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs i) →
      (∀ i, E[Γ] ⊢ gs i ≡ us i : ((E.get a.head).block.ctors s c).recursiveFieldExpr a fs i) →
      apps (apps (cases c) ts xs) us ys = d) :
    eliminate E Γ s cases F is t (constructorValue E Γ a s c fs gs xs ys) = d := by
  by_cases hz : (E.get a.head).block.level{a.levels} = .zero
  · have hF : ¬(E.get F.args.head).block.level{F.args.levels}.rel := by simp [hη, hl, hz]
    have ⟨h, hx, hy⟩ := hs hz
    have he : ∃ v, Matches E Γ s F.args is v := ⟨⟨c, fs, gs⟩, a, ha, q⟩
    rw [eliminate, ite_eq_right hF, dite_eq_left he]
    have hm := he.choose_spec
    generalize hv : he.choose = v at hm ⊢
    cases v with
    | mk c' ts us =>
      obtain rfl := h.unique s c c'
      have ⟨b, hb, eq⟩ := hm
      have ⟨hf, hg⟩ := erased_fields hE hΓ h hz ha hb (q.trans eq.symm)
      simpa [hx, hy] using k ts us hf hg
  · have hF : (E.get F.args.head).block.level{F.args.levels}.rel := by simp [hη, hl, hz]
    have hA : (E.get a.head).block.level{a.levels}.rel := by simp [hz]
    have ⟨_, _, hf, hg⟩ := ha.ctor_typed hE hΓ
    rw [eliminate, ite_eq_left hF, constructorValue, ite_eq_left hA, major_withFields_ctor,
      unpack_pack, dataCase]
    simpa [runAt] using k _ _ (fun i => eq_name (hf i)) (fun i => eq_name (hg i))

end Metalean
