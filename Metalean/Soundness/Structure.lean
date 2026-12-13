/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Block
import Metalean.Typing.Structure
import Metalean.Syntax.Structure.Projection

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ m}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem Block.fieldType (j : Block E Δ (E.get η).block) (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ p, Judgment E Δ Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i))
    {qs : Fin ι.nparams → Expr ζ ℓ n} {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (ep : ∀ p, E[Δ] ⊢ (ps p).subst σ ≡ qs p :
      (E.get η).block.paramType ls (fun i => (ps i).subst σ) p)
    (ef : ∀ i, E[Δ] ⊢ (fs i).subst σ ≡ ts i :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls (fun p => (ps p).subst σ)
        (fun k => (fs k).subst σ) i)
    (i : Fin (ι.ctors s c).nfields) :
    let C := (E.get η).block.ctors s c
    eval E Δ (C.ordinaryFieldExpr ls ps fs i) σ ρ =
      eval E Δ (C.ordinary i).type{ls}
        (Fin.append qs fun k : Fin i.val => ts (k.castLE i.isLt.le))
        (Fin.append (fun p => eval E Δ (ps p) σ ρ)
          fun k : Fin i.val => eval E Δ (fs (k.castLE i.isLt.le)) σ ρ) := by
  have ⟨h, t⟩ := j.ordinary ls i
  let ψ := Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le)
  have v := w.comp (ψ := ψ) h.wf (Ctor.forall_ordinarySubst i.isLt.le hp
    fun k => hf (k.castLE i.isLt.le))
  unfold ψ at v
  rw [Subst.append_comp, Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] at v
  dsimp only [Ctor.ordinaryFieldExpr, Ctor.fieldType]
  rw [eval_subst, Subst.append_comp,
    Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]
  exact t.agrees (h.related v (Ctor.forall_ordinarySubst i.isLt.le ep
    fun k => ef (k.castLE i.isLt.le)))

theorem projectedFields (hE : EnvWF E) (h : (E.get η).block.IsStructure s c)
    {ps qs : Fin ι.nparams → Expr ζ ℓ n}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {gs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} {t : Expr ζ ℓ n}
    (hw : E[Δ] ⊢ ok)
    (hp : ∀ p, E[Δ] ⊢ ps p ≡ qs p : (E.get η).block.paramType ls ps p)
    (hf : ∀ i, E[Δ] ⊢ fs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    (ht : E[Δ] ⊢ .ctor η s c ls ps fs gs ≡ t : .ind η s ls ps h.indices)
    (i : Fin (ι.ctors s c).nfields) :
    E[Δ] ⊢ fs i ≡ h.projTerm η ls qs i t :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i := by
  rw [h.recursive_eq gs] at ht
  have hb := (hE.entryWF η).block
  have e (k) := h.projTerm_ctor hb k fs hw (fun p => (hp p).left) ht.left hf
  have q := (e i).symm.trans (h.projTerm_congr hb i hp ht)
  rw [h.projType_eq] at q
  refine .defeqDF ((hb.ctors s c).ordinaryFieldExpr_congr hb.params i (fun p => (hp p).left) ?_) q
  intro k _
  simpa [h.projType_eq, Ctor.ordinaryFieldExpr, Ctor.fieldType] using e k

theorem project_record (h : (E.get η).block.IsStructure s c)
    (hl : (E.get η).block.level{ls}.rel)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (xs : Val ζ ℓ n ι.nparams) (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    let qs := parameterNames E Δ η ls ps
    let ts := fun i => name E Δ (h.projType η ls qs i t) (h.projTerm η ls qs i t)
    let r := fun k => @eval ζ ℓ n k E Δ
    project E Δ t (inductiveCode E Δ η s ls ps is r xs, x) =
      pack (.ctor η s c ls qs ts h.recursive
        (projectField (project E Δ) ts (fun i => .ofFun fun ys =>
          eval E Δ (((E.get η).block.ctors s c).ordinary i).type{ls}
            (Fin.append qs fun j : Fin i.val => h.projTerm η ls qs (j.castLE i.isLt.le) t)
            (Fin.append xs ys)) x) h.recursive) := by
  have hs : ∃ d, (E.get η).block.IsStructure s d := ⟨c, h⟩
  obtain rfl := h.ctor_unique hs.choose
  dsimp only
  rw [project_unfold, next, inductiveCode, unpack_pack, reflect, ite_eq_left hl, dite_eq_left hs]

theorem record_fixed (hE : EnvWF E) (j : Block E Δ (E.get η).block)
    (h : (E.get η).block.IsStructure s c) (hl : (E.get η).block.level{ls}.rel)
    (w : Admissible E Δ Γ σ ρ)
    (hp : ∀ p, Judgment E Δ Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i))
    {is : Fin (ι.nindices s) → Expr ζ ℓ m}
    (ht : E[Γ] ⊢ .ctor η s c ls ps fs gs : .ind η s ls ps is) :
    let A := Expr.ind η s ls ps is
    let a := Expr.ctor η s c ls ps fs gs
    project E Δ (name E Δ (A.subst σ) (a.subst σ)) (eval E Δ A σ ρ, eval E Δ a σ ρ) =
      eval E Δ a σ ρ := by
  have p (i) := w.refl.sub (hp i).eq
  have f (i) := w.refl.sub (hf i).eq
  have t := eq_name (w.refl.sub ht)
  simp only [Inductive.paramType_subst, Ctor.ordinaryFieldExpr_subst, Expr.subst] at p f t
  rw [h.indices_eq (fun i => (is i).subst σ)] at t
  have ep (i) := eq_name (p i)
  have ef := projectedFields hE h w.target ep f t
  have en (i) := name_eq (.ofDefEq (((hE.entryWF η).block.ctors s c).ordinaryFieldExpr_congr
    (hE.entryWF η).block.params i ep (fun k _ => ef k))) (ef i)
  dsimp only
  rw [eval_eq E Δ (.ind ..), evaluate, eval_eq E Δ (.ctor ..), evaluate, project_record h hl]
  simp only [Expr.subst, h.indices_eq (fun i => (is i).subst σ), constructorValue,
    hl, ite_true, h.projType_eq]
  congr 2
  · exact (funext en).symm
  · exact (h.recursive_eq _).symm
  rotate_left
  · exact (h.recursive_eq _).symm
  funext i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have e := funext fun k : Fin i.val => ih (k.castLE i.isLt.le) k.isLt
    rw [projectField, e, field_ctor]
    have q := (hf i).fixed w
    rw [Ctor.ordinaryFieldExpr_subst, en i, j.fieldType w hp hf ep ef i] at q
    simp only [OmegaCompletePartialOrder.ContinuousHom.ofFun_apply]
    exact q

end Metalean
