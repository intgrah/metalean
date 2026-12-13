/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Soundness.Recursive

@[expose] public noncomputable section

namespace Metalean

open IndSig

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}

theorem fieldSubst {β γ : Subst ζ ℓ m n}
    {ps : Fin ι.nparams → Expr ζ ℓ m}
    {fs ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {gs us : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    (e : E[Δ] ⊢ β ≡ γ ⊣ Γ)
    (hf : ∀ i, E[Δ] ⊢ fs i ≡ ts i :
      ((E.get η).block.ctors s c).ordinaryFieldExpr ls (Subst.comp ps β) fs i)
    (hg : ∀ i, E[Δ] ⊢ gs i ≡ us i :
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls (Subst.comp ps β) fs i) :
    E[Δ] ⊢ Fin.append (Fin.append β fs) gs ≡ Fin.append (Fin.append γ ts) us ⊣
      Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps := by
  intro v
  simp only [Ctor.fieldTele, ← Tele.append_assoc]
  cases v using Fin.addCases with
  | right i =>
    simp [Ctor.recursiveFieldTeleAux]
    refine Eq.mp (congr(E[Δ] ⊢ gs i ≡ us i :
      (((E.get η).block.ctors s c).recursive i).instantiatedType η ls (Subst.comp ps β)
        $(show Fin.append (Subst.comp ps β) fs = _ from ?_))) (hg i)
    funext j
    cases j using Fin.addCases <;> simp [Expr.boundVars]
  | left v =>
    simp only [Ctx.get_append, Fin.append_left, Expr.wkN_subst_append]
    cases v using Fin.addCases with
    | left i => simpa using e i
    | right i =>
      rw [Ctx.get_subst _ _ _ (m + i.val) (by omega) rfl,
        Ctx.entry_append_right Γ _ (by omega) (by simp) (by omega)]
      simpa [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldExpr, Ctor.fieldType] using hf i

theorem case_agrees (hE : EnvWF E) (j : Block E Δ (E.get η).block)
    {β γ : Args ζ ℓ n s} {ρ : Val ζ ℓ n (ι.recrEnd s)}
    {fs ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {gs us : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}
    {xs : Val ζ ℓ n (ι.ctors s c).nfields} (ys : Val ζ ℓ n (ι.ctors s c).nrecFields)
    (hal : (E.get η).block.RecAllowed ls l)
    (e : E[Δ] ⊢ β ≡ γ ⊣ (E.get η).block.recrTele η s ls l)
    (hf : ∀ i, E[Δ] ⊢ fs i ≡ ts i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls
      (fun p => β (RecrBinder.param p).resolve) fs i)
    (hg : ∀ i, E[Δ] ⊢ gs i ≡ us i : ((E.get η).block.ctors s c).recursiveFieldExpr η ls
      (fun p => β (RecrBinder.param p).resolve) fs i)
    (fm : ∀ i, ∃ t, project E Δ t
      (eval E Δ (((E.get η).block.recrTele η s ls l).get (RecrBinder.motive i).resolve) β ρ,
        ρ (RecrBinder.motive i).resolve) = ρ (RecrBinder.motive i).resolve)
    (fc : ∃ t, project E Δ t
      (eval E Δ (((E.get η).block.recrTele η s ls l).get (RecrBinder.case s c).resolve) β ρ,
        ρ (RecrBinder.case s c).resolve) = ρ (RecrBinder.case s c).resolve)
    (v : Admissible E Δ ((E.get η).block.params ++ ((E.get η).block.ctors s c).ordinaryTele){ls}
      (Fin.append (fun p => β (RecrBinder.param p).resolve) fs)
      (Fin.append (fun p => ρ (RecrBinder.param p).resolve) xs)) :
    runCase E η s ls l β (fun _ => eval E Δ) ρ ⟨c, fs, gs⟩ xs ys =
      runCase E η s ls l γ (fun _ => eval E Δ) ρ ⟨c, ts, us⟩ xs ys := by
  let C := (E.get η).block.ctors s c
  let Θ := (E.get η).block.recrTele η s ls l
  let p := fun i => Expr.var (ζ := ζ) (ℓ := ℓ) (RecrBinder.param (s := s) i).resolve
  let m := fun i => Expr.var (ζ := ζ) (ℓ := ℓ) (RecrBinder.motive (s := s) i).resolve
  let b := fun i k => Expr.var (ζ := ζ) (ℓ := ℓ) (RecrBinder.case (s := s) i k).resolve
  have hw : E[Θ] ⊢ ok := by
    simpa using ((hE.entryWF η).block.recrTele (s := s) (ls := ls) (l := l)).appendCtxWF .nil
  have g (i : RecrBinder ι s) : Θ.get i.resolve = (E.get η).block.recrBinderType η ls l
      p m (fun i => .var (RecrBinder.index i).resolve) i := by
    have a := Inductive.recrTele_get_subst (E.get η).block η ls l p m b
        (fun i => .var (RecrBinder.index i).resolve) (.var RecrBinder.major.resolve) i
    unfold p m b at a
    rw [Inductive.recrSubst_vars, Expr.subst_id] at a
    exact a
  have hv (i : RecrBinder ι s) := (g i) ▸ hw.var i.resolve
  have hp (i) : E[Θ] ⊢ p i : (E.get η).block.paramType ls p i := hv (.param i)
  have hm (i) : E[Θ] ⊢ m i : (E.get η).block.motiveType η ls p l i := hv (.motive i)
  have hc (i k) : E[Θ] ⊢ b i k : (E.get η).block.caseFnType η ls p m i k := hv (.case i k)
  have h := (hE.entryWF η).block.ctors s c
  have d := fieldSubst (ps := p) (η := η) (ls := ls) (c := c) e hf hg
  have w := (h.fieldTele rfl hw hp).appendCtxWF hw
  refine rhs_agrees (s := s) (c := c)
    (ps := fun i => ((p i).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
    hE w d hal (CtorWF.fieldParams C · hp)
    (CtorWF.fieldMotive C · hm) (CtorWF.fieldCase C · · hc) ?_ ?_ ?_ j
    (h.fieldOrdinary · hp) (h.fieldRecursive · hw hp) ?_ ?_ ?_ ?_
    (y := Fin.append (fun p => ρ (RecrBinder.param p).resolve) xs) ?_ ?_
  all_goals simp -failIfUnchanged only [← Inductive.motiveType_wkN, ← Inductive.caseFnType_wkN,
    eval_wkN, p, m, b, eval_eq E Δ (.var _), evaluate, implies_true]
  · intro i
    have r := fm i
    rw [show ((E.get η).block.recrTele η s ls l).get _ = _ from g (.motive i)] at r
    exact r
  · have r := fc
    rw [show ((E.get η).block.recrTele η s ls l).get _ = _ from g (.case s c)] at r
    exact r
  · simp [CtorSig.fieldOrdinary, eval_eq E Δ (.var _), evaluate]
  · simp [CtorSig.fieldRecursive, eval_eq E Δ (.var _), evaluate]
  · have a := SubstEq.comp w (h.fieldTargetSubst hp) d
    simp only [Subst.append_comp, CtorSig.fieldParams, CtorSig.fieldOrdinary,
      Expr.wkN_subst_append, Expr.subst, p, Fin.append_right] at a ⊢
    exact (j.ordinaryTele ls s c).related v a
  · funext i
    cases i using Fin.addCases <;> simp [CtorSig.fieldOrdinary, eval_eq E Δ (.var _), evaluate]

end Metalean
