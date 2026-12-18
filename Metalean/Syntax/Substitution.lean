/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Iota

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {ℓ n m k : Nat}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (I : Inductive ζ ι) (ctor : Ctor ζ ι s c)
  (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ m)

@[simp] theorem Inductive.paramType_subst (f : Fin ι.nparams) (σ : Subst ζ ℓ m n) :
    (I.paramType ls ps f).subst σ =
      I.paramType ls (fun i => (ps i).subst σ) f := by
  simp [paramType]

@[simp] theorem Inductive.indexType_subst (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ m) (is : Fin (ι.nindices s) → Expr ζ ℓ m)
    (f : Fin (ι.nindices s)) (σ : Subst ζ ℓ m n) :
    (I.indexType ls s ps is f).subst σ =
      I.indexType ls s (fun i => (ps i).subst σ)
        (fun i => (is i).subst σ) f := by
  simp [indexType]

@[simp] theorem Ctor.targetIndex_tuple_subst (fs : Subst ζ ℓ (ι.ctors s c).nfields m)
    (σ : Subst ζ ℓ m n) :
    Subst.comp (ctor.targetIndex ls ps fs) σ = ctor.targetIndex ls (Subst.comp ps σ) (fs.comp σ) :=
  funext fun i => ctor.targetIndex_subst ls ps fs i σ

@[simp] theorem Quot.compatType_subst (η : Head ζ (.inductive Eq.sig)) (u : Level ℓ)
    (α r β f : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) :
    (compatType η u α r β f).subst σ =
      compatType η u (α.subst σ) (r.subst σ) (β.subst σ) (f.subst σ) := by
  simp! [compatType, eqApp, Fin.fun_vecCons, Fin.const_fin_one]
  exact funext nofun

@[simp] theorem Inductive.motiveResult_subst
    (motive : Expr ζ ℓ m) (is : Fin k → Expr ζ ℓ m)
    (maj : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) :
    (motiveResult motive is maj).subst σ =
      motiveResult (motive.subst σ)
        (fun i => (is i).subst σ) (maj.subst σ) := by
  simp [motiveResult]

@[simp] theorem Inductive.indexTele_subst (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ m) (σ : Subst ζ ℓ m n) :
    Ctx.substN σ (ι.nindices s) (I.indexTele ls s ps) =
      I.indexTele ls s fun i => (ps i).subst σ :=
  Ctx.substN_substN (m := ι.nparams) ps σ _

@[simp] theorem Inductive.indexTele_entry_subst (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ m) (σ : Subst ζ ℓ m n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (i : Fin (ι.nindices s)) :
    ((I.indexTele ls s ps).entry (by omega) (by omega)).subst
        (Fin.append σ fun previous =>
          is (previous.castLE i.isLt.le)) =
      I.indexType ls s (fun p => (ps p).subst σ) is i := by
  unfold Inductive.indexTele Inductive.indexType
  rw [Ctx.entry_substN _ _ _ i.val (by omega) (by omega) (by omega) (by omega),
    Expr.subst_subst, Subst.liftN_comp_append]
  congr 1
  rw [← Ctx.entry_instL]
  exact congrArg (·{ls})
    (Eq.symm (Ctx.proj_eq_entry i (I.indices s)))

@[simp] theorem Inductive.indexTele_get (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (Γ : Ctx ζ ℓ 0 n) (i : Fin (ι.nindices s)) :
    Ctx.get (Fin.natAdd n i)
        (Γ ++ I.indexTele ls s ps) =
      I.indexType ls s
        (fun p => (ps p).wkN (ι.nindices s))
        (fun i => .var (i.natAdd n)) i := by
  have h := Ctx.get_subst_append_right Γ (I.indexTele ls s ps)
    (fun v => Subst.id (v.castAdd (ι.nindices s))) (fun j => Subst.id (j.natAdd n)) i
  rw [Fin.append_castAdd_natAdd, Expr.subst_id,
    I.indexTele_entry_subst ls s ps _ (fun j => Subst.id (j.natAdd n)) i] at h
  simpa [Expr.wkN_eq_subst, Ren.wkN, Subst.id] using h

@[simp] theorem Inductive.params_get (param : Fin ι.nparams) :
    Ctx.get param I.params{ls} =
      I.paramType ls Expr.var param := by
  rw [← Expr.subst_id (Ctx.get param I.params{ls}),
    Ctx.get_subst _ Subst.id param param.val param.isLt rfl,
    ← Ctx.entry_instL]
  rfl

theorem Inductive.paramType_eq_get_subst (ps : Fin ι.nparams → Expr ζ ℓ n)
    (f : Fin ι.nparams) :
    (I.params.get f){ls}.subst ps = I.paramType ls ps f := by
  simp [Ctx.get_instL]

theorem Inductive.forall_paramSubst {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    (motive : Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    (∀ p, motive (ps₁ p) (ps₂ p) ((I.params{ls}.get p).subst ps₁)) ↔
      ∀ p, motive (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p) := by
  simp

theorem Ctor.forall_ordinarySubst {I : Inductive ζ ι} {ctor : Ctor ζ ι s c}
    {ls : Fin ι.nlevels → Level ℓ} {count : Nat} (hcount : count ≤ (ι.ctors s c).nfields)
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {fds₁ fds₂ : Fin count → Expr ζ ℓ n}
    {motive : Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop}
    (hps : ∀ p, motive (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p))
    (hfds : ∀ f, motive (fds₁ f) (fds₂ f)
      (ctor.fieldType ls ps₁ (f.castLE hcount) fun g => fds₁ (g.castLE f.isLt.le)))
    (v : Fin (ι.nparams + count)) :
    motive (Fin.append ps₁ fds₁ v) (Fin.append ps₂ fds₂ v)
      ((((I.params ++ ctor.ordinaryTeleAux count hcount){ls}).get v).subst
        (Fin.append ps₁ fds₁)) := by
  rw [Ctx.instL_append]
  cases v using Fin.addCases with
  | left p => simpa using hps p
  | right f =>
    rw [Ctx.get_subst_append_right, ← Ctx.entry_instL]
    simpa [fieldType] using hfds f

theorem Inductive.indexType_eq_get_subst (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (is : Fin (ι.nindices s) → Expr ζ ℓ n)
    (f : Fin (ι.nindices s)) :
    (Ctx.get (f.natAdd ι.nparams)
          (I.params ++ I.indices s)){ls}.subst
        (Fin.append ps is) =
      I.indexType ls s ps is f := by
  rw [Ctx.get_instL, Ctx.instL_append, Ctx.get_subst_append_right, ← Ctx.entry_instL,
    indexType, Ctx.proj_eq_entry]

theorem Inductive.forall_argSubst {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (motive : Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop) :
    (∀ j, motive (Fin.append ps₁ is₁ j) (Fin.append ps₂ is₂ j)
      ((((I.argTele s){ls}).get j).subst (Fin.append ps₁ is₁))) ↔
      (∀ p, motive (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) ∧
      ∀ i, motive (is₁ i) (is₂ i) (I.indexType ls s ps₁ is₁ i) := by
  rw [Fin.forall_fin_add]
  apply and_congr
  · simp [argTele]
  · apply forall_congr'
    intro i
    rw [argTele, ← Ctx.get_instL, Fin.append_right, Fin.append_right, I.indexType_eq_get_subst]

variable {cut : Nat}

@[simp] theorem Inductive.paramType_wkFrom (f : Fin ι.nparams) :
    (I.paramType ls ps f).wkFrom cut =
      I.paramType ls (fun i => (ps i).wkFrom cut) f := by
  simp [Expr.wkFrom_eq_subst]

@[simp] theorem Inductive.paramType_wkN (f : Fin ι.nparams) (k : Nat) :
    (I.paramType ls ps f).wkN k =
      I.paramType ls (fun i => (ps i).wkN k) f := by
  simp [Expr.wkN_eq_subst]

@[simp] theorem Lifting.tele_subst (as : Fin k → Lifting ζ ℓ m) (σ : Subst ζ ℓ m n) :
    (tele as).substN σ (2 * k) = tele fun j => (as j).subst σ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tele]
    change (((tele fun j : Fin k => as j.castSucc).substN σ (2 * k)).snoc
      (((as (Fin.last k)).subst (Subst.wkN (2 * k))).type.subst (σ.liftN _))).snoc
      (((as (Fin.last k)).subst (Subst.wkN (2 * k))).predicate.subst (σ.liftN _).lift) = _
    have ha := congrArg (as (Fin.last k)).subst (Subst.wkN_comp_liftN σ (2 * k))
    rw [← subst_subst, ← subst_subst] at ha
    rw [ih]
    exact congrArg (fun a : Lifting ζ ℓ (n + 2 * k) =>
      ((tele fun j : Fin k => (as j.castSucc).subst σ).snoc a.type).snoc a.predicate) ha

@[simp] theorem IndArgs.recField_subst (E : Env ζ) (a : IndArgs ζ ℓ m ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields)
    (σ : Subst ζ ℓ m n) :
    (a.recField E s c j).subst (σ.liftN _) = (a.subst σ).recField E s c j := by
  simp [recField, subst]

namespace Eliminator

variable (E : Env ζ) (F : Eliminator ζ ℓ m ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  (fs : Subst ζ ℓ (ι.ctors s c).nfields m) (xs : Subst ζ ℓ (ι.ctors s c).nrecFields m)
  (σ : Subst ζ ℓ m n)

@[simp] theorem field_subst (j : Fin (ι.ctors s c).nrecFields) :
    (F.field E s c j).subst (σ.liftN _) = (F.subst σ).field E s c j := by
  simp only [field, RecField.interpret_subst, IndArgs.recField_subst, subst_subst,
    Subst.wkN_comp_liftN]
  rfl

@[simp] theorem targetIndices_subst :
    (F.targetIndices E s c fs).comp σ = (F.subst σ).targetIndices E s c (fs.comp σ) := by
  funext i
  exact Ctor.targetIndex_subst _ _ _ _ i σ

@[simp] theorem iotaType_subst :
    (F.iotaType E s c fs xs).subst σ =
      (F.subst σ).iotaType E s c (fs.comp σ) (xs.comp σ) := by
  rw [iotaType, Inductive.motiveResult_subst, IndArgs.ctor_subst]
  exact congrArg (fun is => Inductive.motiveResult ((F.motive s).subst σ) is
    ((F.args.subst σ).ctor s c (fs.comp σ) (xs.comp σ))) (F.targetIndices_subst E s c fs σ)

@[simp] theorem iotaLhs_subst :
    (F.iotaLhs E s c fs xs).subst σ =
      (F.subst σ).iotaLhs E s c (fs.comp σ) (xs.comp σ) := by
  rw [iotaLhs, apply_subst, targetIndices_subst, IndArgs.ctor_subst]
  rfl

@[simp] theorem iotaIH_subst (j : Fin (ι.ctors s c).nrecFields) :
    (F.iotaIH E s c fs xs j).subst σ =
      (F.subst σ).iotaIH E s c (fs.comp σ) (xs.comp σ) j := by
  rw [iotaIH, Expr.inst_subst, iotaIH, ← field_subst]
  have h := congrArg (F.field E s c j).subst (Subst.append_comp_liftN σ fs)
  rw [← Lifting.subst_subst, ← Lifting.subst_subst] at h
  rw [h]
  rfl

@[simp] theorem iotaRhs_subst :
    (F.iotaRhs E s c fs xs).subst σ =
      (F.subst σ).iotaRhs E s c (fs.comp σ) (xs.comp σ) := by
  rw [iotaRhs, Expr.subst_apps, Expr.subst_apps, Fin.interleave_comp]
  simp only [iotaIH_subst]
  rfl

theorem caseTele_subst :
    Ctx.Lifts σ (F.caseTele E s c) ((F.subst σ).caseTele E s c)
      ((ι.ctors s c).liftCaseSubst σ) := by
  refine Ctx.Lifts.append (.substN (Ctor.ordinaryFieldTele_subst _ _ _ σ)) (.substN ?_)
  simp

@[simp] theorem caseType_subst :
    (F.caseType E s c).subst ((ι.ctors s c).liftCaseSubst σ) =
      (F.subst σ).caseType E s c := by
  simp only [caseType, iotaType_subst, subst_subst, CtorSig.liftCaseSubst,
    Subst.comp_assoc, Subst.wkN_comp_liftN]
  congr 1
  · rw [← Subst.comp_assoc, Subst.wkN_comp_liftN, Subst.comp_assoc]
  · exact Expr.boundVars_subst σ _ _
  · funext i
    exact Subst.liftN_var _ _

@[simp] theorem caseFnType_subst :
    (F.caseFnType E s c).subst σ = (F.subst σ).caseFnType E s c := by
  rw [caseFnType, (F.caseTele_subst E s c σ).pi, caseType_subst]
  rfl

@[simp] theorem caseType_subst_case (ihs : Subst ζ ℓ (ι.ctors s c).nrecFields m) :
    (F.caseType E s c).subst ((ι.ctors s c).caseSubst fs xs ihs) =
      F.iotaType E s c fs xs := by
  rw [caseType, iotaType_subst, subst_subst]
  have hw : ((Subst.wkN (ι.ctors s c).nfields).comp
      (Subst.wkN (2 * (ι.ctors s c).nrecFields))).comp ((ι.ctors s c).caseSubst fs xs ihs) =
      Subst.id := by
    funext i
    simp [Subst.wkN, Subst.comp, CtorSig.caseSubst]
  rw [hw, subst_id]
  congr 1
  · funext i
    simp [CtorSig.caseOrdinary, CtorSig.caseSubst, Subst.comp, Expr.boundVars]
  · funext j
    simp only [CtorSig.caseRecursive, CtorSig.caseSubst, Subst.comp, Expr.subst]
    rw [Fin.append_right, Fin.interleave_left]

@[simp] theorem motiveType_subst :
    (F.motiveType s E).subst σ = (F.subst σ).motiveType s E := by
  simp only [motiveType, Tele.foldr_snoc, Expr.subst, Ctx.pi_subst, Inductive.indexTele_subst,
    IndArgs.ind_subst, IndArgs.subst_subst, Subst.wkN_comp_liftN]
  have h := Expr.boundVars_subst σ (ι.nindices s) 0
  rw [show Subst.comp (Expr.boundVars m (ι.nindices s) 0) (σ.liftN _) =
    Expr.boundVars n (ι.nindices s) 0 from h, ← IndArgs.subst_subst]
  rfl

@[simp] theorem motiveType_wkN (k : Nat) :
    (F.motiveType s E).wkN k = (F.subst (Subst.wkN k)).motiveType s E := by
  rw [Expr.wkN_eq_subst, motiveType_subst]
  rfl

@[simp] theorem caseFnType_wkN (k : Nat) :
    (F.caseFnType E s c).wkN k = (F.subst (Subst.wkN k)).caseFnType E s c := by
  rw [Expr.wkN_eq_subst, caseFnType_subst]
  rfl

end Eliminator

end Metalean
