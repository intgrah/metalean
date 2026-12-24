/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Validity
public import Metalean.Model.Block
public import Metalean.Typing.Structure

import Metalean.Meta.Judgement
import Metalean.Syntax.Inductive.Iota.Substitution
import Metalean.Syntax.Structure.Projection

@[expose] public noncomputable section

namespace Metalean

section Block

variable {ζ : Sigs} {ℓ n : Nat}

/-- The block's typing premises hold in the domain model at target `Δ`. -/
abbrev Block (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) :=
  @Interpretation.Block ζ ℓ E (fun {_} Γ a A => Judgment E Δ Γ a a A)

/-- The positive field's typing premises hold in the domain model at target `Δ`. -/
abbrev FieldJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) :=
  @Interpretation.FieldJudgment ζ ℓ E (fun {_} Γ a A => Judgment E Δ Γ a a A)

end Block

section Input

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

theorem Judgment.id (hΓ : E[Γ] ⊢ ok) (v : Var m) :
    Judgment E Δ Γ (Subst.id v) (Subst.id v) ((Γ.get v).subst Subst.id) := by
  have ⟨_, ht⟩ := hΓ.get v
  rw [Expr.subst_id]
  exact .var ht

theorem Block.inputTele {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Subst ζ ℓ ι.nparams m} (h : Block E Δ I)
    (hp : ∀ p, Judgment E Δ Γ (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) (i : Fin ι.nnestables) :
    TeleJudgment E Δ Γ (I.inputTele ls ps₁ i) := by
  have ⟨_, ha, _, _, _, _, _⟩ := h
  exact Context.substN (ha ls i) ((I.forall_paramSubst _ (Judgment E Δ Γ)).mpr fun p => (hp p).left)

end Input

section Formation

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

/--
Both argument tuples instantiate the same block at the same levels, with corresponding
ordinary and nestable arguments related by `R`.
-/
structure IndArgsJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m)
    (a₁ a₂ : IndArgs ζ ℓ m ι)
    (R : ∀ {m}, Ctx ζ ℓ 0 m → Expr ζ ℓ m → Expr ζ ℓ m → Expr ζ ℓ m → Prop :=
      fun Γ => Judgment E Δ Γ) : Prop where
  head : a₁.head = a₂.head
  levels : a₁.levels = a₂.levels
  params : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
    ((E.get a₁.head).block.paramType a₁.levels a₁.params p)
  inputs : ∀ i, R (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i)
    (a₁.inputs i) (a₂.inputs i) (.sort ((E.get a₁.head).block.inputLevels i){a₁.levels})

theorem IndArgsJudgment.left (h : IndArgsJudgment E Δ Γ a₁ a₂) : IndArgsJudgment E Δ Γ a₁ a₁ :=
  ⟨rfl, rfl, fun p => (h.params p).left, fun i => (h.inputs i).left⟩

theorem IndArgsJudgment.eq (h : IndArgsJudgment E Δ Γ a₁ a₂) : IndArgsEq E Γ a₁ a₂ :=
  ⟨h.head, h.levels, fun p => (h.params p).eq, fun i => (h.inputs i).eq⟩

theorem Approximates.ind_step {r : Evaluation ζ ℓ n}
    (hr : r ≤ fun _ => eval E Δ) (hE : EnvWF E)
    (hη : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (ha : ∀ i, E[Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i] ⊢
      a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i)
    (hg : ∀ c j, Approximates E Δ r Γ (fieldFamily E a₁ s c j) (fieldFamily E a₂ s c j)) :
    Approximates E Δ (evalStep E Δ r) Γ (a₁.ind s is₁) (a₂.ind s is₂) := by
  have hcode {ξ₁ ξ₂ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} (w : Related E Δ Γ ξ₁ ξ₂ ρ)
      (xp : Val ζ ℓ n ι.nparams) (xf : (c : Fin (ι.nctors s)) → Val ζ ℓ n (ι.ctors s c).nposFields) :
      inductiveCode E Δ (a₁.subst ξ₁) s (is₁.comp ξ₁) r xp xf =
        inductiveCode E Δ (a₂.subst ξ₂) s (is₂.comp ξ₂) r xp xf := by
    have hb := indArgsName_subst_eq (a₁ := a₁) (a₂ := a₂) hE w.left.source w.left.target w.eq
      ⟨hη, hl, fun p => (hp p).eq, ha⟩
    have hη' : (a₁.subst ξ₁).head = (a₂.subst ξ₂).head := hη
    have hl' : (a₁.subst ξ₁).levels = (a₂.subst ξ₂).levels := hl
    have hj : indexNames E Δ (a₁.subst ξ₁) s (is₁.comp ξ₁) =
        indexNames E Δ (a₂.subst ξ₂) s (is₂.comp ξ₂) := by
      apply indexNames_eq hE hη' hl'
      · intro p
        simpa using! w.sub (hp p).eq
      · intro i
        simpa using! w.sub (hi i)
    simp only [inductiveCode]
    congr 2
    funext c i ts
    ext ys : 1
    simp only [ContinuousHom.ofFun_apply]
    rw [hb, hη', hl']
  have hmono (b : IndArgs ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n)
      {ps₁ ps₂ : Val ζ ℓ n ι.nparams} {fs₁ fs₂ : (c : Fin (ι.nctors s)) → Val ζ ℓ n (ι.ctors s c).nposFields}
      (h₁ : ps₁ ≤ ps₂) (h₂ : fs₁ ≤ fs₂) :
      inductiveCode E Δ b s is r ps₁ fs₁ ≤ inductiveCode E Δ b s is (fun _ => eval E Δ) ps₂ fs₂ := by
    have hm : ωScottContinuous
        (fun x : Evaluation ζ ℓ n × Val ζ ℓ n ι.nparams ×
          ((c : Fin (ι.nctors s)) → Val ζ ℓ n (ι.ctors s c).nposFields) =>
          inductiveCode E Δ b s is x.1 x.2.1 x.2.2) := by fun_prop
    exact hm.monotone (⟨hr, h₁, h₂⟩ : (r, ps₁, fs₁) ≤ (fun _ => eval E Δ, ps₂, fs₂))
  constructor
  intro k ψ σ ρ τ xs w
  have hstep (a : IndArgs ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) :
      evalStep E Δ r k ((a.ind s is).subst ψ) σ ρ =
        inductiveCode E Δ (a.subst (ψ.comp σ)) s (is.comp (ψ.comp σ)) r
          (fun p => r k ((a.params p).subst ψ) σ ρ)
          (fun c j => r k ((fieldFamily E a s c j).subst ψ) σ ρ) := by
    simp only [fieldFamily_subst, ← IndArgs.subst_subst, ← Subst.comp_assoc]
    rfl
  have hev (a : IndArgs ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) :
      eval E Δ (a.ind s is) τ xs =
        inductiveCode E Δ (a.subst τ) s (is.comp τ) (fun _ => eval E Δ)
          (fun p => eval E Δ (a.params p) τ xs)
          (fun c j => eval E Δ (fieldFamily E a s c j) τ xs) :=
    eval_eq E Δ (a.ind s is) τ xs
  rw [hstep, hstep, hev, hev, hcode w, ← hcode w.symm]
  exact ⟨hmono _ _ (fun p => ((hp p).approximates hr |>.le ψ σ ρ w).1)
      (fun c j => ((hg c j).le ψ σ ρ w).1),
    hmono _ _ (fun p => ((hp p).approximates hr |>.le ψ σ ρ w).2)
      (fun c j => ((hg c j).le ψ σ ρ w).2)⟩

theorem Judgment.ind_of_approx
    (ht : E[Γ] ⊢ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (E.get a₁.head).block.level{a₁.levels})
    (ha : Approximates E Δ (fun _ => eval E Δ) Γ (a₁.ind s is₁) (a₂.ind s is₂)) :
    Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (E.get a₁.head).block.level{a₁.levels}) := by
  apply Judgment.ofSort ht ha.agrees
  intro σ ρ _ hz
  rw [IndArgs.ind, eval_eq, evaluate, decodeProp_unfold, inductiveCode, unpack_pack, restrict]
  simp [indArgsName, hz]

end Formation

section FieldFamily

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}

theorem Context.lam_congr {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ B : Expr ζ ℓ (m + k)}
    (h : Context E Δ (Θ ++ Ξ))
    (hp : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hb : Judgment E Δ (Γ ++ Ξ.substN ψ₁ k) b₁ b₂ B) :
    Judgment E Δ Γ ((Ξ.substN ψ₁ k).lam b₁) ((Ξ.substN ψ₂ k).lam b₂)
      ((Ξ.substN ψ₁ k).pi B) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ t ih =>
    have .snoc h ⟨u, ht⟩ := h
    have hw : TeleWF E (fun _ => True) Θ Ξ := by
      simpa using (Context.wf h).teleWF.of_append.2
    have jt := ht.substitution_congr h (Judgment.liftN hw hp)
    have ⟨_, hB⟩ := hb.eq.regular
    exact ih h (jt.lambda hB (jt.eq.snocConv hB) hb (jt.eq.snocConv hb.eq))

theorem Context.approximates_lam {p : Nat} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ p (p + k)}
    {ψ₁ ψ₂ : Subst ζ ℓ p m} {b₁ b₂ : Expr ζ ℓ (m + k)} {r : Evaluation ζ ℓ n}
    (h : Context E Δ (Θ ++ Ξ)) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hp : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁))
    (hb : Approximates E Δ r (Γ ++ Ξ.substN ψ₁ k) b₁ b₂) :
    Approximates E Δ r Γ ((Ξ.substN ψ₁ k).lam b₁) ((Ξ.substN ψ₂ k).lam b₂) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ t ih =>
    have .snoc h ⟨_, ht⟩ := h
    have hw : TeleWF E (fun _ => True) Θ Ξ := by
      simpa using (Context.wf h).teleWF.of_append.2
    have jt := ht.substitution_congr h (Judgment.liftN hw hp)
    exact ih h (Approximates.lambda hr he jt hb)

variable {b : IndArgs ζ ℓ m ι}
    {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
    {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {σ ρ}
    (w : Admissible E Δ Γ σ ρ)
    (h : TeleJudgment E Δ Γ (((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params))
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs i))
    (ef : ∀ i, E[Δ] ⊢ (fs i).subst σ ≡ ts i :
      ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels (b.params.comp σ) (fs.comp σ) i)

include w h hf ef

theorem Admissible.ordinaryFields :
    Related E Δ (Γ ++ ((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params)
      (Fin.append σ (fs.comp σ)) (Fin.append σ ts) (Fin.append ρ fun i => eval E Δ (fs i) σ ρ) := by
  apply h.related
  · have hv := w.comp (ψ := Fin.append Subst.id fs) (h.wf.appendCtxWF w.source)
      (Judgment.extendFamily (Judgment.id w.source) fun i => by simpa using hf i)
    simpa [Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] using hv
  · exact SubstEq.extendFamily w.typed fun i => by simpa using ef i
  · simpa using w.refl

theorem apps_fieldFamily {u : Level ℓ} (j : Fin (ι.ctors s c).nposFields)
    (hb : Judgment E Δ (Γ ++ ((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params)
      ((b.posField E s c j).type (b.subst (Subst.wkN _)))
      ((b.posField E s c j).type (b.subst (Subst.wkN _))) (.sort u)) :
    apps (eval E Δ (fieldFamily E b s c j) σ ρ) ts (fun i => eval E Δ (fs i) σ ρ) =
      eval E Δ (((E.get b.head).block.ctors s c).positiveFieldExpr b fs j) σ ρ := by
  have hw := w.ordinaryFields h hf ef
  have he : ((b.posField E s c j).type (b.subst (Subst.wkN _))).subst (Fin.append Subst.id fs) =
      ((E.get b.head).block.ctors s c).positiveFieldExpr b fs j := by
    simp [IndArgs.posField, Ctor.positiveFieldExpr, PosField.instantiatedType]
  rw [fieldFamily, h.apps_lam hb.agrees hw.right, ← hb.agrees hw, ← he, eval_subst]
  simp [Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]

end FieldFamily

section Field

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m}
  {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ} {Θ : Ctx ζ ℓ 0 k}
  {ps : Subst ζ ℓ ι.nparams k} {d : FieldSig ι.toIndArity} {fd : PosField ζ ℓ k d}
  {ψ₁ ψ₂ : Subst ζ ℓ k m}

theorem Judgment.params_wkN {Ξ : Ctx ζ ℓ m (m + k)}
    (hp : ∀ p, Judgment E Δ Γ (a₁.params p) (a₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels a₁.params p))
    (p : Fin ι.nparams) :
    let b₁ := a₁.subst (Subst.wkN k)
    let b₂ := a₂.subst (Subst.wkN k)
    Judgment E Δ (Γ ++ Ξ) (b₁.params p) (b₂.params p)
      ((E.get a₁.head).block.paramType a₁.levels b₁.params p) := by
  have j := (hp p).wkN (Ξ := Ξ)
  simp only [Expr.wkN_eq_subst, Inductive.paramType_subst] at j
  exact j

theorem IndArgsJudgment.wkN (h : IndArgsJudgment E Δ Γ a₁ a₂)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (Ξ : Ctx ζ ℓ m (m + k)) :
    IndArgsJudgment E Δ (Γ ++ Ξ) (a₁.subst (Subst.wkN k)) (a₂.subst (Subst.wkN k)) := by
  refine ⟨h.head, h.levels, Judgment.params_wkN h.params, fun i => ?_⟩
  have hΘ := (hE.entryWF a₁.head).block.inputTele i (fun p => (h.params p).eq.left)
  simpa using (h.inputs i).substitution (hΘ.appendCtxWF hΓ) (Judgment.liftN hΘ (Judgment.var_wkN hΓ Ξ))

/--
The substitutions instantiate the field context with semantically equal terms
and give the ordinary parameters of the two argument tuples.
-/
structure FieldInstantiation (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι)
    (ls : Fin ι.nlevels → Level ℓ) (Θ : Ctx ζ ℓ 0 k) (ps : Subst ζ ℓ ι.nparams k)
    (Γ : Ctx ζ ℓ 0 m) (a₁ a₂ : IndArgs ζ ℓ m ι) (ψ₁ ψ₂ : Subst ζ ℓ k m) : Prop where
  block : (E.get a₁.head).block = I
  levels : a₁.levels = ls
  params₁ : ps.comp ψ₁ = a₁.params
  params₂ : ps.comp ψ₂ = a₂.params
  subst : ∀ i, Judgment E Δ Γ (ψ₁ i) (ψ₂ i) ((Θ.get i).subst ψ₁)

theorem FieldInstantiation.liftN {p : Nat} {Ξ : Ctx ζ ℓ k (k + p)}
    (h : FieldInstantiation E Δ I ls Θ ps Γ a₁ a₂ ψ₁ ψ₂) (hw : TeleWF E (fun _ => True) Θ Ξ) :
    FieldInstantiation E Δ I ls (Θ ++ Ξ) (ps.comp (Subst.wkN p)) (Γ ++ Ξ.substN ψ₁ p)
      (a₁.subst (Subst.wkN p)) (a₂.subst (Subst.wkN p)) (ψ₁.liftN p) (ψ₂.liftN p) :=
  ⟨h.block, h.levels, Subst.comp_wkN_liftN h.params₁, Subst.comp_wkN_liftN h.params₂,
    Judgment.liftN hw h.subst⟩

private abbrev IndArgsApprox (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n)
    (Γ : Ctx ζ ℓ 0 m) (a₁ a₂ : IndArgs ζ ℓ m ι) :=
  IndArgsJudgment E Δ Γ a₁ a₂ fun Γ a b A => (E[Γ] ⊢ a ≡ b : A) ∧ Approximates E Δ r Γ a b

private theorem IndArgsJudgment.approximates (h : IndArgsJudgment E Δ Γ a₁ a₂) :
    IndArgsApprox E Δ (fun _ => eval E Δ) Γ a₁ a₂ :=
  ⟨h.head, h.levels, h.params, fun i => ⟨(h.inputs i).eq, (h.inputs i).approximates le_rfl⟩⟩

private theorem IndArgsApprox.mono {r r' : Evaluation ζ ℓ n}
    (h : IndArgsApprox E Δ r Γ a₁ a₂) (hr : r' ≤ r) : IndArgsApprox E Δ r' Γ a₁ a₂ :=
  { h with inputs := fun i => ⟨(h.inputs i).1, (h.inputs i).2.mono hr⟩ }

private theorem IndArgsApprox.wkN {r : Evaluation ζ ℓ n} (h : IndArgsApprox E Δ r Γ a₁ a₂)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (Ξ : Ctx ζ ℓ m (m + k)) :
    IndArgsApprox E Δ r (Γ ++ Ξ) (a₁.subst (Subst.wkN k)) (a₂.subst (Subst.wkN k)) := by
  refine ⟨h.head, h.levels, Judgment.params_wkN h.params, fun i => ?_⟩
  have hΘ := (hE.entryWF a₁.head).block.inputTele i (fun p => (h.params p).eq.left)
  exact ⟨Defeq.inputs_wkN (fun j => (h.inputs j).1) i,
    by simpa using (h.inputs i).2.wkN_liftN hΓ hΘ Ξ⟩

private def PreservesFormationApprox (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n) : Prop :=
  ∀ {ι m} {Γ : Ctx ζ ℓ 0 m} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m},
  E[Γ] ⊢ ok → Block E Δ (E.get a₁.head).block → IndArgsApprox E Δ r Γ a₁ a₂ →
  (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i) →
  Approximates E Δ r Γ (a₁.ind s is₁) (a₂.ind s is₂)

private theorem FieldJudgment.approximates_type {r : Evaluation ζ ℓ n}
    (hE : EnvWF E) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hF : PreservesFormationApprox E Δ r) (h : FieldJudgment E Δ I ls Θ ps fd)
    (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hσ : FieldInstantiation E Δ I ls Θ ps Γ a₁ a₂ ψ₁ ψ₂)
    (hargs : IndArgsApprox E Δ r Γ a₁ a₂) :
    (E[Γ] ⊢ (fd.subst ψ₁).type a₁ ≡ (fd.subst ψ₂).type a₂ : .sort (fd.level E I ls)) ∧
    Approximates E Δ r Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) ∧
    (r = (fun _ => eval E Δ) → IndArgsJudgment E Δ Γ a₁ a₂ →
      Judgment E Δ Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) (.sort (fd.level E I ls))) := by
  induction h using Interpretation.FieldJudgment.rec (motive_1 := fun _ _ => True) generalizing m with
  | intro => trivial
  | const ht =>
    have h := ht.substitution_congr hΘ hσ.subst
    exact ⟨h.eq, h.approximates he, fun _ _ => h⟩
  | @pi ι I ls k Θ ps d t u b ht _ ih =>
    have jt := ht.substitution_congr hΘ hσ.subst
    have hw : TeleWF E (fun _ => True) Θ (.snoc .nil t) := .snoc .nil ⟨u, trivial, ht.eq⟩
    have ⟨hb, hb', jb⟩ := ih j (.snoc hΘ ⟨u, ht⟩) (.snoc hΓ ⟨u, jt.eq.left⟩) (hσ.liftN hw)
      (hargs.wkN hE hΓ (.snoc .nil (t.subst ψ₁)))
    have hconv := jt.eq.snocConv hb
    exact ⟨.forallEDF jt.eq hb hconv, .forallE hr he jt hb hb', fun hr ha =>
      jt.pi (jb hr (ha.wkN hE hΓ (.snoc .nil (t.subst ψ₁)))) hconv⟩
  | @leaf ι I ls k Θ ps t is hi =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    have hi' i : E[Γ] ⊢ is.comp ψ₁ i ≡ is.comp ψ₂ i :
        (E.get a₁.head).block.indexType a₁.levels t a₁.params (is.comp ψ₁) i := by
      simpa [← hp₁] using ((hi i).substitution_congr hΘ hψ).eq
    have ht := Defeq.indDF (a₁ := a₁) (a₂ := a₂) hargs.head hargs.levels
      (fun p => (hargs.params p).eq) (fun i => (hargs.inputs i).1) hi'
    have hu := hF hΓ j hargs hi'
    exact ⟨ht, hu, fun e _ => Judgment.ind_of_approx ht (e ▸ hu)⟩
  | @input ι I ls k Θ ps i xs hx =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    have hu := j.inputTele hargs.params i
    have hx' q : Judgment E Δ Γ (xs.comp ψ₁ q) (xs.comp ψ₂ q)
        ((E.get a₁.head).block.inputType a₁.levels a₁.params i (xs.comp ψ₁) q) := by
      simpa [hp₁] using (hx q).substitution_congr hΘ hψ
    let Ξ := (E.get a₁.head).block.inputTele a₁.levels a₁.params i
    have hj := Judgment.extendFamily (Ξ := Ξ) (xs := xs.comp ψ₁) (ys := xs.comp ψ₂)
      (Judgment.id (Δ := Δ) hΓ) (by simpa [Ξ] using hx')
    have hw := hu.wf.appendCtxWF hΓ
    have ht := (hargs.inputs i).1.substitution_congr (.ofEq hw fun v => (hj v).eq)
    have hh := (hargs.inputs i).2.substitution_tele hΓ hu hj (by
      intro σ τ ρ w
      simpa using! w)
    refine ⟨ht, hh, fun e h => ?_⟩
    subst r
    exact ⟨ht, hh.agrees, ((h.inputs i).left.substitution hw fun v => (hj v).left).fixed⟩
  | @nested ι I ls k Θ ps κ fields t η ds args us qs is hB hq _ he' hi _ ih =>
    let b (a : IndArgs ζ ℓ m ι) (ψ : Subst ζ ℓ k m) :
        IndArgs ζ ℓ m ⟨κ, fields⟩ := ⟨η, us, qs.comp ψ,
      fun i => ((args i).subst (ψ.liftN _)).type (a.subst (Subst.wkN _))⟩
    have jq p : Judgment E Δ Γ (qs.comp ψ₁ p) (qs.comp ψ₂ p)
        ((E.get η).block.paramType us (qs.comp ψ₁) p) := by
      simpa using (hq p).substitution_congr hΘ hσ.subst
    have ja : IndArgsApprox E Δ r Γ (b a₁ ψ₁) (b a₂ ψ₂) := by
      refine ⟨rfl, rfl, jq, fun i => ?_⟩
      have hu := Block.inputTele hB hq i
      have hv := hσ.liftN hu.wf
      rw [Inductive.inputTele_subst] at hv
      have hΞ := (Block.inputTele hB jq i).wf
      have hb := ih i j (hu.appendCtx hΘ) (hΞ.appendCtxWF hΓ) hv
        (hargs.wkN hE hΓ _)
      rw [he' i] at hb
      exact ⟨hb.1, hb.2.1⟩
    have hi' i : E[Γ] ⊢ is.comp ψ₁ i ≡ is.comp ψ₂ i :
        (E.get η).block.indexType us t (qs.comp ψ₁) (is.comp ψ₁) i := by
      simpa using ((hi i).substitution_congr hΘ hσ.subst).eq
    have ht := Defeq.indDF (a₁ := b a₁ ψ₁) (a₂ := b a₂ ψ₂) rfl rfl
      (fun p => (jq p).eq) (fun i => (ja.inputs i).1) hi'
    have hu := hF hΓ hB ja hi'
    exact ⟨ht, hu, fun e _ => Judgment.ind_of_approx ht (e ▸ hu)⟩

private theorem Block.approximates_fieldFamily {r : Evaluation ζ ℓ n}
    (hE : EnvWF E) (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hF : PreservesFormationApprox E Δ r)
    (j : Block E Δ (E.get a₁.head).block) (hΓ : E[Γ] ⊢ ok)
    (ha : IndArgsApprox E Δ r Γ a₁ a₂)
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nposFields) :
    Approximates E Δ r Γ (fieldFamily E a₁ s c f) (fieldFamily E a₂ s c f) ∧
    (r = (fun _ => eval E Δ) → IndArgsJudgment E Δ Γ a₁ a₂ →
    Judgment E Δ (Γ ++ ((E.get a₁.head).block.ctors s c).ordinaryFieldTele a₁.levels a₁.params)
      ((a₁.posField E s c f).type (a₁.subst (Subst.wkN _)))
      ((a₂.posField E s c f).type (a₂.subst (Subst.wkN _)))
      (.sort ((((E.get a₁.head).block.ctors s c).positive f).level E
        (E.get a₁.head).block Level.param){a₁.levels})) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hw := ((hE.entryWF a₁.head).block.ctors s c).ordinaryTele a₁.levels
  have hs := ((E.get a₁.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr ha.params
  have hΞ := ((hE.entryWF a₁.head).block.ctors s c).ordinaryFieldTele (fun p => (ha.params p).eq.left)
  have hv := Judgment.liftN hw hs
  rw [← Ctx.instL_append] at hv
  have ⟨_, hb, hj⟩ := FieldJudgment.approximates_type hE hr he hF (jr a₁.levels f)
    j (jo _ _ _) (hΞ.appendCtxWF hΓ) ⟨rfl, rfl, by simp, by simp, hv⟩
    (ha.wkN hE hΓ _)
  refine ⟨?_, fun e h => by
    simpa [IndArgs.posField, ← ha.head, ← ha.levels] using hj e (h.wkN hE hΓ _)⟩
  have h := jo a₁.levels s c
  rw [Ctx.instL_append] at h
  simpa [fieldFamily, IndArgs.posField, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
    ← ha.head, ← ha.levels] using
    Context.approximates_lam h hr he hs hb

private theorem preservesFormationApprox (hE : EnvWF E) :
    PreservesFormationApprox E Δ (fun _ => eval E Δ) := by
  apply ContinuousHom.leastFix_induction_le (evalStep E Δ) (P := PreservesFormationApprox E Δ)
  · exact fun _ _ _ _ => .bot
  · intro r hr he hF ι m Γ a₁ a₂ s is₁ is₂ hΓ j ha hi
    exact Approximates.ind_step he hE ha.head ha.levels ha.params (fun i => (ha.inputs i).1) hi
      (fun c f => (j.approximates_fieldFamily hE hr he hF hΓ (ha.mono hr) c f).1)
  · intro c ih ι m Γ a₁ a₂ s is₁ is₂ hΓ j ha hi
    exact .of_ωSup fun i => ih i hΓ j (ha.mono (le_ωSup c i)) hi

theorem Block.ind (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (ha : IndArgsJudgment E Δ Γ a₁ a₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i)) :
    Judgment E Δ Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (E.get a₁.head).block.level{a₁.levels}) := by
  apply Judgment.ind_of_approx
    (.indDF ha.head ha.levels ha.eq.params ha.eq.inputs (fun i => (hi i).eq))
  constructor
  intro k ψ σ ρ τ xs w
  exact (preservesFormationApprox hE w.left.source j ha.approximates (fun i => (hi i).eq)).le ψ σ ρ w

theorem FieldJudgment.type (hE : EnvWF E) (h : FieldJudgment E Δ I ls Θ ps fd)
    (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hσ : FieldInstantiation E Δ I ls Θ ps Γ a₁ a₂ ψ₁ ψ₂)
    (ha : IndArgsJudgment E Δ Γ a₁ a₂) :
    Judgment E Δ Γ ((fd.subst ψ₁).type a₁) ((fd.subst ψ₂).type a₂) (.sort (fd.level E I ls)) := by
  have ⟨_, _, ht⟩ := FieldJudgment.approximates_type hE
    (le_of_eq (ContinuousHom.leastFix_eq (evalStep E Δ))) le_rfl (preservesFormationApprox hE)
    h j hΘ hΓ hσ ha.approximates
  exact ht rfl ha

namespace Block

variable (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
  (hΓ : E[Γ] ⊢ ok) (ha : IndArgsJudgment E Δ Γ a₁ a₂)

include hE j hΓ ha

theorem posField
    (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nposFields) :
    Judgment E Δ (Γ ++ ((E.get a₁.head).block.ctors s c).ordinaryFieldTele a₁.levels a₁.params)
      ((a₁.posField E s c f).type (a₁.subst (Subst.wkN _)))
      ((a₂.posField E s c f).type (a₂.subst (Subst.wkN _)))
      (.sort ((((E.get a₁.head).block.ctors s c).positive f).level E
        (E.get a₁.head).block Level.param){a₁.levels}) :=
  (j.approximates_fieldFamily hE (le_of_eq (ContinuousHom.leastFix_eq (evalStep E Δ)))
    le_rfl (preservesFormationApprox hE) hΓ ha.approximates c f).2 rfl ha

theorem positiveFieldExpr {c : Fin (ι.nctors s)} {fs₁ fs₂ : Subst ζ ℓ (ι.ctors s c).nfields m}
    (hf : ∀ i, Judgment E Δ Γ (fs₁ i) (fs₂ i)
      (((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fs₁ i))
    (f : Fin (ι.ctors s c).nposFields) :
    letI C := (E.get a₁.head).block.ctors s c
    Judgment E Δ Γ (C.positiveFieldExpr a₁ fs₁ f) (C.positiveFieldExpr a₂ fs₂ f)
      (.sort ((C.positive f).level E (E.get a₁.head).block Level.param){a₁.levels}) := by
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hψ := Ctor.forall_ordinarySubst le_rfl ha.params hf
  have hb := FieldJudgment.type hE (jr a₁.levels f)
    j (jo _ _ _) hΓ ⟨rfl, rfl, by simp, by simp, hψ⟩ ha
  simpa [Ctor.positiveFieldExpr, PosField.instantiatedType, ← ha.levels] using hb

end Block

end Field

section Structure

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m}
  {Δ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ m}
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
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have ⟨h, t⟩ := ho ls i
  let ψ := Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le)
  have v := w.comp (ψ := ψ) (Context.wf h) (Ctor.forall_ordinarySubst i.isLt.le hp
    fun k => hf (k.castLE i.isLt.le))
  unfold ψ at v
  rw [Subst.append_comp, Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] at v
  dsimp only [Ctor.ordinaryFieldExpr, Ctor.fieldType]
  rw [eval_subst, Subst.append_comp,
    Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]
  exact t.agrees (Context.related h v (Ctor.forall_ordinarySubst i.isLt.le ep
    fun k => ef (k.castLE i.isLt.le)))

theorem projectedFields {b₁ b₂ : IndArgs ζ ℓ n ι}
    (hE : EnvWF E) (h : Projectible ι s c)
    {fs : Subst ζ ℓ (ι.ctors s c).nfields n} {gs : Subst ζ ℓ (ι.ctors s c).nposFields n}
    {t : Expr ζ ℓ n} (hw : E[Δ] ⊢ ok) (hargs : IndArgsEq E Δ b₁ b₂)
    (ht : E[Δ] ⊢ b₁.ctor s c fs gs ≡ t : b₁.ind s h.indices) :
    let C := (E.get b₁.head).block.ctors s c
    (∀ i, E[Δ] ⊢ fs i ≡ .proj i.val t : C.ordinaryFieldExpr b₁.levels b₁.params fs i) ∧
    ∀ j, E[Δ] ⊢ gs j ≡ .proj ((ι.ctors s c).nfields + j.val) t : C.positiveFieldExpr b₁ fs j := by
  have ⟨hp₁, ha₁, hf, hg⟩ := ht.left.ctor_typed hE hw
  have hB := (hE.entryWF b₁.head).block
  have hC := hB.ctors s c
  have e (i) := h.projTerm_ctor hE (.id hw) i hp₁ ha₁ hf hg
  constructor
  · intro i
    have q := (e i).symm.trans (h.projTerm_congr hE i hargs ht)
    exact .defeqDF (hC.ordinaryFieldExpr_congr hB.params i hp₁ (fun k _ => e k)) q
  · intro j
    have r := h.projPositive_ctor hE (.id hw) j hp₁ ha₁ hf hg
    have q := r.symm.trans (h.projPositive_congr hE (.id hw) j hargs ht)
    exact .defeqDF (hC.positiveFieldExpr_congr hE (.id hw) j ⟨rfl, rfl, hp₁, ha₁⟩ e) q

theorem project_record {b : IndArgs ζ ℓ n ι}
    (h : Projectible ι s c)
    (hl : (E.get b.head).block.level{b.levels}.rel)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (xs : Val ζ ℓ n ι.nparams)
    (gs : (d : Fin (ι.nctors s)) → Fin (ι.ctors s d).nposFields → V ζ ℓ n)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    let a := indArgsName E Δ b
    let fs := fun (i : Fin (ι.ctors s c).nfields) => Expr.proj i.val t
    let ts := fun i => name E Δ (h.projType E a i t) (fs i)
    let us := fun j => name E Δ (h.projPositiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t)
    let ys := fun (i : Fin (ι.ctors s c).nfields) =>
      (unpack (unpack x).components).field i fun z => pack (.ne (.proj i.val z))
    let zs := fun (j : Fin (ι.ctors s c).nposFields) =>
      (unpack (unpack x).components).posField j fun z => pack (.ne (.proj ((ι.ctors s c).nfields + j.val) z))
    let vs := projectField (project E Δ) ts (fun i => .ofFun fun ws =>
      eval E Δ (((E.get b.head).block.ctors s c).ordinary i).type{b.levels}
        (Fin.append a.params fun j : Fin i.val => fs (j.castLE i.isLt.le)) (Fin.append xs ws)) ys
    project E Δ t (inductiveCode E Δ b s is (fun _ => eval E Δ) xs gs, x) =
      withFields s c (unpack x).major
        (pack (.ctor a s c ts us vs fun j => project E Δ (us j) (apps (gs c j) fs vs, zs j))) := by
  have hs : ∃ d, Projectible ι s d := ⟨c, h⟩
  obtain rfl := h.ctor_unique hs.choose
  dsimp only
  rw [project_unfold, next, inductiveCode, unpack_pack, reflect]
  simp [indArgsName, -Level.rel, hl, hs]

variable {b : IndArgs ζ ℓ m ι}

theorem record_fixed (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : Projectible ι s c) (hl : (E.get b.head).block.level{b.levels}.rel)
    (w : Admissible E Δ Γ σ ρ)
    (hargs : IndArgsJudgment E Δ Γ b b)
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i)
      (((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels b.params fs i))
    (hg : ∀ i, Judgment E Δ Γ (gs i) (gs i)
      (((E.get b.head).block.ctors s c).positiveFieldExpr b fs i))
    {is : Fin (ι.nindices s) → Expr ζ ℓ m}
    (ht : E[Γ] ⊢ b.ctor s c fs gs : b.ind s is) :
    let A := b.ind s is
    let a := b.ctor s c fs gs
    project E Δ (name E Δ (A.subst σ) (a.subst σ)) (eval E Δ A σ ρ, eval E Δ a σ ρ) =
      eval E Δ a σ ρ := by
  let B := b.subst σ
  let a := indArgsName E Δ B
  let C := (E.get B.head).block.ctors s c
  let fs' := Subst.comp fs σ
  let gs' := Subst.comp gs σ
  let is' := Subst.comp is σ
  let t := name E Δ (B.ind s h.indices) (B.ctor s c fs' gs')
  let ts := fun (i : Fin (ι.ctors s c).nfields) => Expr.proj i.val t
  let us := fun (r : Fin (ι.ctors s c).nposFields) => Expr.proj ((ι.ctors s c).nfields + r.val) t
  let ps := fun p => eval E Δ (b.params p) σ ρ
  let xs := fun i => eval E Δ (fs i) σ ρ
  let ys := fun r => eval E Δ (gs r) σ ρ
  let ds := fun d r => eval E Δ (fieldFamily E b s d r) σ ρ
  have hty : (b.ind s is).subst σ = B.ind s h.indices :=
    congrArg (B.ind s) (h.indices_eq is')
  have ht' : E[Δ] ⊢ B.ctor s c fs' gs' ≡ t : B.ind s h.indices := by
    have ht₀ := w.refl.sub ht
    rw [hty, IndArgs.ctor_subst] at ht₀
    exact eq_name ht₀
  have ⟨hp', ha', _, _⟩ := ht'.left.ctor_typed hE w.target
  have e := eq_indArgsName (a₁ := B) hE w.target hp' ha'
  have ⟨ef, eg⟩ := projectedFields hE h w.target e ht'
  have hI := (hE.entryWF b.head).block
  have hC := hI.ctors s c
  have en i : name E Δ (C.ordinaryFieldExpr B.levels B.params fs' i) (fs' i) =
      name E Δ (h.projType E a i t) (ts i) :=
    name_eq (.ofDefEq (hC.ordinaryFieldExpr_congr hI.params i e.params (fun k _ => ef k))) (ef i)
  have em r : name E Δ (C.positiveFieldExpr B fs' r) (gs' r) =
      name E Δ (h.projPositiveType E a r t) (us r) :=
    name_eq (.ofDefEq (hC.positiveFieldExpr_congr hE (.id w.target) r e ef)) (eg r)
  have hv : projectField (project E Δ) (fun i => name E Δ (h.projType E a i t) (ts i))
      (fun i => .ofFun fun ws => eval E Δ (C.ordinary i).type{B.levels}
        (Fin.append a.params fun k : Fin i.val => ts (k.castLE i.isLt.le)) (Fin.append ps ws)) xs = xs := by
    apply (projectField_eq_self_iff ..).mpr
    intro i
    have q := (hf i).fixed w
    rw [Ctor.fieldType_subst, j.fieldType w hargs.params hf e.params ef i] at q
    rw [← en i]
    exact q
  have ⟨_, _, _, _, jo, _, _⟩ := j
  have ho := jo b.levels s c
  rw [Ctx.instL_append] at ho
  have hΘ : TeleJudgment E Δ Γ (C.ordinaryFieldTele b.levels b.params) :=
    Context.substN ho (((E.get b.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hargs.params)
  have hg' r : project E Δ (name E Δ (h.projPositiveType E a r t) (us r)) (apps (ds c r) ts xs, ys r) =
      ys r := by
    have hfield := j.posField hE w.source hargs c r
    have he := apps_fieldFamily w hΘ hf ef r hfield
    have q := (hg r).fixed w
    rw [Ctor.positiveFieldExpr_subst, ← he] at q
    rw [← em r]
    exact q
  have hl' : (E.get B.head).block.level{B.levels}.rel := hl
  dsimp only
  rw [hty, IndArgs.ctor_subst, IndArgs.ind.eq_def b, IndArgs.ctor.eq_def b,
    eval_eq E Δ (.ind ..), eval_eq E Δ (.ctor ..), evaluate, evaluate,
    project_record h hl', constructorValue, ite_eq_left hl']
  simp only [components_withFields_ctor, major_withFields_ctor, unpack_pack, Layer.field_ctor, Layer.posField_ctor]
  rw [hv]
  have en' := (funext en).symm
  have em' := (funext em).symm
  have hg'' := funext hg'
  congr 2
  exact congr(Layer.ctor a s c $en' $em' $rfl $hg'')

end Structure

section Abstraction

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {a₁ a₂ : IndArgs ζ ℓ m ι} {s : Fin ι.nsorts}
  {r : Evaluation ζ ℓ n}

theorem Approximates.lam_ofTypes {ts₁ ts₂ : Subst ζ ℓ k m} {b₁ b₂ : Expr ζ ℓ (m + k)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (ht : ∀ i, ∃ u, Judgment E Δ Γ (ts₁ i) (ts₂ i) (.sort u))
    (hb : Approximates E Δ r (Γ ++ Ctx.ofTypes ts₁) b₁ b₂) :
    Approximates E Δ r Γ ((Ctx.ofTypes ts₁).lam b₁) ((Ctx.ofTypes ts₂).lam b₂) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have ⟨u, h⟩ := ht (Fin.last k)
    have hw : Judgment E Δ (Γ ++ Ctx.ofTypes fun i : Fin k => ts₁ i.castSucc)
        ((ts₁ (Fin.last k)).wkN k) ((ts₂ (Fin.last k)).wkN k) (.sort u) := by
      simpa using h.wkN (Ξ := Ctx.ofTypes fun i : Fin k => ts₁ i.castSucc)
    exact ih (fun i => ht i.castSucc) (Approximates.lambda hr he hw hb)

theorem Approximates.fieldLam (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {c : Fin (ι.nctors s)} {b₁ b₂ : Expr ζ ℓ (m + (ι.ctors s c).nfields + (ι.ctors s c).nposFields)}
    (hE : EnvWF E) (j : Block E Δ (E.get a₁.head).block)
    (hΓ : E[Γ] ⊢ ok)
    (hargs : IndArgsJudgment E Δ Γ a₁ a₂)
    (hb : Approximates E Δ r (Γ ++ ((E.get a₁.head).block.ctors s c).fieldTele a₁) b₁ b₂) :
    Approximates E Δ r Γ ((((E.get a₁.head).block.ctors s c).fieldTele a₁).lam b₁)
      ((((E.get a₂.head).block.ctors s c).fieldTele a₂).lam b₂) := by
  let I := (E.get a₁.head).block
  rw [IndArgs.fieldTele_eq, ← Tele.append_assoc] at hb
  have hb₁ := Approximates.lam_ofTypes hr he
    (fun f => ⟨_, j.posField hE hΓ hargs c f⟩) hb
  have ⟨_, _, _, _, jo, _, _⟩ := j
  have h := jo a₁.levels s c
  rw [Ctx.instL_append] at h
  have hp₀ := (I.forall_paramSubst a₁.levels (Judgment E Δ Γ)).mpr hargs.params
  have heq := Context.approximates_lam h hr he hp₀ hb₁
  rw [IndArgs.fieldTele_eq, IndArgs.fieldTele_eq, ← hargs.head, ← hargs.levels]
  simpa [Ctx.lam, Tele.foldr_append, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] using heq

theorem Judgment.boundFields {a : IndArgs ζ ℓ m ι}
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ a.params p : (E.get a.head).block.paramType a.levels a.params p)
    (ha : ∀ i, E[Γ ++ (E.get a.head).block.inputTele a.levels a.params i] ⊢
      a.inputs i : .sort ((E.get a.head).block.inputLevels i){a.levels}) :
    let C := (E.get a.head).block.ctors s c
    let χ := ι.ctors s c
    let b := (a.subst (Subst.wkN χ.nfields)).subst (Subst.wkN χ.nposFields)
    (∀ f, Judgment E Δ (Γ ++ C.fieldTele a) (χ.fieldOrdinary f) (χ.fieldOrdinary f)
      (C.ordinaryFieldExpr b.levels b.params χ.fieldOrdinary f)) ∧
    (∀ j, Judgment E Δ (Γ ++ C.fieldTele a) (χ.fieldPositive j) (χ.fieldPositive j)
      (C.positiveFieldExpr b χ.fieldOrdinary j)) := by
  intro C χ b
  have hc := (hE.entryWF a.head).block.ctors s c
  have hw := (hc.fieldTele hE hΓ hp ha).appendCtxWF hΓ
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hw ⊢
  constructor
  · intro f
    have hv := Judgment.id (Δ := Δ) hw ((f.natAdd m).castAdd χ.nposFields)
    rw [Expr.subst_id, Ctx.get_append, Ctor.ordinaryFieldTele_get, Expr.wkN_eq_subst,
      Ctor.fieldType_subst] at hv
    exact hv
  · intro j
    have hv := Judgment.id (Δ := Δ) hw (j.natAdd (m + χ.nfields))
    rw [Expr.subst_id, Ctor.positiveFieldTeleAux, Ctx.get_append_ofTypes,
      Expr.wkN_eq_subst, Ctor.positiveFieldExpr_subst] at hv
    exact hv

end Abstraction

section Computation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ m ι}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields m} {gs : Subst ζ ℓ (ι.ctors s c).nposFields m}
  {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {us : Subst ζ ℓ (ι.ctors s c).nposFields n}

theorem TeleJudgment.ofTypes {k : Nat} {ts : Subst ζ ℓ k m}
    (ht : ∀ i, ∃ u, Judgment E Δ Γ (ts i) (ts i) (.sort u)) :
    TeleJudgment E Δ Γ (Ctx.ofTypes ts) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ⟨u, h⟩ := ht (Fin.last k)
    exact .snoc (ih fun i => ht i.castSucc) ⟨u, by
      simpa [Ctx.ofTypes] using h.wkN⟩

theorem Block.fieldTele (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get a.head).block)
    (hargs : IndArgsJudgment E Δ Γ a a)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let χ := ι.ctors s c
    let C := (E.get a.head).block.ctors s c
    let Ξ := C.ordinaryFieldTele a.levels a.params
    let Φ := C.positiveFieldTele (a.subst (Subst.wkN χ.nfields)) (Expr.boundVars m χ.nfields 0)
    TeleJudgment E Δ Γ Ξ ∧ TeleJudgment E Δ (Γ ++ Ξ) Φ := by
  intro χ C Ξ Φ
  have ⟨_, _, _, _, jo, _, _⟩ := j
  have h := jo a.levels s c
  rw [Ctx.instL_append] at h
  have hp₀ := ((E.get a.head).block.forall_paramSubst a.levels (Judgment E Δ Γ)).mpr hargs.params
  have hΞ : TeleJudgment E Δ Γ Ξ := by
    simpa [Ξ, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] using Context.substN h hp₀
  have hΦ : TeleJudgment E Δ (Γ ++ Ξ) Φ := by
    apply TeleJudgment.ofTypes
    intro f
    have ht := j.posField hE hΓ hargs c f
    rw [IndArgs.posField_type] at ht
    exact ⟨_, ht⟩
  exact ⟨hΞ, hΦ⟩

theorem Related.fields (w : Admissible E Δ Γ σ ρ)
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f)
      (((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels a.params fs f))
    (hg : ∀ j, Judgment E Δ Γ (gs j) (gs j)
      (((E.get a.head).block.ctors s c).positiveFieldExpr a fs j))
    (ef : ∀ f, E[Δ] ⊢ (fs f).subst σ ≡ ts f :
      ((E.get a.head).block.ctors s c).ordinaryFieldExpr a.levels (a.params.comp σ) (fs.comp σ) f)
    (eg : ∀ j, E[Δ] ⊢ (gs j).subst σ ≡ us j :
      ((E.get a.head).block.ctors s c).positiveFieldExpr (a.subst σ) (fs.comp σ) j)
    (hΞ : TeleJudgment E Δ Γ (((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params))
    (hΦ : TeleJudgment E Δ (Γ ++ ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params)
      (((E.get a.head).block.ctors s c).positiveFieldTele (a.subst (Subst.wkN _))
        (Expr.boundVars m (ι.ctors s c).nfields 0))) :
    let χ := ι.ctors s c
    let C := (E.get a.head).block.ctors s c
    let Ξ := C.ordinaryFieldTele a.levels a.params
    let Φ := C.positiveFieldTele (a.subst (Subst.wkN χ.nfields)) (Expr.boundVars m χ.nfields 0)
    let xs := fun i => eval E Δ (fs i) σ ρ
    let ys := fun i => eval E Δ (gs i) σ ρ
    Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs) ∧
    Related E Δ ((Γ ++ Ξ) ++ Φ)
      (Fin.append (Fin.append σ (fs.comp σ)) (gs.comp σ))
      (Fin.append (Fin.append σ ts) us)
      (Fin.append (Fin.append ρ xs) ys) := by
  intro χ C Ξ Φ xs ys
  have v := w.ordinaryFields hΞ hf ef
  have hposFds {p : Nat} (τ : Subst ζ ℓ m p) (as : Subst ζ ℓ χ.nfields p) (i : Fin χ.nposFields)
      (bs : Subst ζ ℓ i.val p) :
      (Φ.proj i).subst
        (Fin.append (Fin.append τ as) bs) = C.positiveFieldExpr (a.subst τ) as i := by
    simp [Φ, Ctor.positiveFieldTeleAux]
    exact congrArg (fun xs => C.positiveFieldExpr (a.subst τ) xs i) (funext (Fin.append_right τ as))
  refine ⟨v.right, hΦ.related ?_ ?_ (by simpa using v)⟩
  · have hv := w.comp (ψ := Fin.append (Fin.append Subst.id fs) gs)
      (hΦ.wf.appendCtxWF (hΞ.wf.appendCtxWF w.source))
      (Judgment.extendFamily (Judgment.extendFamily (Judgment.id w.source) fun i => by simpa using hf i)
        fun i => by
          rw [hposFds]
          simpa using hg i)
    simpa [Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)] using hv
  · exact SubstEq.extendFamily v.eq fun i => by
      rw [hposFds]
      exact eg i

theorem TeleJudgment.admissible {k : Nat} {Ξ : Ctx ζ ℓ m (m + k)}
    {ts : Subst ζ ℓ k n} {xs : Val ζ ℓ n k}
    (h : TeleJudgment E Δ Γ Ξ) (v : Admissible E Δ Γ σ ρ)
    (ht : ∀ i, let A := Ξ.proj i
      let τ := Fin.append σ (fun j : Fin i.val => ts (j.castLE i.isLt.le))
      let y := Fin.append ρ (fun j : Fin i.val => xs (j.castLE i.isLt.le))
      E[Δ] ⊢ ts i : A.subst τ ∧
        project E Δ (name E Δ (A.subst τ) (ts i)) (eval E Δ A τ y, xs i) = xs i) :
    Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs) := by
  induction Ξ using Tele.addInduction with
  | nil => simpa
  | snoc k Ξ A ih =>
    have .snoc h ⟨u, hA⟩ := h
    have ⟨ha, hx⟩ := ht (Fin.last k)
    have e (j : Fin k) (h : k ≤ k + 1) : j.castLE h = j.castSucc := rfl
    simp [e] at ha hx
    have w := ih h (ts := Fin.init ts) (xs := Fin.init xs)
      fun i => by simpa [Fin.init] using ht i.castSucc
    simpa [Subst.extend, ← Fin.append_snoc] using w.extend ⟨u, hA.eq⟩ ha hx

end Computation

section Record

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}
  {x : V ζ ℓ n} {t : Expr ζ ℓ n}

theorem record_components {B : IndArgs ζ ℓ n ι}
    (h : Projectible ι s c)
    (hl : (E.get B.head).block.level{B.levels}.rel)
    {is : Subst ζ ℓ (ι.nindices s) n} {ps : Val ζ ℓ n ι.nparams}
    {ds : (d : Fin (ι.nctors s)) → Fin (ι.ctors s d).nposFields → V ζ ℓ n}
    (hx : project E Δ t (inductiveCode E Δ B s is (fun _ => eval E Δ) ps ds, x) = x) :
    let a := indArgsName E Δ B
    let C := (E.get B.head).block.ctors s c
    let fs := fun (f : Fin (ι.ctors s c).nfields) => Expr.proj f.val t
    let ts := fun f => name E Δ (h.projType E a f t) (fs f)
    let us := fun j => name E Δ (h.projPositiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t)
    let y := (unpack x).components
    pack (.ctor a s c ts us (field y) (posField y)) = y ∧
    (∀ f, project E Δ (ts f) (eval E Δ (C.ordinary f).type{B.levels}
      (Fin.append a.params fun i : Fin f.val => fs (i.castLE f.isLt.le))
      (Fin.append ps fun i : Fin f.val => field y (i.castLE f.isLt.le)), field y f) = field y f) ∧
    ∀ j, project E Δ (us j) (apps (ds c j) fs (field y), posField y j) = posField y j := by
  intro a C fs ts us y
  let ys (i : Fin (ι.ctors s c).nfields) :=
    (unpack y).field i fun z => pack (.ne (.proj i.val z))
  let zs (j : Fin (ι.ctors s c).nposFields) :=
    (unpack y).posField j fun z => pack (.ne (.proj ((ι.ctors s c).nfields + j.val) z))
  let d (i : Fin (ι.ctors s c).nfields) : (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n :=
    .ofFun fun ws => eval E Δ (C.ordinary i).type{B.levels}
      (Fin.append a.params fun j => fs (j.castLE i.isLt.le)) (Fin.append ps ws)
  let vs := projectField (project E Δ) ts d ys
  let ws := fun j => project E Δ (us j) (apps (ds c j) fs vs, zs j)
  have eq : withFields s c (unpack x).major (pack (.ctor a s c ts us vs ws)) = x :=
    (project_record h hl is ps ds t x).symm.trans hx
  have hc : pack (.ctor a s c ts us vs ws) = y := by
    simpa using congrArg (fun v => (unpack v).components) eq
  have hf : vs = field y := funext fun i => by
    simpa using congrArg (fun v => field v i) hc
  have hg : ws = posField y := funext fun j => by
    simpa using congrArg (fun v => posField v j) hc
  have hctor : pack (.ctor a s c ts us (field y) (posField y)) = y := by
    rw [← hf, ← hg]
    exact hc
  have hv : projectField (project E Δ) ts d vs = vs :=
    projectField_idempotent (project E Δ) (project_idempotent E Δ) ts d ys
  rw [hf] at hv
  exact ⟨hctor, (projectField_eq_self_iff (project E Δ) ts d (field y)).mp hv, fun j => by
    have hj : project E Δ (us j) (apps (ds c j) fs (field y), zs j) = posField y j := by
      rw [← hf]
      exact congrFun hg j
    rw [← hj, project_idempotent]⟩

variable {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level ℓ}

theorem Block.fields (j : Block E Δ (E.get η).block)
    {ps qs : Fin ι.nparams → Expr ζ ℓ n} {xs : Val ζ ℓ n ι.nparams}
    {fs gs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {ys : Val ζ ℓ n (ι.ctors s c).nfields}
    (v : Related E Δ (E.get η).block.params{ls} ps qs xs)
    (hf : ∀ i, E[Δ] ⊢ fs i ≡ gs i : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps fs i)
    (hx : ∀ i, let C := (E.get η).block.ctors s c
      project E Δ (name E Δ (C.ordinaryFieldExpr ls ps fs i) (fs i))
        (eval E Δ (C.ordinary i).type{ls}
          (Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le))
          (Fin.append xs fun k : Fin i.val => ys (k.castLE i.isLt.le)), ys i) = ys i)
    (k : Nat) (hk : k ≤ (ι.ctors s c).nfields) :
    Related E Δ ((E.get η).block.params ++
        ((E.get η).block.ctors s c).ordinaryTeleAux k hk){ls}
      (Fin.append ps fun i : Fin k => fs (i.castLE hk))
      (Fin.append qs fun i : Fin k => gs (i.castLE hk))
      (Fin.append xs fun i : Fin k => ys (i.castLE hk)) := by
  induction k with
  | zero => simpa [Ctor.ordinaryTeleAux]
  | succ k ih =>
    let i : Fin (ι.ctors s c).nfields := ⟨k, hk⟩
    have ⟨_, _, _, _, _, _, ho⟩ := j
    have e := (ih i.isLt.le).extend (ho ls i).2 (hf i) (hx i)
    have a {α : Type} (f : Fin (ι.ctors s c).nfields → α) :
        (fun b : Fin (k + 1) => f (b.castLE hk)) =
          Fin.snoc (fun b : Fin k => f (b.castLE i.isLt.le)) (f i) := by
      funext b
      cases b using Fin.lastCases <;> simp [i]
      rfl
    rw [a fs, a gs, a ys, Fin.append_snoc, Fin.append_snoc, Fin.append_snoc]
    exact e

theorem Block.ordinary_arguments (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    {ps : Subst ζ ℓ ι.nparams n} {fs : Subst ζ ℓ (ι.ctors s c).nfields n}
    {xs : Val ζ ℓ n (ι.ctors s c).nfields}
    (w : Admissible E Δ Γ σ ρ)
    (hΞ : TeleJudgment E Δ Γ (((E.get b.head).block.ctors s c).ordinaryFieldTele b.levels b.params))
    (v : Related E Δ (E.get b.head).block.params{b.levels} ps (b.params.comp σ)
      (fun p => eval E Δ (b.params p) σ ρ))
    (hf : ∀ i, E[Δ] ⊢ fs i : ((E.get b.head).block.ctors s c).ordinaryFieldExpr b.levels ps fs i)
    (hx : ∀ i, let C := (E.get b.head).block.ctors s c
      project E Δ (name E Δ (C.ordinaryFieldExpr b.levels ps fs i) (fs i))
        (eval E Δ (C.ordinary i).type{b.levels}
          (Fin.append ps fun k : Fin i.val => fs (k.castLE i.isLt.le))
          (Fin.append (fun p => eval E Δ (b.params p) σ ρ)
            fun k : Fin i.val => xs (k.castLE i.isLt.le)), xs i) = xs i) :
    let C := (E.get b.head).block.ctors s c
    let Ξ := C.ordinaryFieldTele b.levels b.params
    let ts := fun i => name E Δ (C.ordinaryFieldExpr b.levels ps fs i) (fs i)
    Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs) ∧
    ∀ z, apps (eval E Δ (Ξ.lam z) σ ρ) ts xs = eval E Δ z (Fin.append σ ts) (Fin.append ρ xs) ∧
      apps (eval E Δ (Ξ.lam z) σ ρ) fs xs = eval E Δ z (Fin.append σ ts) (Fin.append ρ xs) := by
  intro C Ξ ts
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have hI := (hE.entryWF b.head).block
  have hp := ((E.get b.head).block.forall_paramSubst b.levels (Defeq E Δ)).mp v.eq
  have hstep (i : Fin (ι.ctors s c).nfields) :
      let A := Ξ.proj i
      let τ := Fin.append σ (fun j : Fin i.val => ts (j.castLE i.isLt.le))
      let y := Fin.append ρ (fun j : Fin i.val => xs (j.castLE i.isLt.le))
      E[Δ] ⊢ fs i ≡ ts i : A.subst τ ∧
      name E Δ (A.subst τ) (fs i) = ts i ∧ name E Δ (A.subst τ) (ts i) = ts i ∧
      project E Δ (ts i) (eval E Δ A τ y, xs i) = xs i := by
    have vi := j.fields v (fun i => eq_name (hf i)) hx i.val i.isLt.le
    have he := (ho b.levels i).2.agrees vi
    have ht := TypeEq.ofDefEq ((hI.ctors s c).ordinaryFieldExpr_congr hI.params i hp
      (fun f _ => eq_name (hf f)))
    have hA : Ξ.proj i =
        (C.ordinary i).type{b.levels}.subst (b.params.liftN i.val) :=
      C.ordinaryFieldTeleAux_proj b.levels b.params _ le_rfl i
    dsimp only
    rw [hA, Expr.subst_subst, Subst.liftN_comp_append, eval_liftN, ← he]
    exact ⟨ht.conv (eq_name (hf i)), (name_eq ht (hf i)).symm,
      (name_eq ht (eq_name (hf i))).symm, hx i⟩
  have hv := hΞ.admissible w fun i => by
    have ⟨ht, _, hn, hx⟩ := hstep i
    exact ⟨ht.right, hn.symm ▸ hx⟩
  exact ⟨hv, fun z => ⟨apps_lam Ξ z ts ts xs fun i => by
    have ⟨ht, _, hn, hx⟩ := hstep i
    exact ⟨ht.right, hn, hx⟩, apps_lam Ξ z fs ts xs fun i => by
    have ⟨ht, hn, _, hx⟩ := hstep i
    exact ⟨ht.left, hn, hx⟩⟩⟩

theorem eval_projPositiveType (h : Projectible ι s c) (maj : Expr ζ ℓ m)
    (j : Fin (ι.ctors s c).nposFields)
    (ih : ∀ i : Fin (ι.ctors s c).nfields, eval E Δ (.proj i.val maj) σ ρ = field x i) :
    eval E Δ (h.projPositiveType E b j maj) σ ρ =
      eval E Δ ((b.posField E s c j).type (b.subst (Subst.wkN _)))
        (Fin.append σ fun (f : Fin (ι.ctors s c).nfields) => .proj f.val (maj.subst σ))
        (Fin.append ρ (field x)) := by
  let fs := fun (f : Fin (ι.ctors s c).nfields) => Expr.proj f.val maj
  let τ := Fin.append Subst.id fs
  have he : ((b.posField E s c j).type (b.subst (Subst.wkN _))).subst τ =
      h.projPositiveType E b j maj := by
    rw [PosField.type_subst, IndArgs.subst_subst, Subst.wkN_comp_append, IndArgs.subst_id]
    simp [IndArgs.posField, Projectible.projPositiveType, Ctor.positiveFieldExpr,
      PosField.instantiatedType, τ, fs]
  rw [← he, eval_subst, Subst.append_comp, Subst.id_comp,
    Fin.append_comp Subst.id fs (fun e => eval E Δ e σ ρ)]
  simp [fs, ih, Subst.id, eval_eq E Δ (.var _), evaluate]
  rfl

end Record

section Projection

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {b : IndArgs ζ ℓ m ι}
  {x : V ζ ℓ n} {t : Expr ζ ℓ n}

theorem Projectible.name_major (h : Projectible ι s c)
    (w : Admissible E Δ Γ σ ρ)
    {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices) :
    E[Δ] ⊢ maj.subst σ ≡ name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ) :
      (b.subst σ).ind s h.indices := by
  have ht := eq_name (w.refl.sub hm)
  simpa using ht

theorem projection_names (hE : EnvWF E)
    (h : Projectible ι s c)
    (w : Admissible E Δ Γ σ ρ)
    {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices) :
    let t := name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)
    let a := indArgsName E Δ (b.subst σ)
    (∀ f, name E Δ ((h.projType E b f maj).subst σ) ((Expr.proj f.val maj).subst σ) =
      name E Δ (h.projType E a f t) (.proj f.val t)) ∧
    ∀ j, name E Δ ((h.projPositiveType E b j maj).subst σ)
      ((Expr.proj ((ι.ctors s c).nfields + j.val) maj).subst σ) =
      name E Δ (h.projPositiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t) := by
  intro t a
  let B := b.subst σ
  have hn := h.name_major w hm
  have ⟨_, hT⟩ := hn.regular
  have ⟨hp, ha, _⟩ := hT.ind_typed hE w.target
  have e := eq_indArgsName (a₁ := B) hE w.target hp ha
  exact ⟨fun f => by
    rw [h.projType_subst, Expr.subst]
    exact name_eq (.ofDefEq (h.projection_spec hE f e hn)) (h.projTerm_congr hE f e hn), fun i => by
    rw [h.projPositiveType_subst, Expr.subst]
    exact name_eq (.ofDefEq (h.positive_projection_spec hE (.id w.target) i e hn))
      (h.projPositive_congr hE (.id w.target) i e hn)⟩

theorem projectionValue_of_components {a : IndArgs ζ ℓ n ι} {ts us xs ys}
    (h : pack (.ctor a s c ts us xs ys) = (unpack x).components) (f : (ι.ctors s c).Field) :
    projectionValue f.index x = Sum.elim xs ys f := by
  rw [projectionValue, ← h, unpack_pack, Layer.projection_ctor]

open Metalean renaming posField → positiveField in
theorem Block.projection_arguments {maj : Expr ζ ℓ m}
    (hE : EnvWF E) (j : Block E Δ (E.get b.head).block)
    (h : Projectible ι s c)
    (hl : (E.get b.head).block.level{b.levels}.rel)
    (w : Admissible E Δ Γ σ ρ)
    (hargs : IndArgsJudgment E Δ Γ b b)
    (ht : E[Δ] ⊢ maj.subst σ ≡ t : (b.subst σ).ind s h.indices)
    (hx : project E Δ t (eval E Δ (b.ind s h.indices) σ ρ, x) = x) :
    let B := b.subst σ
    let a := indArgsName E Δ B
    let ts := fun f => name E Δ (h.projType E a f t) (.proj f.val t)
    let us := fun j => name E Δ (h.projPositiveType E a j t) (.proj ((ι.ctors s c).nfields + j.val) t)
    let y := (unpack x).components
    pack (.ctor a s c ts us (field y) (positiveField y)) = y ∧
    (∀ f, (∀ i < f, eval E Δ (.proj i.val maj) σ ρ = field y i) →
      project E Δ (ts f) (eval E Δ (h.projType E b f maj) σ ρ, field y f) = field y f) ∧
    ∀ j, (∀ i : Fin (ι.ctors s c).nfields, eval E Δ (.proj i.val maj) σ ρ = field y i) →
      project E Δ (us j) (eval E Δ (h.projPositiveType E b j maj) σ ρ,
        positiveField y j) = positiveField y j := by
  intro B a ts us y
  let fs := fun (f : Fin (ι.ctors s c).nfields) => Expr.proj f.val (maj.subst σ)
  let C := (E.get b.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele b.levels b.params
  let qs := fun (i : Fin (ι.ctors s c).nfields) => Expr.proj i.val t
  let A := fun i => (b.posField E s c i).type (b.subst (Subst.wkN _))
  have ⟨_, hT⟩ := ht.regular
  have ⟨hp', ha', _⟩ := hT.ind_typed hE w.target
  have e := eq_indArgsName (a₁ := B) hE w.target hp' ha'
  have ef f := h.projTerm_congr hE f e ht
  have et f := TypeEq.ofDefEq (h.projection_spec hE f e ht)
  have eq f : E[Δ] ⊢ qs f ≡ fs f : C.ordinaryFieldExpr b.levels a.params qs f :=
    (et f).conv (ef f).symm
  have ⟨jp, _, _, _, _, _, jo⟩ := j
  have wp := w.comp (Context.wf (jp b.levels))
    (((E.get b.head).block.forall_paramSubst _ (Judgment E Δ Γ)).mpr hargs.params)
  have v := (Context.related (jp b.levels) wp (paramSubstEq e.params)).symm
  have ⟨hΞ, _⟩ := j.fieldTele hE w.source hargs s c
  rw [IndArgs.ind, eval_eq, evaluate] at hx
  have ⟨ex, q, r⟩ := record_components (B := B) h hl hx
  have ⟨vt, ho⟩ := j.ordinary_arguments (fs := qs)
    hE w hΞ v (fun i => (eq i).left) q
  have ed f : E[Δ] ⊢ fs f ≡ ts f : C.ordinaryFieldExpr B.levels B.params fs f :=
    (ef f).trans ((et f).symm.conv (eq_name (eq f).left))
  have ew : E[Δ] ⊢ Fin.append σ fs ≡ Fin.append σ ts ⊣ Γ ++ Ξ :=
    SubstEq.extendFamily w.typed fun i => by simpa [Ξ] using! ed i
  have vt' := hΞ.related vt (ew.symm (hΞ.wf.appendCtxWF w.source)) (by simpa using w.refl)
  have hz i : project E Δ (us i) (eval E Δ (A i) (Fin.append σ ts) (Fin.append ρ (field y)),
      positiveField y i) = positiveField y i :=
    (congrArg (fun v => project E Δ (us i) (v, positiveField y i))
      (ho (A i)).2.symm).trans (r i)
  constructor
  · exact ex
  constructor
  · intro f ih
    have d := (jo b.levels f).2.agrees (j.fields v eq q f.val f.isLt.le)
    rw [Projectible.projType, Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst, Subst.append_comp]
    simp only [funext (Subst.comp.eq_def _ σ), Fin.append_comp _ _ (fun e => eval E Δ e σ ρ),
      fun k : Fin f.val => ih (k.castLE f.isLt.le) k.isLt, Expr.subst]
    exact (congrArg (fun v => project E Δ (ts f) (v, field y f)) d.symm).trans (q f)
  · intro i ih
    rw [eval_projPositiveType h maj i ih,
      ← (j.posField hE w.source hargs c i).agrees vt']
    exact hz i

end Projection

section ErasedProjections

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

private theorem erasedProjection {A maj : Expr ζ ℓ m} {idx : Nat}
    (ht : Judgment E Δ Γ A A .prop) (hp : E[Γ] ⊢ .proj idx maj : A)
    (hm : ∀ {σ ρ}, Admissible E Δ Γ σ ρ → eval E Δ maj σ ρ = ⊥) :
    Judgment E Δ Γ (.proj idx maj) (.proj idx maj) A := by
  refine ⟨hp, fun w => by simp [eval_proj, hm w.left, hm w.right], ?_⟩
  intro σ ρ w
  have e := ht.fixed w
  rw [eval_eq E Δ .prop, evaluate, project_unfold] at e
  have hd : decodeProp E (eval E Δ A σ ρ) = eval E Δ A σ ρ := by simpa [next, reflect] using e
  have hk := project_decodeProp E Δ (name E Δ (A.subst σ) ((.proj idx maj : Expr ζ ℓ m).subst σ))
    (eval E Δ A σ ρ) ⊥
  simpa [hd, eval_proj, hm w] using hk

theorem Block.erasedProjections {a : IndArgs ζ ℓ m ι} {maj : Expr ζ ℓ m}
    (hE : EnvWF E) (j : Block E Δ (E.get a.head).block) (hΓ : E[Γ] ⊢ ok)
    (h : Projectible ι s c) (hz : (E.get a.head).block.level{a.levels} = .zero)
    (hargs : IndArgsJudgment E Δ Γ a a)
    (hm : Judgment E Δ Γ maj maj (a.ind s h.indices))
    (f : (ι.ctors s c).Field) :
    Judgment E Δ Γ (.proj f.index maj) (.proj f.index maj) (h.projectionType E a f maj) := by
  have hm₀ {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} (w : Admissible E Δ Γ σ ρ) :
      eval E Δ maj σ ρ = ⊥ := by
    have hd := hm.fixed w
    rw [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate, project_unfold, next,
      inductiveCode, unpack_pack, reflect] at hd
    have hl : ¬ (E.get (indArgsName E Δ (a.subst σ)).head).block.level{
        (indArgsName E Δ (a.subst σ)).levels}.rel := by
      simp [indArgsName, hz]
    rwa [ite_eq_right hl, eq_comm] at hd
  have hI := (hE.entryWF a.head).block
  have ⟨_, _, _, _, _, _, ho⟩ := j
  have hf (i : Fin (ι.ctors s c).nfields) :
      Judgment E Δ Γ (.proj i.val maj) (.proj i.val maj) (h.projType E a i maj) := by
    induction i using Fin.strong_induction_on with
    | ind i ih =>
      have ⟨hΘ, q⟩ := ho a.levels i
      have ht := q.substitution (Context.wf hΘ) (Ctor.forall_ordinarySubst i.isLt.le hargs.params
        (fun k => ih (k.castLE i.isLt.le) k.isLt))
      rw [inst_eq_zero_of_le (hI.projection_field_level h i) a.levels hz] at ht
      exact erasedProjection ht (h.projTerm_congr hE i hargs.eq hm.eq) hm₀
  cases f with
  | inl i => exact hf i
  | inr i =>
    have ht := j.positiveFieldExpr hE hΓ hargs hf i
    rw [inst_eq_zero_of_le (hI.projection_positive_level h i) a.levels hz] at ht
    exact erasedProjection ht (h.projPositive_congr hE (.id hΓ) i hargs.eq hm.eq) hm₀

end ErasedProjections

section Lifting

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k p : Nat} {Δ : Ctx ζ ℓ 0 n} {r : Evaluation ζ ℓ n}
  {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {a b : Expr ζ ℓ m} {u v : Level ℓ}

theorem Approximates.pi {t₁ t₂ : Expr ζ ℓ m} {b₁ b₂ : Lifting ζ ℓ (m + 1)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ) (hΓ : E[Γ] ⊢ ok)
    (ht : Judgment E Δ Γ t₁ t₂ (.sort u))
    (hB : Judgment E Δ (Γ.snoc t₁) b₁.type b₁.type (.sort v))
    (hb : Approximates E Δ r ((Γ.snoc t₁).snoc b₁.type) b₁.value b₂.value) :
    Approximates E Δ r (Γ.snoc (.forallE t₁ b₁.type))
      (Lifting.pi t₁ u b₁).value (Lifting.pi t₂ u b₂).value := by
  let T : Expr ζ ℓ m := .forallE t₁ b₁.type
  let A := t₁.wk
  let B := b₁.type.subst Subst.wk.lift
  let Ω := Γ.snoc T
  let Ξ := Ω.snoc A
  let x : Expr ζ ℓ (m + 1) := .var (Fin.last m)
  let y : Expr ζ ℓ (m + 2) := .var (Fin.last (m + 1))
  let ψ := Subst.wk.lift.extend (x.applyBound 1)
  have hforall {k : Nat} (t : Expr ζ ℓ k) (C : Expr ζ ℓ (k + 1)) :
      (Expr.forallE t C).wk = .forallE t.wk (C.subst Subst.wk.lift) := by
    rw [← Expr.subst_wk (.forallE t C), Expr.subst, Expr.subst_wk]
  have hlift {k : Nat} {Γ₀ : Ctx ζ ℓ 0 k} (hΓ₀ : E[Γ₀] ⊢ ok) (s t : Expr ζ ℓ k)
      (ht : E[Γ₀] ⊢ t : .sort u) (i : Var (k + 1)) :
      Judgment E Δ ((Γ₀.snoc s).snoc t.wk) (Subst.wk.lift i) (Subst.wk.lift i)
        (((Γ₀.snoc t).get i).subst Subst.wk.lift) := by
    have ht' : TeleWF E (fun _ => True) Γ₀ (.snoc .nil t) := .snoc .nil ⟨u, trivial, ht⟩
    simpa [Ctx.substN, Subst.liftN, ← Expr.subst_wk] using!
      Judgment.liftN ht' (Judgment.var_wkN hΓ₀ (.snoc .nil s)) i
  have hΓt : E[Γ.snoc t₁] ⊢ ok := .snoc hΓ ⟨_, ht.eq.left⟩
  have hΩ : E[Ω] ⊢ ok := .snoc hΓ ⟨_, .forallEDF ht.eq.left hB.eq hB.eq⟩
  have ht' : Judgment E Δ Ω A t₂.wk (.sort u) := ht.wkN (Ξ := .snoc .nil T)
  have hΞ : E[Ξ] ⊢ ok := .snoc hΩ ⟨_, ht'.eq.left⟩
  have hB' : Judgment E Δ Ξ B B (.sort v) :=
    hB.substitution hΓt (hlift hΓ T t₁ ht.eq.left)
  have hB'' : Judgment E Δ (Ξ.snoc A.wk) (B.subst Subst.wk.lift) (B.subst Subst.wk.lift) (.sort v) :=
    hB'.substitution hΞ (hlift hΩ A A ht'.eq.left)
  have hx : Judgment E Δ Ω x x (.forallE A B) := by
    simpa [Ω, T, A, B, x, hforall] using! Judgment.id (Δ := Δ) hΩ (Fin.last m)
  have hx' : Judgment E Δ Ξ x.wk x.wk (.forallE A.wk (B.subst Subst.wk.lift)) := by
    rw [← hforall]
    exact hx.wkN (Ξ := .snoc .nil A)
  have hy : Judgment E Δ Ξ y y A.wk := by
    simpa [Ξ, y] using! Judgment.id (Δ := Δ) hΞ (Fin.last (m + 1))
  have hi : (B.subst Subst.wk.lift).inst y = B := by
    rw [← Subst.wkFrom_eq_lift_wk, ← Expr.wkFrom_eq_subst]
    exact Expr.inst_wkFrom_last B
  have hz : Judgment E Δ Ξ (x.applyBound 1) (x.applyBound 1) B := by
    rw [← hi]
    exact Judgment.application (ht'.left.wkN (Ξ := .snoc .nil A)) hB'' hx' hy
      (hi.symm ▸ hB'.eq)
  have hψ (i : Var (m + 2)) : Judgment E Δ Ξ (ψ i) (ψ i)
      ((((Γ.snoc t₁).snoc b₁.type).get i).subst ψ) := by
    cases i using Fin.lastCases with
    | last => simpa [ψ, B, Expr.wk_subst_extend] using hz
    | cast i => simpa [ψ, Ξ, Ω, A, Expr.wk_subst_extend] using hlift hΓ T t₁ ht.eq.left i
  exact Approximates.lambda hr he ht' (hb.substitution_eq (.snoc hΓt ⟨_, hB.eq⟩) hψ)

theorem Approximates.input {Ξ : Ctx ζ ℓ m (m + k)} {xs₁ xs₂ : Subst ζ ℓ k m}
    {A : Expr ζ ℓ (m + k)} {b₁ b₂ : Expr ζ ℓ (m + k + 1)}
    (hΓ : E[Γ] ⊢ ok) (hΞ : TeleJudgment E Δ Γ Ξ)
    (hA : Judgment E Δ (Γ ++ Ξ) A A (.sort u))
    (hb : Approximates E Δ r ((Γ ++ Ξ).snoc A) b₁ b₂)
    (hx : ∀ i, Judgment E Δ Γ (xs₁ i) (xs₂ i)
      ((Ξ.proj i).subst
        (Fin.append Subst.id fun q : Fin i.val => xs₁ (q.castLE i.isLt.le)))) :
    Approximates E Δ r (Γ.snoc (A.subst (Fin.append Subst.id xs₁)))
      (b₁.subst (Subst.lift (Fin.append Subst.id xs₁)))
      (b₂.subst (Subst.lift (Fin.append Subst.id xs₂))) := by
  let ψ₁ := Subst.lift (Fin.append Subst.id xs₁)
  let ψ₂ := Subst.lift (Fin.append Subst.id xs₂)
  let B := A.subst (Fin.append Subst.id xs₁)
  have j (i) : Judgment E Δ (Γ.snoc B) (ψ₁ i) (ψ₂ i) ((((Γ ++ Ξ).snoc A).get i).subst ψ₁) :=
    Judgment.liftN (.snoc .nil ⟨_, trivial, hA.eq⟩) (Judgment.extendFamily (Judgment.id hΓ) hx) i
  have h : TeleJudgment E Δ Γ (Ξ.snoc A) := .snoc hΞ ⟨_, hA⟩
  apply hb.substitution_tele hΓ h j
  intro σ τ ρ w
  simpa [ψ₁, ψ₂, Subst.lift_append, Subst.wk, eval_eq E Δ (.var _),
    evaluate, Fin.init] using! w.wk_comp

end Lifting

section Recursive

open Inductive OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

/--
The eliminators share their block and universe levels and have definitionally equal
arguments, predicates, sections, motives, methods and choices.
-/
structure EliminatorEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 m) (F₁ F₂ : Eliminator ζ ℓ m ι) : Prop where
  head : F₁.args.head = F₂.args.head
  levels : F₁.args.levels = F₂.args.levels
  params : ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
    (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p
  liftings : ∀ i, LiftingEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
    ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i)
  level : F₁.level = F₂.level
  motives : ∀ s, E[Γ] ⊢ F₁.motive s ≡ F₂.motive s : F₁.motiveType s E
  minors : ∀ s c, E[Γ] ⊢ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c
  choices : ∀ s c j, ChoiceEq E
    (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
    (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
    (F₁.args.posField E s c j) (F₂.args.posField E s c j)
    (F₁.choices s c j) (F₂.choices s c j)

theorem EliminatorEq.recr (h : EliminatorEq E Γ F₁ F₂)
    (hr : (E.get F₁.args.head).block.RecAllowed E F₁.level) :
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : F₁.args.ind s is₁ →
    E[Γ] ⊢ F₁.apply s is₁ maj₁ ≡ F₂.apply s is₂ maj₂ :
      motiveResult (F₁.motive s) is₁ maj₁ :=
  .recr ⟨h.head, h.levels, h.params, fun i => (h.liftings i).type⟩ (funext fun i => (h.liftings i).level)
    (fun i => (h.liftings i).predicate) (fun i => (h.liftings i).value)
    h.level hr h.motives h.minors h.choices

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hF : EliminatorEq E Γ F₁ F₂)

include hE hΓ hF

theorem canonical_eq :
    canonical E Γ F₁ = canonical E Γ F₂ := by
  have ⟨hη, hl, hp, hh, hu, hm, hc, hq⟩ := hF
  have hB := (hE.entryWF F₁.args.head).block
  have hargs : IndArgsEq E Γ F₁.args F₂.args := ⟨hη, hl, hp, fun i => (hh i).type⟩
  have hv : F₁.predLevels = F₂.predLevels := funext fun i => (hh i).level
  have eargs := indArgsName_eq hE hΓ hargs
  have hσ i := hB.inputTele_congr i (.id hΓ) (paramSubstEq hp)
  have hΘ i := (hσ i).1.snoc_congr_id (hσ i).2 (hargs.inputs i)
  have eP (i : Fin ι.nnestables) : (canonical E Γ F₁).predicates i = (canonical E Γ F₂).predicates i := by
    have ⟨e₁, e₂⟩ := hΘ i
    have hp' := name_eq_of_id e₁ e₂ (.ofDefEq .sortDF) (hh i).predicate
    simpa [canonical, inputLifting, ← hη, ← hl, ← hv] using hp'
  have eh (i : Fin ι.nnestables) : (canonical E Γ F₁).sections i = (canonical E Γ F₂).sections i := by
    have ⟨e₁, e₂⟩ := hΘ i
    have hh' := name_eq_of_id e₁ e₂ (.ofDefEq (hh i).predicate) (hh i).value
    simpa [canonical, inputLifting, ← hη, ← hl] using hh'
  have em (s : Fin ι.nsorts) : (canonical E Γ F₁).motive s = (canonical E Γ F₂).motive s :=
    name_eq (Inductive.motiveType_congr hB hu hargs) (hm s)
  have ec (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
      (canonical E Γ F₁).minor s c = (canonical E Γ F₂).minor s c :=
    name_eq (Eliminator.caseFnType_congr hE hΓ s c hη hl hp
      (fun i => (hh i).toPredicateEq) hu hm (hq s c)) (hc s c)
  have eqs := Eliminator.choices_induction hE
    (fun {_} Γ₁ Γ₂ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ =>
      choiceName E Γ₁ F₁ fd₁ q₁ = choiceName E Γ₂ F₂ fd₂ q₂)
    rfl rfl rfl (fun ih => by simp [choiceName, ih])
    (fun e₁ e₂ he _ htm hm htc hc hq => by
      simp only [choiceName]
      exact congr(FieldElim.nested
        (BlockElim.mk _ $(funext fun s => name_eq_of_id e₁ e₂ (htm s) (hm s))
          $(funext₂ fun s c => name_eq_of_id e₁ e₂ (htc s c) (hc s c)) $(funext₃ hq))
        $(funext he))) hΓ hη hl hp (fun i => (hh i).toPredicateEq) hu hm hq
  exact congr(Eliminator.mk $eargs $hv $(funext eP) $(funext eh) $hu $(funext em)
    $(funext₂ ec) $(funext₃ eqs))

theorem canonical_subst_eq {σ τ : Subst ζ ℓ m n}
    (hΔ : E[Δ] ⊢ ok) (w : E[Δ] ⊢ σ ≡ τ ⊣ Γ) :
    canonical E Δ (F₁.subst σ) = canonical E Δ (F₂.subst τ) := by
  have ⟨hη, hl, hp, hh, hu, hm, hc, hq⟩ := hF
  have hB := (hE.entryWF F₁.args.head).block
  have hΘ i := hB.inputTele i (fun p => (hp p).left)
  have hΓ' i := (hΘ i).appendCtxWF hΓ
  have w' i := w.liftN (hΘ i)
  refine canonical_eq hE hΔ ⟨hη, hl, fun p => ?_, fun i => ?_, hu,
    fun s => ?_, fun s c => ?_, fun s c j => ?_⟩
  · have h := (hp p).substitution_congr (.ofEq hΓ w)
    rw [Inductive.paramType_subst] at h
    exact h
  · have h := LiftingEq.substitution_congr (hΓ' i) (hh i) (w' i)
    rw [Inductive.inputTele_subst] at h
    exact h
  · have h := (hm s).substitution_congr (.ofEq hΓ w)
    rw [Eliminator.motiveType_subst] at h
    exact h
  · have h := (hc s c).substitution_congr (.ofEq hΓ w)
    rw [Eliminator.caseFnType_subst] at h
    exact h
  · exact (FieldElim.Rel.choices_substitution (R := fun {_} => Defeq E)
      (fun Γ Δ σ τ => E[Δ] ⊢ σ ≡ τ ⊣ Γ) SubstEq.liftN
      (fun hΓ hσ ht => ht.substitution_congr (.ofEq hΓ hσ)) hE hΓ w
      (fun p => (hp p).left) (fun s c j => (hq s c j).rel) s c j).choiceEq id

theorem Approximates.recr_step
    (hr : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      (E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i)
    (hx : E[Γ] ⊢ maj₁ ≡ maj₂ : F₁.args.ind s is₁)
    (hd : Approximates E Δ r Γ (motiveResult (F₁.motive s) is₁ maj₁)
      (motiveResult (F₂.motive s) is₂ maj₂))
    (hcase : ∀ c, Approximates E Δ r Γ (caseBody E F₁ s c) (caseBody E F₂ s c))
    (hmajor : Approximates E Δ r Γ maj₁ maj₂) :
    Approximates E Δ (evalStep E Δ r) Γ (F₁.apply s is₁ maj₁) (F₂.apply s is₂ maj₂) := by
  have hrec := hF.recr hr hi hx
  have hres := motiveResult_congr (F := F₁) (hF.motives s) hi hx
  have hind := Defeq.indDF (a₁ := F₁.args) (a₂ := F₂.args) hF.head hF.levels hF.params
    (fun i => (hF.liftings i).type) hi
  have hrecursor {ξ₁ ξ₂ : Subst ζ ℓ m n} {ν : Val ζ ℓ n m} (w : Related E Δ Γ ξ₁ ξ₂ ν)
      (cs : Fin (ι.nctors s) → V ζ ℓ n) (d x : V ζ ℓ n) :
      recursor E Δ s cs (F₁.subst ξ₁) (is₁.comp ξ₁) (maj₁.subst ξ₁) d x =
        recursor E Δ s cs (F₂.subst ξ₂) (is₂.comp ξ₂) (maj₂.subst ξ₂) d x := by
    have hcanon := canonical_subst_eq hE hΓ hF w.left.target w.eq
    have hnm := name_eq (w.type hres) (w.sub hrec)
    have hnx := name_eq (w.type hind) (w.sub hx)
    have hni : indexNames E Δ (F₁.subst ξ₁).args s (is₁.comp ξ₁) =
        indexNames E Δ (F₂.subst ξ₂).args s (is₂.comp ξ₂) := by
      apply indexNames_eq (a₁ := (F₁.subst ξ₁).args) (a₂ := (F₂.subst ξ₂).args) hE hF.head hF.levels
      · intro p
        simpa using! w.sub (hF.params p)
      · intro i
        simpa using! w.sub (hi i)
    simp only [Eliminator.apply_subst, Inductive.motiveResult_subst] at hnm
    simp only [IndArgs.ind_subst] at hnx
    exact congr(project E Δ $hnm (d, eliminate E Δ s cs $hcanon $hni $hnx x))
  have hmono (G : Eliminator ζ ℓ n ι) (is : Subst ζ ℓ (ι.nindices s) n) (a : Expr ζ ℓ n)
      {cs₁ cs₂ : Fin (ι.nctors s) → V ζ ℓ n} {d₁ d₂ x₁ x₂ : V ζ ℓ n}
      (hc : cs₁ ≤ cs₂) (hd : d₁ ≤ d₂) (hx : x₁ ≤ x₂) :
      recursor E Δ s cs₁ G is a d₁ x₁ ≤ recursor E Δ s cs₂ G is a d₂ x₂ := by
    have h₁ : ωScottContinuous fun cs => recursor E Δ s cs G is a := by fun_prop
    have h₂ : ωScottContinuous (recursor E Δ s cs₂ G is a) := by fun_prop
    have h₃ : ωScottContinuous (recursor E Δ s cs₂ G is a d₂) := by fun_prop
    exact (h₁.monotone hc d₁ x₁).trans ((h₂.monotone hd x₁).trans (h₃.monotone hx))
  constructor
  intro k ψ σ ρ τ xs w
  have hstep (G : Eliminator ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) (a : Expr ζ ℓ m) :
      evalStep E Δ r k ((G.apply s is a).subst ψ) σ ρ =
        recursor E Δ s (fun c => r k ((caseBody E G s c).subst ψ) σ ρ)
          (G.subst (ψ.comp σ)) (is.comp (ψ.comp σ)) (a.subst (ψ.comp σ))
          (r k ((motiveResult (G.motive s) is a).subst ψ) σ ρ) (r k (a.subst ψ) σ ρ) := by
    simp only [caseBody_subst, ← Eliminator.subst_subst, ← Subst.comp_assoc,
      ← Expr.subst_subst, motiveResult_subst]
    rfl
  have hev (G : Eliminator ζ ℓ m ι) (is : Subst ζ ℓ (ι.nindices s) m) (a : Expr ζ ℓ m) :
      eval E Δ (G.apply s is a) τ xs =
        recursor E Δ s (fun c => eval E Δ (caseBody E G s c) τ xs)
          (G.subst τ) (is.comp τ) (a.subst τ)
          (eval E Δ (motiveResult (G.motive s) is a) τ xs) (eval E Δ a τ xs) :=
    eval_eq E Δ (G.apply s is a) τ xs
  rw [hstep, hstep, hev, hev]
  rw [hrecursor w, ← hrecursor w.symm]
  have hd' := hd.le ψ σ ρ w
  have hx' := hmajor.le ψ σ ρ w
  exact ⟨hmono _ _ _ (fun c => ((hcase c).le ψ σ ρ w).1) hd'.1 hx'.1,
    hmono _ _ _ (fun c => ((hcase c).le ψ σ ρ w).2) hd'.2 hx'.2⟩

end Recursive

section Elimination

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

/--
The elimination data agree in the domain model, with the sections compared by
approximation at `r` as well as by definitional equality.
-/
structure EliminatorJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n)
    (Γ : Ctx ζ ℓ 0 m) (F₁ F₂ : Eliminator ζ ℓ m ι) : Prop
    extends args : IndArgsJudgment E Δ Γ F₁.args F₂.args where
  predLevels : F₁.predLevels = F₂.predLevels
  predicates : ∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
    (F₁.args.inputs i)] ⊢ F₁.predicates i ≡ F₂.predicates i : .sort (F₁.predLevels i)
  sections : ∀ i, E[(Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
    (F₁.args.inputs i)] ⊢ F₁.sections i ≡ F₂.sections i : F₁.predicates i
  approx : ∀ i, Approximates E Δ r
    ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc (F₁.args.inputs i))
    (F₁.sections i) (F₂.sections i)
  level : F₁.level = F₂.level
  allowed : (E.get F₁.args.head).block.RecAllowed E F₁.level
  motives : ∀ s, Judgment E Δ Γ (F₁.motive s) (F₂.motive s) (F₁.motiveType s E)
  minors : ∀ s c, Judgment E Δ Γ (F₁.minor s c) (F₂.minor s c) (F₁.caseFnType E s c)
  choices : ∀ s c j, FieldElim.Rel E (fun {_} => Judgment E Δ)
    (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
    (F₁.subst (Subst.wkN _)) (F₂.subst (Subst.wkN _))
    (F₁.args.posField E s c j) (F₂.args.posField E s c j)
    (F₁.choices s c j) (F₂.choices s c j)

theorem EliminatorJudgment.mono {r' : Evaluation ζ ℓ n}
    (h : EliminatorJudgment E Δ r Γ F₁ F₂) (hr : r' ≤ r) :
    EliminatorJudgment E Δ r' Γ F₁ F₂ :=
  { h with approx := fun i => (h.approx i).mono hr }

theorem EliminatorJudgment.liftings (h : EliminatorJudgment E Δ r Γ F₁ F₂) (i : Fin ι.nnestables) :
    LiftingEq E (Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
      ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels} (inputLifting F₁ i) (inputLifting F₂ i) :=
  ⟨⟨(h.inputs i).eq, congrFun h.predLevels i, h.predicates i⟩, h.sections i⟩

theorem EliminatorJudgment.eq (h : EliminatorJudgment E Δ r Γ F₁ F₂) : EliminatorEq E Γ F₁ F₂ :=
  ⟨h.head, h.levels, fun p => (h.params p).eq, h.liftings, h.level,
    fun s => (h.motives s).eq, fun s c => (h.minors s c).eq,
    fun s c j => (h.choices s c j).choiceEq Judgment.eq⟩

theorem EliminatorJudgment.wkN {k : Nat} (h : EliminatorJudgment E Δ r Γ F₁ F₂)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (Ξ : Ctx ζ ℓ m (m + k)) :
    EliminatorJudgment E Δ r (Γ ++ Ξ) (F₁.subst (Subst.wkN k)) (F₂.subst (Subst.wkN k)) :=
  have hp p := (h.params p).eq.left
  have hP := PredicateEq.inputs_wkN (Θ := Ξ) fun i => (h.liftings i).toPredicateEq
  ⟨h.args.wkN hE hΓ Ξ,
    h.predLevels, fun i => (hP i).predicate, Defeq.sections_wkN h.sections,
    fun i => by
      have hΦ := (hE.entryWF F₁.args.head).block.inputTele i hp
      have hw := hΦ.snoc (A := F₁.args.inputs i) ⟨_, trivial, (h.inputs i).eq.left⟩
      simpa [Ctx.substN, Subst.liftN] using
        (h.approx i).wkN_liftN (p := ι.arity i + 1) hΓ hw Ξ,
    h.level, h.allowed,
    fun s => by
      have j := (h.motives s).wkN (Ξ := Ξ)
      rw [Eliminator.motiveType_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst] at j
      exact j,
    fun s c => by
      have j := (h.minors s c).wkN (Ξ := Ξ)
      rw [Eliminator.caseFnType_wkN, Expr.wkN_eq_subst, Expr.wkN_eq_subst] at j
      exact j,
    FieldElim.Rel.choices_substitution (R := fun {_} => Judgment E Δ)
      (fun Γ Θ σ τ => σ = τ ∧ ∀ i, Judgment E Δ Θ (σ i) (σ i) ((Γ.get i).subst σ))
      (fun hΞ ⟨e, h⟩ => ⟨congrArg (Subst.liftN · _) e, Judgment.liftN hΞ h⟩)
      (fun hΓ ⟨e, h⟩ ht => e ▸ ht.substitution hΓ h)
      hE hΓ ⟨rfl, Judgment.var_wkN hΓ Ξ⟩ hp h.choices⟩

/--
Related elimination data, indices and scrutinees give recursor applications that
approximate one another at `r`.
-/
def PreservesElimination (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n) : Prop :=
  ∀ {m : Nat} {Γ : Ctx ζ ℓ 0 m} {ι : IndSig} {s : Fin ι.nsorts}
    {F₁ F₂ : Eliminator ζ ℓ m ι}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m},
  E[Γ] ⊢ ok →
  Block E Δ (E.get F₁.args.head).block →
  EliminatorJudgment E Δ r Γ F₁ F₂ →
  (∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
    ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i)) →
  Judgment E Δ Γ maj₁ maj₂ (F₁.args.ind s is₁) →
  Approximates E Δ r Γ (F₁.apply s is₁ maj₁) (F₂.apply s is₂ maj₂)

theorem PreservesElimination.ofEliminator (h : PreservesElimination E Δ r)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i)) :
    LiftingEq E Γ (E.get F₁.args.head).block.level{F₁.args.levels}
        (.ofEliminator F₁ s is₁) (.ofEliminator F₂ s is₂) ∧
      Approximates E Δ r (Γ.snoc (F₁.args.ind s is₁))
        (Lifting.ofEliminator F₁ s is₁).value (Lifting.ofEliminator F₂ s is₂).value := by
  have he := (LiftingEq.ofEliminator F₁ F₂ hF.level hF.args.eq (hF.motives s).eq
    (fun i => (hi i).eq)).2 hF.liftings hF.allowed hF.eq.motives hF.eq.minors hF.eq.choices
  let t := F₁.args.ind s is₁
  let Θ : Ctx ζ ℓ m (m + 1) := .snoc .nil t
  let G₁ := F₁.subst Subst.wk
  have hΓ' : E[Γ.snoc t] ⊢ ok := .snoc hΓ ⟨_, he.type.left⟩
  have hi' i : Judgment E Δ (Γ.snoc t) (is₁ i).wk (is₂ i).wk
      ((E.get G₁.args.head).block.indexType G₁.args.levels s G₁.args.params (fun i => (is₁ i).wk) i) := by
    have hj := (hi i).wkN (Ξ := Θ)
    simp only [Expr.wkN_eq_subst, Inductive.indexType_subst] at hj
    simp only [← Expr.subst_wk]
    exact hj
  have hx : Judgment E Δ (Γ.snoc t) (.var (Fin.last m)) (.var (Fin.last m))
      (G₁.args.ind s (fun i => (is₁ i).wk)) := by
    have hj := Judgment.id (Δ := Δ) hΓ' (Fin.last m)
    rw [Expr.subst_id, Ctx.get_last, ← Expr.subst_wk, IndArgs.ind_subst] at hj
    simpa [t, G₁, ← Expr.subst_wk] using! hj
  exact ⟨he, h hΓ' j (hF.wkN hE hΓ Θ) hi' hx⟩

end Elimination

section Interpret

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

private theorem Judgment.const_lifting {A₁ A₂ : Expr ζ ℓ m} {u : Level ℓ}
    (h : Judgment E Δ Γ A₁ A₂ (.sort u)) (hΓ : E[Γ] ⊢ ok) (he : r ≤ fun _ => eval E Δ) :
    LiftingEq E Γ u (.const A₁ u) (.const A₂ u) ∧
      Approximates E Δ r (Γ.snoc A₁) (Lifting.const A₁ u).value (Lifting.const A₂ u).value :=
  ⟨.const h.eq, (Judgment.id (hΓ.snoc ⟨_, h.eq.left⟩) (Fin.last m)).approximates he⟩

theorem FieldJudgment.interpret {k : Nat} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level ℓ}
    {Θ : Ctx ζ ℓ 0 k} {ps : Subst ζ ℓ ι.nparams k} {d : FieldSig ι.toIndArity}
    {fd : PosField ζ ℓ k d} {ψ₁ ψ₂ : Subst ζ ℓ k m} {q₁ q₂ : FieldElim ζ ℓ m d}
    (h : FieldJudgment E Δ I ls Θ ps fd)
    (hrec : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (j : Block E Δ I) (hΘ : Context E Δ Θ) (hΓ : E[Γ] ⊢ ok)
    (hσ : FieldInstantiation E Δ I ls Θ ps Γ F₁.args F₂.args ψ₁ ψ₂)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (hd : FieldElim.Rel E (fun {_} => Judgment E Δ) Γ F₁ F₂ (fd.subst ψ₁) (fd.subst ψ₂) q₁ q₂) :
    let b₁ := (fd.subst ψ₁).interpret E F₁ q₁
    let b₂ := (fd.subst ψ₂).interpret E F₂ q₂
    Judgment E Δ Γ b₁.type b₂.type (.sort (fd.level E I ls)) ∧
      LiftingEq E Γ (fd.level E I ls) b₁ b₂ ∧
      Approximates E Δ r (Γ.snoc b₁.type) b₁.value b₂.value := by
  have hfd := h
  induction h using Interpretation.FieldJudgment.rec (motive_1 := fun _ _ => True)
    (intro := by intros; trivial) generalizing m with
    (
      have ht := hfd.type hE j hΘ hΓ hσ hF.args
      cases hd
      case skip =>
        simpa [PosField.skip, ← hF.head, ← hF.levels, hσ.block, hσ.levels] using!
          show _ ∧ _ from ⟨ht, ht.const_lifting hΓ he⟩)
  | @pi ι I ls k Θ ps d t u b jt hb ih =>
    case pi hd =>
      let Ξ : Ctx ζ ℓ m (m + 1) := .snoc .nil (t.subst ψ₁)
      have hw : TeleWF E (fun _ => True) Θ (.snoc .nil t) := .snoc .nil ⟨_, trivial, jt.eq⟩
      have jt' := jt.substitution_congr hΘ hσ.subst
      have ⟨jb, eb, ab⟩ := ih (F₁ := F₁.subst Subst.wk) (F₂ := F₂.subst Subst.wk)
        j (.snoc hΘ ⟨_, jt⟩) (.snoc hΓ ⟨_, jt'.eq.left⟩) (hσ.liftN hw) (hF.wkN hE hΓ Ξ) hd hb
      exact ⟨by simpa using! ht, .pi hΓ jt'.eq eb, .pi hstep he hΓ jt' jb.left ab⟩
  | @leaf ι I ls k Θ ps t is hi =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    exact ⟨ht, hrec.ofEliminator (s := t) (is₁ := is.comp ψ₁) (is₂ := is.comp ψ₂)
      hE hΓ j hF fun i => by
        simpa [← hp₁] using (hi i).substitution_congr hΘ hψ⟩
  | @input ι I ls k Θ ps i xs hx =>
    obtain ⟨rfl, rfl, hp₁, _, hψ⟩ := hσ
    have hΞ := j.inputTele hF.params i
    have hj f : Judgment E Δ Γ (xs.comp ψ₁ f) (xs.comp ψ₂ f)
        ((E.get F₁.args.head).block.inputType F₁.args.levels F₁.args.params i (xs.comp ψ₁) f) := by
      simpa [hp₁] using (hx f).substitution_congr hΘ hψ
    exact ⟨ht, (LiftingEq.input (xs₁ := xs.comp ψ₁) (xs₂ := xs.comp ψ₂) hE hΓ
      (fun p => (hF.params p).eq.left) (hF.liftings i).toPredicateEq (fun f => (hj f).eq)).2
      (hF.sections i),
      Approximates.input (Ξ := (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i)
        (xs₁ := xs.comp ψ₁) (xs₂ := xs.comp ψ₂) hΓ hΞ (hF.inputs i).left (hF.approx i)
        fun f => by simpa using hj f⟩
  | @nested ι I ls k Θ ps κ fields t η ds args us qs is hB jq hj heq hi _ ih =>
    case nested u ms₁ ms₂ mins₁ mins₂ qs₁ qs₂ es₁ es₂ hr' hm' hc' hd hq' =>
      have jp p : Judgment E Δ Γ (qs.comp ψ₁ p) (qs.comp ψ₂ p)
          ((E.get η).block.paramType us (qs.comp ψ₁) p) := by
        simpa using (jq p).substitution_congr hΘ hσ.subst
      have hargs (i : Fin κ.nnestables) := by
        have hinput := Block.inputTele hB jq i
        have hv := hσ.liftN hinput.wf
        rw [Inductive.inputTele_subst] at hv
        have hΞ := (Block.inputTele hB jp i).wf
        exact ih i (F₁ := F₁.subst (Subst.wkN _)) (F₂ := F₂.subst (Subst.wkN _))
          j (hinput.appendCtx hΘ) (hΞ.appendCtxWF hΓ) hv (hF.wkN hE hΓ _) (hd i) (hj i)
      let G₁ := Eliminator.ofLiftings η us (qs.comp ψ₁)
        (fun i => ((args i).subst (ψ₁.liftN _)).interpret E
          (F₁.subst (Subst.wkN _)) (es₁ i)) ⟨u, ms₁, mins₁, qs₁⟩
      let G₂ := Eliminator.ofLiftings η us (qs.comp ψ₂)
        (fun i => ((args i).subst (ψ₂.liftN _)).interpret E
          (F₂.subst (Subst.wkN _)) (es₂ i)) ⟨u, ms₂, mins₂, qs₂⟩
      have hv := hrec.ofEliminator (F₁ := G₁) (F₂ := G₂) (s := t)
        (is₁ := is.comp ψ₁) (is₂ := is.comp ψ₂) hE hΓ hB ⟨⟨rfl, rfl, jp,
        (fun i => by
          have hi := (hargs i).1
          rw [heq i] at hi
          exact hi)⟩,
        funext (fun i => (hargs i).2.1.level), (fun i => (hargs i).2.1.predicate),
        (fun i => (hargs i).2.1.value), (fun i => (hargs i).2.2), rfl, hr', hm', hc', hq'⟩ fun i => by
          simpa [G₁, Eliminator.ofLiftings] using! (hi i).substitution_congr hΘ hσ.subst
      exact ⟨by simpa using! ht, hv⟩

theorem PreservesElimination.field
    (h : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f : Fin (ι.ctors s c).nposFields) :
    let I := (E.get F₁.args.head).block
    let C := I.ctors s c
    let Ξ := Γ ++ C.ordinaryFieldTele F₁.args.levels F₁.args.params
    LiftingEq E Ξ ((C.positive f).level E I Level.param){F₁.args.levels}
      (F₁.field E s c f) (F₂.field E s c f) ∧
    Approximates E Δ r (Ξ.snoc (F₁.field E s c f).type)
      (F₁.field E s c f).value (F₂.field E s c f).value := by
  let I := (E.get F₁.args.head).block
  let C := I.ctors s c
  let Ξ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let G₁ := F₁.subst (Subst.wkN (ι.ctors s c).nfields)
  let G₂ := F₂.subst (Subst.wkN (ι.ctors s c).nfields)
  have ⟨_, _, _, _, jo, jr, _⟩ := j
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  have hΞ := hC.ordinaryFieldTele (fun p => (hF.params p).eq.left)
  have hΩ := hC.ordinaryTele F₁.args.levels
  have hψ := Judgment.liftN hΩ ((I.forall_paramSubst _ (Judgment E Δ Γ)).mpr hF.params)
  rw [← Ctx.instL_append] at hψ
  have hq' := hF.choices s c f
  simp only [Eliminator.field, IndArgs.posField, ← hF.head, ← hF.levels] at hq' ⊢
  simpa using! (FieldJudgment.interpret (jr F₁.args.levels f) (F₁ := G₁) (F₂ := G₂)
    h hstep he hE j (jo _ s c) (hΞ.appendCtxWF hΓ)
    ⟨rfl, rfl, by simp [G₁], by simp [G₂], hψ⟩ (hF.wkN hE hΓ Ξ) hq').2

end Interpret

section Applications

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k p : Nat} {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {Γ : Ctx ζ ℓ 0 m}
  {r : Evaluation ζ ℓ n} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem eval_apps_le (hr : r ≤ evalStep E Δ r) (f : Expr ζ ℓ m) (xs : Subst ζ ℓ k m) :
    r _ (f.apps xs) σ ρ ≤ apps (r _ f σ ρ) (xs.comp σ) (fun i => r _ (xs i) σ ρ) := by
  induction k with
  | zero => simp [apps]
  | succ k ih =>
    rw [Expr.apps_last, apps_last]
    apply (hr _ _ σ ρ).trans
    have hm : ωScottContinuous (fun z =>
        app z ((xs (Fin.last k)).subst σ) (r _ (xs (Fin.last k)) σ ρ)) := by fun_prop
    exact hm.monotone (ih (Fin.init xs))

theorem Approximates.apps (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {Ξ : Ctx ζ ℓ m (m + k)} {Φ : Ctx ζ ℓ (m + k) (m + k + p)}
    {a₁ a₂ : Expr ζ ℓ m} {B : Expr ζ ℓ (m + k + p)}
    {xs₁ xs₂ : Subst ζ ℓ k m} {ys₁ ys₂ : Subst ζ ℓ p m}
    (hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok)
    (ha : Judgment E Δ Γ a₁ a₂ ((Ξ ++ Φ).pi B))
    (hs : E[Γ] ⊢ Fin.append (Fin.append Subst.id xs₁) ys₁ ≡
      Fin.append (Fin.append Subst.id xs₂) ys₂ ⊣ Γ ++ (Ξ ++ Φ))
    (hx : ∀ i, Approximates E Δ r Γ (xs₁ i) (xs₂ i))
    (hy : ∀ i, Approximates E Δ r Γ (ys₁ i) (ys₂ i)) :
    Approximates E Δ r Γ ((a₁.apps xs₁).apps ys₁) ((a₂.apps xs₂).apps ys₂) := by
  constructor
  intro j ψ σ ρ τ zs w
  have happ {q : Nat} {ts : Subst ζ ℓ q n} {d₁ d₂ : V ζ ℓ n} {vs₁ vs₂ : Val ζ ℓ n q}
      (hd : d₁ ≤ d₂) (hv : vs₁ ≤ vs₂) :
      Metalean.apps d₁ ts vs₁ ≤ Metalean.apps d₂ ts vs₂ := by
    have h₁ : ωScottContinuous fun d => Metalean.apps d ts := by fun_prop
    have h₂ : ωScottContinuous (Metalean.apps d₂ ts) := by fun_prop
    exact (h₁.monotone hd vs₁).trans (h₂.monotone hv)
  have hbound {a b : Expr ζ ℓ m} {xs us : Subst ζ ℓ k m} {ys vs : Subst ζ ℓ p m}
      (hb : Judgment E Δ Γ b b ((Ξ ++ Φ).pi B))
      (hsub : E[Δ] ⊢ Fin.append (Fin.append τ (us.comp τ)) (vs.comp τ) ≡
        Fin.append (Fin.append (ψ.comp σ) (xs.comp (ψ.comp σ))) (ys.comp (ψ.comp σ))
          ⊣ Γ ++ (Ξ ++ Φ))
      (ha : r j (a.subst ψ) σ ρ ≤ eval E Δ b τ zs)
      (hx : ∀ i, r j ((xs i).subst ψ) σ ρ ≤ eval E Δ (us i) τ zs)
      (hy : ∀ i, r j ((ys i).subst ψ) σ ρ ≤ eval E Δ (vs i) τ zs) :
      r j (((a.apps xs).apps ys).subst ψ) σ ρ ≤ eval E Δ ((b.apps us).apps vs) τ zs := by
    let ts := xs.comp (ψ.comp σ)
    let ss := ys.comp (ψ.comp σ)
    have hs₁ := (Spine.nil (σ := τ) (z := eval E Δ b τ zs) (ψ.comp σ)).append
      Ξ (us.comp τ) ts (fun i => eval E Δ (us i) τ zs)
    rw [Tele.nil_append] at hs₁
    have hs₂ := hs₁.append Φ (vs.comp τ) ss (fun i => eval E Δ (vs i) τ zs)
    have hnames := (hs₂.agree hw hsub (hb.fixed w.right)).1
    have hl₁ := eval_apps_le (σ := σ) (ρ := ρ) hr (a.subst ψ) (xs.comp ψ)
    have hl₂ := eval_apps_le (σ := σ) (ρ := ρ) hr ((a.subst ψ).apps (xs.comp ψ)) (ys.comp ψ)
    rw [Subst.comp_assoc] at hl₁ hl₂
    rw [Expr.subst_apps, Expr.subst_apps, eval_apps, eval_apps, hnames]
    exact hl₂.trans (happ (hl₁.trans (happ ha hx)) hy)
  have ⟨ha₁, ha₂⟩ := (ha.approximates he).le ψ σ ρ w
  exact ⟨hbound ha.right (by simpa using (SubstEq.comp w.left.source hs w.eq).symm hw)
      ha₁ (fun i => ((hx i).le ψ σ ρ w).1) (fun i => ((hy i).le ψ σ ρ w).1),
    hbound ha.left (by simpa using SubstEq.comp w.left.source hs w.symm.eq)
      ha₂ (fun i => ((hx i).le ψ σ ρ w).2) (fun i => ((hy i).le ψ σ ρ w).2)⟩

open Inductive

theorem Approximates.motiveResult (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    {ι : IndSig} {F₁ F₂ : Eliminator ζ ℓ m ι} {s : Fin ι.nsorts}
    {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i] ⊢
      F₁.args.inputs i : .sort ((E.get F₁.args.head).block.inputLevels i){F₁.args.levels})
    (hm : Judgment E Δ Γ (F₁.motive s) (F₂.motive s) (F₁.motiveType s E))
    (hi : ∀ i, Judgment E Δ Γ (is₁ i) (is₂ i)
      ((E.get F₁.args.head).block.indexType F₁.args.levels s F₁.args.params is₁ i))
    (hx : Judgment E Δ Γ maj₁ maj₂ (F₁.args.ind s is₁)) :
    Approximates E Δ r Γ (motiveResult (F₁.motive s) is₁ maj₁)
      (motiveResult (F₂.motive s) is₂ maj₂) := by
  let I := (E.get F₁.args.head).block
  let Ξ := I.indexTele F₁.args.levels s F₁.args.params
  let A := (F₁.args.subst (Subst.wkN (ι.nindices s))).ind s (Expr.boundVars m _ 0)
  let Φ : Ctx ζ ℓ (m + ι.nindices s) (m + ι.nindices s + 1) := .snoc .nil A
  have hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok :=
    ((hE.entryWF F₁.args.head).block.motiveTele (s := s) hp ha).appendCtxWF hΓ
  have hs : E[Γ] ⊢ Fin.append Subst.id is₁ ≡ Fin.append Subst.id is₂ ⊣ Γ ++ Ξ :=
    SubstEq.extendFamily (SubstWF.id hΓ) fun i => by simpa [Ξ, I] using (hi i).eq
  have hi₁ : Subst.comp (Expr.boundVars m (ι.nindices s) 0)
      (Fin.append (m := m) Subst.id is₁) = is₁ := by
    funext i
    simp [Expr.boundVars]
  have hx₁ : E[Γ] ⊢ maj₁ ≡ maj₂ : A.subst (Fin.append Subst.id is₁) := by
    simpa [A, hi₁] using hx.eq
  have hsub := SubstEq.extend hx₁ hs
  have h := Approximates.apps (Ξ := Ξ) (Φ := Φ) hr he hw hm
    (ys₁ := Fin.snoc Fin.elim0 maj₁) (ys₂ := Fin.snoc Fin.elim0 maj₂)
    (by simpa [Φ, Fin.append_snoc, Subst.extend] using hsub)
    (fun i => (hi i).approximates he) (fun i => by
      have e : i = Fin.last 0 := Subsingleton.elim _ _
      rw [e, Fin.snoc_last, Fin.snoc_last]
      exact hx.approximates he)
  rw [Expr.apps_last, Expr.apps_last, Fin.snoc_last, Fin.snoc_last] at h
  exact h

end Applications

section Minor

open OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}
  {c : Fin (ι.nctors s)} {fs : Subst ζ ℓ (ι.ctors s c).nfields m}
  {xs : Subst ζ ℓ (ι.ctors s c).nposFields m}

theorem Approximates.iotaRhs {us : Fin (ι.ctors s c).nposFields → Level ℓ}
    (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F₁.args.params p :
      (E.get F₁.args.head).block.paramType F₁.args.levels F₁.args.params p)
    (hc : Judgment E Δ Γ (F₁.minor s c) (F₂.minor s c) (F₁.caseFnType E s c))
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f)
      (((E.get F₁.args.head).block.ctors s c).ordinaryFieldExpr F₁.args.levels F₁.args.params fs f))
    (hx : ∀ j, Judgment E Δ Γ (xs j) (xs j)
      (((E.get F₁.args.head).block.ctors s c).positiveFieldExpr F₁.args fs j))
    (hd : ∀ j,
      let Ξ := Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params
      LiftingEq E Ξ (us j) (F₁.field E s c j) (F₂.field E s c j) ∧
      Approximates E Δ r (Ξ.snoc (F₁.field E s c j).type)
        (F₁.field E s c j).value (F₂.field E s c j).value) :
    Approximates E Δ r Γ (F₁.iotaRhs E s c fs xs) (F₂.iotaRhs E s c fs xs) := by
  let χ := ι.ctors s c
  let C := (E.get F₁.args.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let Φ := Lifting.tele (F₁.field E s c)
  let σ : Subst ζ ℓ (m + χ.nfields) m := Fin.append Subst.id fs
  let ih₁ := F₁.iotaIH E s c fs xs
  let ih₂ := F₂.iotaIH E s c fs xs
  have hB := (hE.entryWF F₁.args.head).block
  have hΞ := (hB.ctors s c).ordinaryFieldTele hp
  have hw : E[Γ ++ (Ξ ++ Φ)] ⊢ ok :=
    (hΞ.append (Lifting.tele_congr fun j => (hd j).1.toPredicateEq).left).appendCtxWF hΓ
  have hσ (i : Var (m + χ.nfields)) : Judgment E Δ Γ (σ i) (σ i) (((Γ ++ Ξ).get i).subst σ) :=
    Judgment.extendFamily (Judgment.id hΓ) (fun f => by simpa [Ξ, C] using hf f) i
  have hx' j : Judgment E Δ Γ (xs j) (xs j) ((F₁.field E s c j).subst σ).type := by
    rw [Eliminator.field_subst_type]
    exact hx j
  have hsub j (i : Var (m + χ.nfields + 1)) :
      Judgment E Δ Γ (σ.extend (xs j) i) (σ.extend (xs j) i)
        ((((Γ ++ Ξ).snoc (F₁.field E s c j).type).get i).subst (σ.extend (xs j))) := by
    cases i using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, Expr.wk_subst_extend, Subst.extend_last]
      exact hx' j
    | cast i =>
      rw [Ctx.get_snoc _ _ i.castSucc (Nat.ne_of_lt i.isLt), Expr.wk_subst_extend, Subst.extend_castSucc]
      exact hσ i
  have hh' j : E[Γ] ⊢ ih₁ j ≡ ih₂ j : ((F₁.field E s c j).subst σ).predicate.inst (xs j) := by
    have h := (hd j).1.value.substitution (fun i => (hsub j i).eq)
    simpa [ih₁, ih₂, Eliminator.iotaIH] using h
  have ha' j : Approximates E Δ r Γ (ih₁ j) (ih₂ j) := by
    have hΓ' := (hΞ.appendCtxWF hΓ).snoc ⟨_, (hd j).1.type.left⟩
    have h := (hd j).2.substitution_eq hΓ' (hsub j)
    simpa [ih₁, ih₂, Eliminator.iotaIH] using h
  have hs : E[Γ] ⊢ χ.caseSubst fs xs ih₁ ≡ χ.caseSubst fs xs ih₂ ⊣ Γ ++ (Ξ ++ Φ) := by
    intro i
    exact Eliminator.forall_caseSubst
      (motive := fun i e t => E[Γ] ⊢ e ≡ χ.caseSubst fs xs ih₂ i : t)
      (fun v => by
        rw [CtorSig.caseSubst, Fin.append_left, Fin.append_left]
        exact hΓ.var v)
      (fun f => by
        rw [CtorSig.caseSubst, Fin.append_left, Fin.append_right]
        exact (hf f).eq)
      (fun j => by
        rw [CtorSig.caseSubst, Fin.append_right, Fin.interleave_left]
        exact (hx' j).eq)
      (fun j => by
        rw [CtorSig.caseSubst, Fin.append_right, Fin.interleave_right]
        exact hh' j) i
  refine Approximates.apps hstep he hw hc
    hs (fun f => (hf f).approximates he) (fun i => ?_)
  cases i using Fin.interleaveCases with
  | left j => simpa using (hx j).approximates he
  | right j => simpa using ha' j

end Minor

section Case

open Inductive OmegaCompletePartialOrder

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {s : Fin ι.nsorts} {F₁ F₂ : Eliminator ζ ℓ m ι}
  {is₁ is₂ : Subst ζ ℓ (ι.nindices s) m} {maj₁ maj₂ : Expr ζ ℓ m} {r : Evaluation ζ ℓ n}

theorem PreservesElimination.caseRhs
    (h : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let χ := ι.ctors s c
    let G₁ := F₁.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nposFields))
    let G₂ := F₂.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nposFields))
    Approximates E Δ r (Γ ++ ((E.get F₁.args.head).block.ctors s c).fieldTele F₁.args)
      (G₁.iotaRhs E s c χ.fieldOrdinary χ.fieldPositive)
      (G₂.iotaRhs E s c χ.fieldOrdinary χ.fieldPositive) := by
  intro χ G₁ G₂
  let C := (E.get F₁.args.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele F₁.args.levels F₁.args.params
  let W₁ := F₁.subst (Subst.wkN χ.nfields)
  let Φ := C.positiveFieldTele W₁.args (Expr.boundVars m χ.nfields 0)
  have hp₀ p := (hF.params p).eq.left
  have ha₀ i := (hF.inputs i).eq.left
  have hC := (hE.entryWF F₁.args.head).block.ctors s c
  have hΓ₁ := (hC.ordinaryFieldTele hp₀).appendCtxWF hΓ
  have hΓ₂ := (hC.fieldTele hE hΓ hp₀ ha₀).appendCtxWF hΓ
  have hfields := Judgment.boundFields (a := F₁.args) (Δ := Δ) s c hE hΓ hp₀ ha₀
  dsimp only at hfields
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hΓ₂ hfields
  have ⟨hf, hx⟩ := hfields
  have hv := (hF.wkN hE hΓ Ξ).wkN hE hΓ₁ Φ
  have hrhs := Approximates.iotaRhs hstep he hE hΓ₂
    (fun p => (hv.params p).eq.left) (hv.minors s c) hf hx (h.field hstep he hE hΓ₂ j hv s c)
  rw [Ctor.fieldTele, ← Tele.append_assoc]
  simpa using hrhs

theorem PreservesElimination.caseBody
    (h : PreservesElimination E Δ r) (hstep : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (j : Block E Δ (E.get F₁.args.head).block)
    (hF : EliminatorJudgment E Δ r Γ F₁ F₂)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Approximates E Δ r Γ (caseBody E F₁ s c) (caseBody E F₂ s c) :=
  Approximates.fieldLam hstep he hE j hΓ hF.args
    (h.caseRhs hstep he hE hΓ j hF s c)

theorem preservesElimination (hE : EnvWF E) (Δ : Ctx ζ ℓ 0 n) :
    PreservesElimination E Δ (fun _ => eval E Δ) := by
  apply ContinuousHom.leastFix_induction_le (evalStep E Δ) (P := PreservesElimination E Δ)
  · exact fun _ _ _ _ _ => .bot
  · intro r hstep he hrec m Γ ι s F₁ F₂ is₁ is₂ maj₁ maj₂ hΓ hB hF hi hx
    have hd := Approximates.motiveResult (F₁ := F₁) (F₂ := F₂) hstep he hE hΓ
      (fun i => (hF.params i).eq.left) (fun i => (hF.inputs i).eq.left) (hF.motives s) hi hx
    exact Approximates.recr_step hE hΓ hF.eq hF.allowed (fun i => (hi i).eq) hx.eq hd
      (PreservesElimination.caseBody hrec hstep he hE hΓ hB (hF.mono hstep) s) (hx.approximates he)
  · intro c ih m Γ ι s F₁ F₂ is₁ is₂ maj₁ maj₂ hΓ hB hF hi hx
    exact .of_ωSup fun i => ih i hΓ hB (hF.mono (le_ωSup c i)) hi hx

end Case

section Erased

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ m} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ m}
  {gs : Fin (ι.ctors s c).nposFields → Expr ζ ℓ m}

theorem erased_fields {a b : IndArgs ζ ℓ m ι}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get a.head).block.Subsingleton E)
    (hz : (E.get a.head).block.level{a.levels} = .zero)
    {ts : Fin (ι.ctors s c).nfields → Expr ζ ℓ m} {us : Fin (ι.ctors s c).nposFields → Expr ζ ℓ m}
    (ha : E[Γ] ⊢ a.ctor s c fs gs : a.ind s
      (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs))
    (hb : E[Γ] ⊢ b.ctor s c ts us : b.ind s
      (((E.get b.head).block.ctors s c).targetIndex b.levels b.params ts))
    (eq : indName E Γ a s (((E.get a.head).block.ctors s c).targetIndex a.levels a.params fs) =
      indName E Γ b s (((E.get b.head).block.ctors s c).targetIndex b.levels b.params ts)) :
    let C := (E.get a.head).block.ctors s c
    (∀ i, E[Γ] ⊢ fs i ≡ ts i : C.ordinaryFieldExpr a.levels a.params fs i) ∧
    ∀ i, E[Γ] ⊢ gs i ≡ us i : C.positiveFieldExpr a fs i := by
  have ⟨hp₁, ha₁, hf₁, hg₁⟩ := ha.ctor_typed hE hΓ
  have ⟨hp₂, ha₂, hf₂, hg₂⟩ := hb.ctor_typed hE hΓ
  have h₁ := (hE.entryWF a.head).ctorType (a₁ := a) (a₂ := a) s c ⟨rfl, rfl, hp₁, ha₁⟩ hf₁
  have h₂ := (hE.entryWF b.head).ctorType (a₁ := b) (a₂ := b) s c ⟨rfl, rfl, hp₂, ha₂⟩ hf₂
  have ⟨hargs, _⟩ := indName_inj hE hΓ eq h₁ h₂
  rw [← hargs.head, ← hargs.levels] at hf₂
  rw [← hargs.head] at hg₂
  let C := (E.get a.head).block.ctors s c
  have hI := (hE.entryWF a.head).block
  have hC := hI.ctors s c
  have hf (i : Fin (ι.ctors s c).nfields) : E[Γ] ⊢ fs i ≡ ts i : C.ordinaryFieldExpr a.levels a.params fs i := by
    induction i using Fin.strong_induction_on with
    | ind i ih =>
      have he := hC.ordinaryFieldExpr_congr hI.params i hargs.params ih
      rw [h.field_zero hz i] at he
      exact .proofIrrel he.left (hf₁ i) (.defeqDF he.symm (hf₂ i))
  refine ⟨hf, fun i => ?_⟩
  have he := hC.positiveFieldExpr_congr hE (.id hΓ) i hargs hf
  rw [h.positive_zero hz i] at he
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
  have v := w.comp (ψ := ψ) (Context.wf hw) (Ctor.forall_ordinarySubst i.isLt.le hp
    fun k => hf (k.castLE i.isLt.le))
  have d := q.fixed v
  rw [h.field_zero hz i, eval_eq E Δ (.sort ..), evaluate, project_unfold] at d
  simp [next, reflect] at d
  rw [Ctor.ordinaryFieldExpr, Ctor.fieldType, eval_subst]
  exact d

theorem eliminate_case {a : IndArgs ζ ℓ m ι}
    {F : Eliminator ζ ℓ m ι} {is : Subst ζ ℓ (ι.nindices s) m}
    {cases : Fin (ι.nctors s) → V ζ ℓ m} {t : Expr ζ ℓ m}
    {xs : Val ζ ℓ m (ι.ctors s c).nfields} {ys : Val ζ ℓ m (ι.ctors s c).nposFields} {d : V ζ ℓ m}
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
      (∀ i, E[Γ] ⊢ gs i ≡ us i : ((E.get a.head).block.ctors s c).positiveFieldExpr a fs i) →
      apps (apps (cases c) ts xs) us ys = d) :
    eliminate E Γ s cases F is t (constructorValue E Γ a s c fs gs xs ys) = d := by
  by_cases hz : (E.get a.head).block.level{a.levels} = .zero
  · have hF : ¬(E.get F.args.head).block.level{F.args.levels}.rel := by simp [hη, hl, hz]
    have ⟨h, hx, hy⟩ := hs hz
    have he : ∃ v, Matches E Γ s F.args is v := ⟨⟨c, fs, gs⟩, a, ha, q⟩
    rw [eliminate, ite_eq_right hF, dite_eq_left he]
    have hm := he.choose_spec
    generalize hv : he.choose = v at hm ⊢
    have ⟨c', ts, us⟩ := v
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

end Erased

section Iota

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
  {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {a : IndArgs ζ ℓ m ι}
  {fs : Subst ζ ℓ (ι.ctors s c).nfields m} {gs : Subst ζ ℓ (ι.ctors s c).nposFields m}
  {ts : Subst ζ ℓ (ι.ctors s c).nfields n} {us : Subst ζ ℓ (ι.ctors s c).nposFields n}
  {F : Eliminator ζ ℓ m ι}

theorem TeleJudgment.approximates_lam {k : Nat} {Ξ : Ctx ζ ℓ m (m + k)}
    {b : Expr ζ ℓ (m + k)} (h : TeleJudgment E Δ Γ Ξ)
    (hb : Approximates E Δ (fun _ => eval E Δ) (Γ ++ Ξ) b b) :
    Approximates E Δ (fun _ => eval E Δ) Γ (Ξ.lam b) (Ξ.lam b) := by
  induction Ξ using Tele.addInduction with
  | nil => exact hb
  | snoc k Ξ A ih =>
    have .snoc h ⟨_, hA⟩ := h
    exact ih h (.lambda (le_of_eq (OmegaCompletePartialOrder.ContinuousHom.leastFix_eq (evalStep E Δ)))
      le_rfl hA hb)

variable (hE : EnvWF E) (j : Block E Δ (E.get F.args.head).block)
    (hF : EliminatorJudgment E Δ (fun _ => eval E Δ) Γ F F)
    (hf : ∀ f, Judgment E Δ Γ (fs f) (fs f)
      (((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels F.args.params fs f))
    (hg : ∀ j, Judgment E Δ Γ (gs j) (gs j)
      (((E.get F.args.head).block.ctors s c).positiveFieldExpr F.args fs j))

include hE j hF hf hg

theorem apps_caseBody
    (w : Admissible E Δ Γ σ ρ)
    (ef : ∀ f, E[Δ] ⊢ (fs f).subst σ ≡ ts f :
      ((E.get F.args.head).block.ctors s c).ordinaryFieldExpr F.args.levels (F.args.params.comp σ) (fs.comp σ) f)
    (eg : ∀ j, E[Δ] ⊢ (gs j).subst σ ≡ us j :
      ((E.get F.args.head).block.ctors s c).positiveFieldExpr (F.args.subst σ) (fs.comp σ) j) :
    apps (apps (eval E Δ (caseBody E F s c) σ ρ) ts (fun i => eval E Δ (fs i) σ ρ))
      us (fun i => eval E Δ (gs i) σ ρ) = eval E Δ (F.iotaRhs E s c fs gs) σ ρ := by
  let χ := ι.ctors s c
  let C := (E.get F.args.head).block.ctors s c
  let Ξ := C.ordinaryFieldTele F.args.levels F.args.params
  let Φ := C.positiveFieldTele (F.args.subst (Subst.wkN χ.nfields)) (Expr.boundVars m χ.nfields 0)
  let G := F.subst ((Subst.wkN χ.nfields).comp (Subst.wkN χ.nposFields))
  let b := G.iotaRhs E s c χ.fieldOrdinary χ.fieldPositive
  let ψ : Subst ζ ℓ (m + χ.nfields + χ.nposFields) m := Fin.append (Fin.append Subst.id fs) gs
  have ⟨hΞ, hΦ⟩ := j.fieldTele hE w.source hF.args s c
  have ⟨v, u⟩ := Related.fields w hf hg ef eg hΞ hΦ
  have hstep : (fun _ => eval E Δ) ≤ evalStep E Δ (fun _ => eval E Δ) :=
    le_of_eq (OmegaCompletePartialOrder.ContinuousHom.leastFix_eq (evalStep E Δ))
  have hb := PreservesElimination.caseRhs (preservesElimination hE Δ) hstep le_rfl hE w.source j hF s c
  rw [Ctor.fieldTele, ← Tele.append_assoc] at hb
  have e : caseBody E F s c = Ξ.lam (Φ.lam b) := by
    simp [caseBody, Ξ, Φ, b, G, C, χ, Ctor.fieldTele, Ctx.lam, Tele.foldr_append]
  rw [e, hΞ.apps_lam (hΦ.approximates_lam hb).agrees v, hΦ.apps_lam hb.agrees u.right, ← hb.agrees u]
  have hψ : b.subst ψ = F.iotaRhs E s c fs gs := by
    have hfs : Subst.comp (χ.fieldOrdinary (n := m)) ψ = fs := by
      funext i
      simp [ψ, CtorSig.fieldOrdinary, Expr.boundVars, χ]
    have hgs : Subst.comp (χ.fieldPositive (n := m)) ψ = gs := by
      funext i
      simp [ψ, CtorSig.fieldPositive, Expr.boundVars, χ]
    simp only [b, Eliminator.iotaRhs_subst, hfs, hgs]
    simp [G, ψ, χ, Subst.comp_assoc]
  rw [← hψ, eval_subst]
  simp [b, G, χ, ψ, Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)]

end Iota

end Metalean
