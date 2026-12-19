/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Expr

import Metalean.Syntax.Structure.Projection

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k : Nat} (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)

theorem eval_proj {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {idx : Nat}
    {maj : Expr ζ ℓ m} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m} :
    eval E Δ (.proj idx maj) σ ρ = projectionValue idx (eval E Δ maj σ ρ) :=
  eval_eq ..

@[simp] theorem fieldFamily_subst {ι : IndSig} (b : IndArgs ζ ℓ m ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (j : Fin (ι.ctors s c).nrecFields)
    (τ : Subst ζ ℓ m k) :
    (fieldFamily E b s c j).subst τ = fieldFamily E (b.subst τ) s c j := by
  rw [fieldFamily, fieldFamily, Ctx.lam_subst, Ctor.ordinaryFieldTele_subst,
    RecField.type_subst, IndArgs.recField_subst, IndArgs.subst_subst,
    Subst.wkN_comp_liftN, ← IndArgs.subst_subst]
  rfl

@[simp] theorem caseBody_subst {ι : IndSig} (F : Eliminator ζ ℓ m ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (τ : Subst ζ ℓ m k) :
    (caseBody E F s c).subst τ = caseBody E (F.subst τ) s c := by
  let χ := ι.ctors s c
  simp only [caseBody, (((E.get F.args.head).block.ctors s c).fieldTele_subst (a := F.args) τ).lam,
    Eliminator.iotaRhs_subst, Eliminator.subst_subst, Subst.comp_assoc, Subst.wkN_comp_liftN]
  congr 2
  · rw [← Subst.comp_assoc, Subst.wkN_comp_liftN, Subst.comp_assoc]
  · exact Expr.boundVars_subst τ χ.nfields χ.nrecFields
  · exact Expr.boundVars_subst (τ.liftN χ.nfields) χ.nrecFields 0

private theorem eval_subst_of_lift
    (P : ∀ {m k}, Subst ζ ℓ m k → Prop)
    (hl : ∀ {m k} {τ : Subst ζ ℓ m k}, P τ → P τ.lift)
    (hv : ∀ {m k} {τ : Subst ζ ℓ m k}, P τ →
      ∀ (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) (t : Expr ζ ℓ n) (x : V ζ ℓ n),
      (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
        Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x)
    (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) (hτ : P τ) :
    eval E Γ (e.subst τ) σ ρ = eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) := by
  let Q (r : Evaluation ζ ℓ n) : Prop :=
    ∀ {m k : Nat} (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k)
      (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k), P τ →
      r k (e.subst τ) σ ρ ≤ eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) ∧
      r m e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) ≤ eval E Γ (e.subst τ) σ ρ
  have mono {X Y : Type} [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y]
      {x₁ x₂ y₁ y₂ : X} (h : x₁ ≤ y₁ ∧ x₂ ≤ y₂) (g : X → Y)
      (hg : ωScottContinuous g := by fun_prop) :
      g x₁ ≤ g y₁ ∧ g x₂ ≤ g y₂ := ⟨hg.monotone h.1, hg.monotone h.2⟩
  have ap {X Y : Type} [OmegaCompletePartialOrder X] [OmegaCompletePartialOrder Y]
      {f₁ f₂ g₁ g₂ : X → Y} {x₁ x₂ y₁ y₂ : X}
      (hf : f₁ ≤ g₁ ∧ f₂ ≤ g₂) (hx : x₁ ≤ y₁ ∧ x₂ ≤ y₂)
      (hg₁ : ωScottContinuous g₁ := by fun_prop) (hg₂ : ωScottContinuous g₂ := by fun_prop) :
      f₁ x₁ ≤ g₁ y₁ ∧ f₂ x₂ ≤ g₂ y₂ :=
    ⟨(hf.1 x₁).trans (hg₁.monotone hx.1), (hf.2 x₂).trans (hg₂.monotone hx.2)⟩
  have pointwise {α : Type} {β : α → Type} [∀ i, LE (β i)] {x₁ x₂ y₁ y₂ : ∀ i, β i}
      (h : ∀ i, x₁ i ≤ y₁ i ∧ x₂ i ≤ y₂ i) :
      x₁ ≤ y₁ ∧ x₂ ≤ y₂ := ⟨fun i => (h i).1, fun i => (h i).2⟩
  suffices h : Q (fun _ => eval E Γ) from (h e τ σ ρ hτ).elim le_antisymm
  apply ContinuousHom.leastFix_induction_le (evalStep E Γ) (P := Q)
  · exact fun _ _ _ _ _ => ⟨bot_le, bot_le⟩
  · intro r _ hr h m k e τ σ ρ hτ'
    let ρ' := fun i => eval E Γ (τ i) σ ρ
    have hh e := h e τ σ ρ hτ'
    have hlift b t x := h b τ.lift (σ.extend t) (Fin.snoc ρ x) (hl hτ')
    simp only [Subst.lift_comp_extend, hv hτ'] at hlift
    have htuple {j : Nat} (xs : Fin j → Expr ζ ℓ m) := pointwise fun i => hh (xs i)
    have hbody (b : Expr ζ ℓ (m + 1)) :
        (fun t => .ofFun fun x => r _ (b.subst τ.lift) (σ.extend t) (Fin.snoc ρ x) : Body ζ ℓ n) ≤
          (fun t => .ofFun fun x => eval E Γ b ((τ.comp σ).extend t) (Fin.snoc ρ' x)) ∧
        (fun t => .ofFun fun x => r _ b ((τ.comp σ).extend t) (Fin.snoc ρ' x) : Body ζ ℓ n) ≤
          (fun t => .ofFun fun x => eval E Γ (b.subst τ.lift) (σ.extend t) (Fin.snoc ρ x)) :=
      ⟨fun t x => (hlift b t x).1, fun t x => (hlift b t x).2⟩
    have he := And.intro hr hr
    simp only [evalStep, ContinuousHom.ofFun_apply]
    cases e with
    | var i =>
      rw [eval_eq E Γ (.var i)]
      exact ⟨((evalStep E Γ).monotone hr _ (τ i) σ ρ).trans_eq (eval_eq E Γ _ σ ρ).symm, le_rfl⟩
    | sort u =>
      simp [Expr.subst, eval_eq E Γ (.sort u), evaluate]
    | const η ls =>
      rw [Expr.subst, eval_eq E Γ (.const η ls), eval_eq E Γ (.const η ls)]
      exact mono he fun r => evaluate E Γ r σ ρ (.const η ls)
    | @ind m ι η s ls ps as is =>
      let b : IndArgs ζ ℓ m ι := ⟨η, ls, ps, as⟩
      have hf := pointwise fun c => htuple (fieldFamily E b s c)
      have hd := ap (ap (mono he
        (inductiveCode E Γ (b.subst (τ.comp σ)) s (Subst.comp is (τ.comp σ)))) (htuple ps)) hf
      simp only [Expr.subst, eval_eq E Γ (.ind ..), evaluate]
      simpa [b, IndArgs.subst, funext (Subst.comp.eq_def _ σ)] using! hd
    | @ctor m ι η s c ls ps as fs gs =>
      let b : IndArgs ζ ℓ m ι := ⟨η, ls, ps, as⟩
      have hd := ap (mono (htuple fs) (constructorValue E Γ (b.subst (τ.comp σ)) s c
        (Subst.comp fs (τ.comp σ)) (Subst.comp gs (τ.comp σ)))) (htuple gs)
      simp only [Expr.subst, eval_eq E Γ (.ctor ..), evaluate]
      simpa [b, IndArgs.subst, funext (Subst.comp.eq_def _ σ)] using! hd
    | proj idx a =>
      simp only [Expr.subst, eval_eq E Γ (.proj ..), evaluate]
      exact mono (hh a) (projectionValue idx)
    | @recr m ι η s ls ps as vs preds sections b is a =>
      have ⟨u, ms, cs, qs⟩ := b
      let G : Eliminator ζ ℓ m ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
      let t := Inductive.motiveResult (ms s) is a
      have hd := ap (ap (mono (htuple (caseBody E G s)) fun cs =>
        recursor E Γ s cs (G.subst (τ.comp σ)) (Subst.comp is (τ.comp σ)) (a.subst (τ.comp σ)))
        (hh t)) (hh a)
      simp only [Expr.subst, BlockElim.subst, eval_eq E Γ (.recr ..), evaluate]
      simpa [G, t, Eliminator.subst, IndArgs.subst, funext (Subst.comp.eq_def _ σ)] using! hd
    | quot η u α p =>
      simp [Expr.subst, eval_eq E Γ (.quot _ _ _ _), evaluate]
    | quotMk η u α p a =>
      simp only [Expr.subst, eval_eq E Γ (.quotMk _ _ _ _ _), evaluate, Expr.subst_subst]
      exact mono (hh a) fun v =>
        pack (.quotMk (name E Γ (α.subst (τ.comp σ)) (a.subst (τ.comp σ))) v)
    | quotLift η u v α p β g h a =>
      let t := (Expr.quotLift η u v α p β g h a).subst (τ.comp σ)
      let d := β.subst (τ.comp σ)
      let sp := liftSpine E Γ η u v (α.subst (τ.comp σ)) (p.subst (τ.comp σ)) d
        (g.subst (τ.comp σ)) (h.subst (τ.comp σ))
      simp only [Expr.subst, eval_eq E Γ (.quotLift _ _ _ _ _ _ _ _ _), evaluate, Expr.subst_subst]
      have ht := ap (ap (mono (hh β) fun y f x =>
        project E Γ (name E Γ d t) (y, liftAt sp f (unpack x))) (hh g)) (hh a)
      simpa [t, d, sp, Expr.subst_subst, Expr.subst] using! ht
    | quotInd η u α p β g a =>
      simp [Expr.subst, eval_eq E Γ (.quotInd _ _ _ _ _ _ _), evaluate]
    | app g a =>
      simp only [Expr.subst, eval_eq E Γ (.app _ _), evaluate, Expr.subst_subst]
      exact ap (mono (hh g) fun f x => app f (a.subst (τ.comp σ)) x) (hh a)
    | lam A b =>
      let a := typeName E Γ (A.subst (τ.comp σ))
      simpa [Expr.subst, eval_eq E Γ (.lam _ _), evaluate] using!
        ap (mono (hh A) fun d f => lam a (family E Γ a d f)) (hbody b)
    | forallE A B =>
      let a := typeName E Γ (A.subst (τ.comp σ))
      let b := typeName E (Γ.snoc a) (B.subst (τ.comp σ).lift)
      simpa [Expr.subst, eval_eq E Γ (.forallE _ _), evaluate] using!
        ap (mono (hh A) fun d f => pi a b d (family E Γ a d f)) (hbody B)
    | letE A v b =>
      let t := v.subst (τ.comp σ)
      let x₁ := r _ (v.subst τ) σ ρ
      have hm : ωScottContinuous fun x => (Fin.snoc ρ' x : Val ζ ℓ n (m + 1)) := by fun_prop
      simp only [Expr.subst, eval_eq E Γ (.letE _ _ _), evaluate, Expr.subst_subst]
      exact ⟨(hlift b t x₁).1.trans
          ((eval E Γ b ((τ.comp σ).extend t)).monotone (hm.monotone (hh v).1)),
        ((r _ b ((τ.comp σ).extend t)).monotone (hm.monotone (hh v).2)).trans
          (hlift b t (eval E Γ (v.subst τ) σ ρ)).2⟩
  · intro c h m k e τ σ ρ ht
    simp only [Pi.ωSup_apply, ContinuousHom.ωSup_def, ContinuousHom.ωSup_apply, ωSup_le_iff]
    exact ⟨fun i => (h i e τ σ ρ ht).1, fun i => (h i e τ σ ρ ht).2⟩

theorem eval_rename (e : Expr ζ ℓ m) (ξ : Ren m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) :
    eval E Γ (e.rename ξ) σ ρ = eval E Γ e (σ.precomp ξ) (ρ ∘ ξ) := by
  let P {m k : Nat} (τ : Subst ζ ℓ m k) : Prop := ∃ ξ : Ren m k, τ = fun i => .var (ξ i)
  have hl {m k : Nat} {τ : Subst ζ ℓ m k} (hτ : P τ) : P τ.lift := by
    obtain ⟨ξ', rfl⟩ := hτ
    exact ⟨ξ'.lift, Subst.lift_vars ξ'⟩
  have hv {m k : Nat} {τ : Subst ζ ℓ m k} (hτ : P τ)
      (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
      (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
        Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x := by
    obtain ⟨ξ', rfl⟩ := hτ
    rw [Subst.lift_vars]
    funext i
    cases i using Fin.lastCases <;> simp [eval_eq, evaluate]
  let τ : Subst ζ ℓ m k := fun i => .var (ξ i)
  have h := eval_subst_of_lift E Γ P hl hv e τ σ ρ ⟨ξ, rfl⟩
  have hρ : (fun i => eval E Γ (τ i) σ ρ) = ρ ∘ ξ := by
    funext i
    exact eval_eq E Γ (τ i) σ ρ
  rw [show e.rename ξ = e.subst τ from (Expr.subst_vars ξ e).symm, h, hρ]
  rfl

theorem eval_wk (e : Expr ζ ℓ m) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    eval E Γ e.wk (σ.extend t) (Fin.snoc ρ x) = eval E Γ e σ ρ := by
  rw [Expr.wk, Expr.wkFrom, eval_rename]
  have h : (σ.extend t).precomp (Ren.wkFrom m) = σ := by
    funext v
    simp [Subst.precomp, v.isLt]
  rw [h]
  apply congrArg (eval E Γ e σ)
  funext v
  simp [v.isLt]

theorem lift_valuation (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    (fun i => eval E Γ (τ.lift i) (σ.extend t) (Fin.snoc ρ x)) =
      Fin.snoc (fun i => eval E Γ (τ i) σ ρ) x := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [eval_eq E Γ (.var _), evaluate]
  | cast => simp [eval_wk]

theorem eval_subst (e : Expr ζ ℓ m) (τ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) :
    eval E Γ (e.subst τ) σ ρ = eval E Γ e (τ.comp σ) (fun i => eval E Γ (τ i) σ ρ) :=
  eval_subst_of_lift E Γ (fun _ => True) (fun _ => trivial)
    (fun _ => lift_valuation E Γ _) e τ σ ρ trivial

@[simp] theorem eval_id (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) (i : Var m) :
    eval E Γ (Subst.id i) σ ρ = ρ i :=
  eval_eq ..

theorem eval_inst (e : Expr ζ ℓ (m + 1)) (t : Expr ζ ℓ m)
    (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ (e.inst t) σ ρ = eval E Γ e (σ.extend (t.subst σ)) (Fin.snoc ρ (eval E Γ t σ ρ)) := by
  rw [Expr.inst, eval_subst]
  apply congrArg₂ (fun σ ρ => eval E Γ e σ ρ)
  · exact Fin.comp_snoc (Expr.subst σ) Subst.id t
  · simpa [Function.comp_def, Subst.extend] using Fin.comp_snoc (fun a => eval E Γ a σ ρ) Subst.id t

theorem eval_closed (e : Expr ζ ℓ 0) (σ : Subst ζ ℓ m n) (ρ : Val ζ ℓ n m) :
    eval E Γ e.wkClosed σ ρ = eval E Γ e Fin.elim0 ⊥ := by
  rw [← Expr.subst_closed e Fin.elim0, eval_subst]
  exact congrArg₂ (fun σ ρ => eval E Γ e σ ρ) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end Metalean
