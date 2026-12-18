/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Inductive
public import Metalean.SetSemantics.Interpretation

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {F : Eliminator ζ 0 n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nrecFields}

theorem Inductive.Sound.ind {a₁ a₂ : IndArgs ζ 0 n ι} {is₁ is₂}
    (h : Inductive.Sound E ε a₁.head a₁.levels) (hγ : ε[![]] ⊨ γ : Γ)
    (hh : a₁.head = a₂.head) (hl : a₁.levels = a₂.levels)
    (hp : ∀ p, ε[γ] ⊨ a₁.params p ≡ a₂.params p :
      (E.get a₁.head).block.paramType a₁.levels a₁.params p)
    (ha : ∀ i δ, ε[![]] ⊨ δ : (Γ ++ (E.get a₁.head).block.inputTele a₁.levels a₁.params i) →
      ε[δ] ⊨ a₁.inputs i ≡ a₂.inputs i : .sort ((E.get a₁.head).block.inputLevels i){a₁.levels})
    (hi : ∀ i, ε[γ] ⊨ is₁ i ≡ is₂ i :
      (E.get a₁.head).block.indexType a₁.levels s a₁.params is₁ i) :
    ε[γ] ⊨ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (E.get a₁.head).block.level{a₁.levels} := by
  have hp₁ := SemCtx.params (I := (E.get a₁.head).block) (ls := a₁.levels) (ps := a₁.params)
    fun p => (hp p).mem
  have ha₁ := SmallInputs.denote (a := a₁) hγ hp₁ fun i δ hδ => (ha i δ hδ).mem
  constructor
  · simp only [IndArgs.ind, Expr.denote, ← hh, ← hl, ← funext fun p => (hp p).eq,
      ← funext fun i => (hi i).eq]
    have he (i) (xs : Slots (ι.arity i))
        (hx : (Ctx.domains ε ![] (E.get a₁.head).block.params{a₁.levels}
          ((E.get a₁.head).block.inputs i){a₁.levels} (ε[γ]⟦a₁.params ·⟧)).Fits xs) :
        a₁.denoteInputs ε ![] γ i xs = a₂.denoteInputs ε ![] γ i xs := by
      have hδ := SemCtx.substN (Δ := ((E.get a₁.head).block.inputs i){a₁.levels})
        a₁.params rfl hp₁ hγ hx
      unfold IndArgs.denoteInputs
      rw [(ha i _ hδ).eq]
    exact ZFSet.ext fun _ => ⟨fun hx => h.regular.mono hp₁ (fun i xs hx => (he i xs hx).le) _ hx,
      fun hx => h.regular.mono hp₁ (fun i xs hx => (he i xs hx).ge) _ hx⟩
  · exact h.small hp₁ ha₁ _

theorem Ctor.recursive_mem {C : Ctor ζ ι s c}
    {fds : Subst ζ 0 (ι.ctors s c).nfields n} {recFds : Subst ζ 0 (ι.ctors s c).nrecFields n}
    (hr : ∀ j, ε[γ]⟦recFds j⟧ ∈ ε[γ]⟦C.recursiveFieldExpr a fds j⟧)
    (j : Fin (ι.ctors s c).nrecFields) :
    ε[γ]⟦recFds j⟧ ∈ (C.recursive j){a.levels}.values ε ![] (a.denote ε ![] γ)
      (a.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦a.params ·⟧) (ε[γ]⟦fds ·⟧)) := by
  have h : ε[γ]⟦recFds j⟧ ∈ {x | x ∈ ε[γ]⟦C.recursiveFieldExpr a fds j⟧} := hr j
  rw [recursiveFieldExpr, RecField.instantiatedType, RecField.denote_type,
    RecField.values_subst, Fin.append_comp] at h
  exact h

theorem Inductive.Sound.ctor {a₁ a₂ : IndArgs ζ 0 n ι} {fds₁ fds₂ recFds₁ recFds₂}
    (h : Inductive.Sound E ε a₁.head a₁.levels) (hh : a₁.head = a₂.head)
    (hl : a₁.levels = a₂.levels)
    (hp : ε[![]] ⊨ (ε[γ]⟦a₁.params ·⟧) : (E.get a₁.head).block.params{a₁.levels})
    (ha : SmallInputs ε (E.get a₁.head).block a₁.levels (ε[γ]⟦a₁.params ·⟧) (a₁.denoteInputs ε ![] γ))
    (hf : ∀ f, ε[γ] ⊨ fds₁ f ≡ fds₂ f :
      ((E.get a₁.head).block.ctors s c).ordinaryFieldExpr a₁.levels a₁.params fds₁ f)
    (hr : ∀ j, ε[γ] ⊨ recFds₁ j ≡ recFds₂ j :
      ((E.get a₁.head).block.ctors s c).recursiveFieldExpr a₁ fds₁ j) :
    ε[γ] ⊨ a₁.ctor s c fds₁ recFds₁ ≡ a₂.ctor s c fds₂ recFds₂ :
      a₁.ind s (((E.get a₁.head).block.ctors s c).targetIndex a₁.levels a₁.params fds₁) := by
  constructor
  · simp only [IndArgs.ctor, Expr.denote, hh, hl, funext fun f => (hf f).eq, funext fun j => (hr j).eq]
  · simp only [IndArgs.ctor, IndArgs.ind, Expr.denote, h.regular.level,
      Ctor.targetIndex, Expr.denote_subst, Fin.append_comp]
    exact h.mem hp ha (SemCtx.ordinary hp fun f => (hf f).mem) (Ctor.recursive_mem fun j => (hr j).mem)

theorem Eliminator.field_values (E : Env ζ) (F : Eliminator ζ 0 n ι)
    (fs : Slots (ι.ctors s c).nfields) (j : Fin (ι.ctors s c).nrecFields) :
    {x | x ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧} =
      (((E.get F.args.head).block.ctors s c).recursive j){F.args.levels}.values ε ![]
        (F.args.denote ε ![] γ) (F.args.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦F.args.params ·⟧) fs) := by
  rw [field, RecField.interpret_type, RecField.denote_type]
  change ((F.args.recField E s c j).values ε ![]
    ((F.args.subst (Subst.wkN _)).denote ε ![] (Fin.append γ fs))
    ((F.args.subst (Subst.wkN _)).denoteInputs ε ![] (Fin.append γ fs)) (Fin.append γ fs)) = _
  simp [IndArgs.recField, Expr.denote_substLiftN, Subst.wkN, Expr.denote]

theorem Eliminator.field_value (E : Env ζ) (F : Eliminator ζ 0 n ι)
    (fs : Slots (ι.ctors s c).nfields) (j : Fin (ι.ctors s c).nrecFields) (x : ZFSet) :
    ε[Fin.snoc (Fin.append γ fs) x]⟦(F.field E s c j).value⟧ =
      (((E.get F.args.head).block.ctors s c).recursive j){F.args.levels}.hyp ε ![]
        (F.denote ε ![] γ) (F.denoteSections ε ![] γ) (Fin.append (ε[γ]⟦F.args.params ·⟧) fs)
        (F.denoteChoices ε ![] γ s c j fs) x := by
  simp [field, RecField.denote_interpret, IndArgs.recField, Expr.denote_substLiftN, Subst.wkN,
    Expr.denote, denoteChoices]

theorem Inductive.Sound.iota {fds recFds} (h : Inductive.Sound E ε F.args.head F.args.levels)
    (hl : (E.get F.args.head).block.LargeElim E)
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (ha : SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ))
    (hf : ∀ f, ε[γ]⟦fds f⟧ ∈ ε[γ]⟦((E.get F.args.head).block.ctors s c).ordinaryFieldExpr
      F.args.levels F.args.params fds f⟧)
    (hr : ∀ j, ε[γ]⟦recFds j⟧ ∈ ε[γ]⟦((E.get F.args.head).block.ctors s c).recursiveFieldExpr
      F.args fds j⟧) :
    ε[γ]⟦F.iotaLhs E s c fds recFds⟧ = ε[γ]⟦F.iotaRhs E s c fds recFds⟧ := by
  have he := h.run_eq hp ha (SemCtx.ordinary hp hf) (Ctor.recursive_mem hr)
    (F.denoteSections ε ![] γ) (ε[γ]⟦F.minor · ·⟧) (F.denoteChoices ε ![] γ)
  have hd : ¬ ((E.get F.args.head).block.level{F.args.levels}.eval ![] = 0 ∧
      ¬ (E.get F.args.head).block.Subsingleton E) := fun h => h.2 (hl.subsingleton h.1)
  simp only [StrongInductiveModel.result, ite_eq_right hd] at he
  simp only [Eliminator.iotaLhs, Eliminator.apply, Eliminator.targetIndices, IndArgs.ctor,
    Expr.denote, Ctor.targetIndex, Expr.denote_subst, Fin.append_comp, h.regular.level,
    Eliminator.iotaRhs, Expr.denote_apps, Fin.interleave_comp]
  refine he.trans ?_
  congr 2
  funext j
  refine (Eliminator.field_value (ε := ε) (γ := γ) E F (ε[γ]⟦fds ·⟧) j ε[γ]⟦recFds j⟧).symm.trans ?_
  simp [Eliminator.iotaIH, Lifting.subst, Expr.denote_substLift, Fin.append_comp, Subst.id, Expr.denote]

end Metalean
