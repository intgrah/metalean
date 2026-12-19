/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Choice

import Metalean.Typing.InstLevel
import Metalean.Typing.Substitution

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {ι : IndSig} {b : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
  {c : Fin (ι.nctors s)} {ps : Fin ι.nparams → Form E ℓ n .normal}
  {as : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
  {is : Subst ζ ℓ (ι.nindices s) n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
  {a : Expr ζ ℓ n} {x : Form E ℓ n .normal} {y : Form E ℓ n .neutral}

private theorem Read.choice {F : Eliminator ζ ℓ n ι}
    {j : Fin (ι.ctors s c).nrecFields} {q : Form.Choice E ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (hE : EnvWF E) (hσ : Extension E Γ Δ σ)
    (hp : ∀ p, Read Γ (F.args.params p)
      ((E.get F.args.head).block.paramType F.args.levels F.args.params p) (ps p))
    (hq : ChoiceRead E
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.recField E s c j) (F.choices s c j) q) :
    let C := (E.get F.args.head).block.ctors s c
    let qs := fun Θ p => ((ps p).rename hσ.index).denote Θ
    let y := q.rename (Ren.liftN hσ.index _)
    let Ω := fun Θ => C.ordinaryFieldTele F.args.levels (qs Θ)
    let d := fun Θ => (C.recursive j){F.args.levels}.subst (Subst.liftN (qs Θ) _)
    ChoiceNormal (Δ ++ Ω Δ) (d Δ) y ∧
    ∀ {Θ : Ctx ζ ℓ 0 m}, E[Θ] ⊢ Subst.id ⊣ Δ →
    ∀ G : Eliminator ζ ℓ (m + (ι.ctors s c).nfields) ι,
    ChoiceEq E (Θ ++ C.ordinaryFieldTele F.args.levels (F.args.params.comp σ))
      ((F.subst σ).subst (Subst.wkN _)) G
      ((F.args.subst σ).recField E s c j) (d Θ)
      ((F.subst σ).choices s c j) (y.denote (Θ ++ Ω Θ) (d Θ)) := by
  intro C qs y Ω d
  have hB := (hE.entryWF F.args.head).block
  have hC := hB.ctors s c
  have h₀ := hB.paramClosedWF F.args.levels
  have hΞ := hC.ordinaryCtx hB
  have hΦ := hC.ordinaryTele F.args.levels
  have hp' {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :
      E[Θ] ⊢ F.args.params.comp σ ≡ qs Θ ⊣ (E.get F.args.head).block.params{F.args.levels} :=
    Inductive.paramSubstEq (Read.params hσ hp hτ)
  let Ψ := C.ordinaryFieldTele F.args.levels (F.args.params.comp σ)
  have hΨ : TeleWF E (fun _ => True) Δ Ψ := hΦ.substitution (hp' (.id hσ.target)).left
  let w := hσ.liftN (C.ordinaryFieldTele F.args.levels F.args.params) (by
    rw [Ctor.ordinaryFieldTele_subst]
    exact hΨ.appendCtxWF hσ.target)
  have hΩ : TeleWF E (fun _ => True) Δ (Ω Δ) :=
    hΦ.substitution ((hp' (.id hσ.target)).symm h₀).left
  have hv {Θ : Ctx ζ ℓ 0 m} (hτ : E[Θ] ⊢ Subst.id ⊣ Δ) :=
    (hΦ.substN_congr h₀ (hp' hτ)).append_id hτ.id_of_id hτ.id_of_id
  let w' := w.conv (hΩ.appendCtxWF hσ.target) (by
    rw [Ctor.ordinaryFieldTele_subst]
    exact (hv (.id hσ.target)).2)
  constructor
  · apply hq.normal
      hE w' hΞ (hC.recursive j) rfl
    rw [Ctx.instL_append, Subst.liftN_comp]
    exact ((hp' (.id hσ.target)).symm h₀).liftN hΦ
  · intro Θ hτ G
    have he := hq.sound G
      hE w hΞ (hC.recursive j) rfl
      (by
        rw [Ctx.instL_append, Subst.liftN_comp, Ctor.ordinaryFieldTele_subst]
        exact (hp' (.id hσ.target)).left.liftN hΦ)
      (by rw [Ctx.instL_append, Subst.liftN_comp]; exact (hp' hτ).liftN hΦ)
      (by rw [Ctor.ordinaryFieldTele_subst]; exact hτ.append_id hΨ)
      (hv hτ).2 (hv hτ).1
    rw [Eliminator.wkN_subst, RecField.subst_subst, Subst.liftN_comp] at he
    exact he

theorem Read.recr {F : Eliminator ζ ℓ n ι}
    {preds sections : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i + 1) .normal}
    {ms : Fin ι.nsorts → Form E ℓ n .normal}
    {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Form E ℓ n .normal}
    {qs : (t : Fin ι.nsorts) → (c : Fin (ι.nctors t)) → (j : Fin (ι.ctors t c).nrecFields) →
      Form.Choice E ℓ (n + (ι.ctors t c).nfields) (ι.fields t c j)}
    (hE : EnvWF E) (hu : F.level ≠ .zero) (hl : (E.get F.args.head).block.LargeElim E)
    (hp : ∀ p, Read Γ (F.args.params p)
      ((E.get F.args.head).block.paramType F.args.levels F.args.params p) (ps p))
    (ha : ∀ i, Read (Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i)
      (F.args.inputs i) (.sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) (as i))
    (hP : ∀ i, Read ((Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)) (F.predicates i) (.sort (F.predLevels i)) (preds i))
    (hh : ∀ i, Read ((Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i).snoc
      (F.args.inputs i)) (F.sections i) (F.predicates i) (sections i))
    (hm : ∀ t, Read Γ (F.motive t) (F.motiveType t E) (ms t))
    (hc : ∀ t c, Read Γ (F.minor t c) (F.caseFnType E t c) (cs t c))
    (hq : ∀ t c j, ChoiceRead E
      (Γ ++ ((E.get F.args.head).block.ctors t c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.recField E t c j) (F.choices t c j) (qs t c j))
    (hi : ∀ i, Read Γ (is i)
      ((E.get F.args.head).block.indexType F.args.levels s F.args.params is i) (is' i))
    (hx : Read Γ a (F.args.ind s is) x)
    (hs : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ} (hσ : Extension E Γ Δ σ),
      Scrutinee Δ F.args.head s F.args.levels (fun p => (ps p).rename hσ.index)
        (fun i => (as i).rename (Ren.liftN hσ.index _))
        (fun i => (is' i).rename hσ.index) (x.rename hσ.index)) :
    Read Γ (F.apply s is a) (Inductive.motiveResult (F.motive s) is a)
      (.recr F.args.head s F.args.levels ps as F.predLevels preds sections ⟨F.level, ms, cs, qs⟩ is' x) := by
  refine ⟨fun {m Δ σ} hσ => ?_⟩
  have ha' := Read.input hE hp ha hσ
  have hq' t c j := Read.choice hE hσ hp (hq t c j)
  refine ⟨.recr hu hl (fun p => ((hp p).atExt hσ).1) (fun i => (ha' i).1.1)
    (fun i => ((ha' i).2 (hP i)).1) (fun i => ((ha' i).2 (hh i)).1)
    (fun t => ((hm t).atExt hσ).1) (fun t c => ((hc t c).atExt hσ).1)
    (fun t c j => (hq' t c j).1) (fun i => ((hi i).atExt hσ).1) (hx.atExt hσ).1 (hs hσ),
    ⟨fun {Θ} hτ => ?_⟩⟩
  let qs₀ := fun p => ((ps p).rename hσ.index).denote Θ
  let Ξ i := Θ ++ (E.get F.args.head).block.inputTele F.args.levels qs₀ i
  let bs i := ((as i).rename (Ren.liftN hσ.index _)).denote (Ξ i)
  let G : Eliminator ζ ℓ m ι :=
    ⟨⟨F.args.head, F.args.levels, qs₀, bs⟩, F.predLevels,
      (fun i => ((preds i).rename (Ren.lift (Ren.liftN hσ.index _))).denote ((Ξ i).snoc (bs i))),
      (fun i => ((sections i).rename (Ren.lift (Ren.liftN hσ.index _))).denote ((Ξ i).snoc (bs i))),
      F.level, (fun t => ((ms t).rename hσ.index).denote Θ),
      (fun t c => ((cs t c).rename hσ.index).denote Θ),
      fun t c j =>
        let C := (E.get F.args.head).block.ctors t c
        ((qs t c j).rename (Ren.liftN hσ.index _)).denote (Θ ++ C.ordinaryFieldTele F.args.levels qs₀)
          ((C.recursive j){F.args.levels}.subst (Subst.liftN qs₀ _))⟩
  rw [Inductive.motiveResult_subst]
  refine Defeq.recr (F₁ := F.subst σ) (F₂ := G)
    rfl rfl (Read.params hσ hp hτ)
    (fun i => (ha' i).1.2 hτ) rfl (fun i => ((ha' i).2 (hP i)).2 hτ)
    (fun i => ((ha' i).2 (hh i)).2 hτ) rfl (.inl hl) (fun t => ?_) (fun t c => ?_)
    (fun t c j => (hq' t c j).2 hτ _) (fun i => ?_) ((hx.atExt hσ).2.sound hτ)
  · simpa using! ((hm t).atExt hσ).2.sound hτ
  · simpa using! ((hc t c).atExt hσ).2.sound hτ
  · simpa using! ((hi i).atExt hσ).2.sound hτ

end Metalean.Normalisation
