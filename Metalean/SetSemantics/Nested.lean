/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Elimination

public section

universe u

namespace Metalean

open ZFSet Inductive

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {F : Eliminator ζ 0 n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nrecFields}

theorem SemChoiceEq.nested {κ : IndArity} {fields t} {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig ι.toIndArity}
    {args : (i : Fin κ.nnestables) → RecField ζ 0 (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ 0 (κ.nindices t) n} {l ms₁ mins₁ mins₂ qs₁ qs₂ es₁ es₂}
    {ms₂ : Fin κ.nsorts → Expr ζ 0 n}
    (hE : ∀ {κ} (η : Head ζ (.inductive κ)) us, Inductive.Sound E ε η us)
    (he : ∀ i, SemChoiceEq E ε (Γ ++ (E.get η).block.inputTele ls ps i)
      (F.subst (Subst.wkN _)) (args i) (es₁ i) (es₂ i))
    (hl : (E.get η).block.RecAllowed E l)
    (hm : ∀ s γ, ε[![]] ⊨ γ : Γ →
      ε[γ] ⊨ ms₁ s ≡ ms₂ s :
        (Eliminator.ofLiftings η ls ps
          (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es₁ i)) ⟨l, ms₁, mins₁, qs₁⟩).motiveType s E)
    (hc : ∀ s c γ, ε[![]] ⊨ γ : Γ →
      ε[γ] ⊨ mins₁ s c ≡ mins₂ s c :
        (Eliminator.ofLiftings η ls ps
          (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es₁ i)) ⟨l, ms₁, mins₁, qs₁⟩).caseFnType E s c)
    (hq : ∀ s c j,
      let G := Eliminator.ofLiftings η ls ps
        (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es₁ i)) ⟨l, ms₁, mins₁, qs₁⟩
      SemChoiceEq E ε (Γ ++ ((E.get η).block.ctors s c).ordinaryFieldTele ls ps)
        (G.subst (Subst.wkN _)) (G.args.recField E s c j) (qs₁ s c j) (qs₂ s c j)) :
    SemChoiceEq E ε Γ F (.nested η ls ps args is)
      (.nested ⟨l, ms₁, mins₁, qs₁⟩ es₁) (.nested ⟨l, ms₂, mins₂, qs₂⟩ es₂) := by
  constructor
  intro γ X as r hs hγ hp ha hf hX has hr hh x hx
  cases hf with
  | nested hps hargs hlevels =>
    let L := fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es₁ i)
    let G := Eliminator.ofLiftings η ls ps L ⟨l, ms₁, mins₁, qs₁⟩
    let bs : (⟨κ, fields⟩ : IndSig).Inputs.{u} :=
      fun i xs => (args i).values ε ![] X as (Fin.append γ xs)
    let gs : (⟨κ, fields⟩ : IndSig).Sections.{u} :=
      fun i xs => (args i).hyp ε ![] r hs (Fin.append γ xs) ((es₂ i).denote ε ![] (Fin.append γ xs))
    have hbs (i) (xs : Slots (κ.arity i)) :
        G.args.denoteInputs ε ![] γ i xs =
          (args i).values ε ![] (F.args.denote ε ![] γ) (F.args.denoteInputs ε ![] γ) (Fin.append γ xs) := by
      change {x | x ∈ ε[Fin.append γ xs]⟦(L i).type⟧} = _
      rw [show (L i).type = (args i).type (F.args.subst (Subst.wkN _)) from
        RecField.interpret_type E (F.subst (Subst.wkN _)) _ _, RecField.denote_type]
      simp [Subst.wkN, Expr.denote]
    have hA : SmallInputs ε (E.get η).block ls (ε[γ]⟦ps ·⟧) (G.args.denoteInputs ε ![] γ) := by
      constructor
      intro i xs hxs
      rw [hbs, ← hlevels i]
      exact (hargs i xs hxs).small hE ha fun key =>
        ⟨_, (hE _ _).small hp ha key, rfl⟩
    have hb : bs ≤ G.args.denoteInputs ε ![] γ := by
      intro i xs
      rw [hbs]
      exact (args i).values_mono hX has
    have h := (hE η ls).run (F := G) (hs := gs) (mins := mins₂) (qs := qs₂)
      hγ hps hA hb (fun i xs hxs y hy =>
        (he i).subst (Subst.denote_wkN γ xs) (SemCtx.substN ps rfl hps hγ hxs)
          hp ha (hargs i xs hxs) hX has hr hh y hy)
      hl (fun s => (hm s γ hγ).mem) (fun s c => hc s c γ hγ) hq ⟨t, (ε[γ]⟦is ·⟧)⟩ x hx
    change ε[γ.snoc x]⟦(Lifting.ofEliminator G t is).value⟧ = _ ∧
      ε[γ.snoc x]⟦(Lifting.ofEliminator G t is).value⟧ ∈ ε[γ.snoc x]⟦(Lifting.ofEliminator G t is).predicate⟧
    rw [Lifting.denote_ofEliminator]
    exact ⟨h.1, by simpa [Lifting.ofEliminator, IndSig.applyMotive, Expr.denote] using h.2⟩

theorem Inductive.Sound.recr {F₁ F₂ : Eliminator ζ 0 n ι} {is₁ is₂ maj₁ maj₂}
    (h : Inductive.Sound E ε F₁.args.head F₁.args.levels) (hγ : ε[![]] ⊨ γ : Γ)
    (hη : F₁.args.head = F₂.args.head) (hl : F₁.args.levels = F₂.args.levels)
    (hp : ε[![]] ⊨ (ε[γ]⟦F₁.args.params ·⟧) : (E.get F₁.args.head).block.params{F₁.args.levels})
    (he : (ε[γ]⟦F₁.args.params ·⟧) = (ε[γ]⟦F₂.args.params ·⟧))
    (ha : SmallInputs ε (E.get F₁.args.head).block F₁.args.levels (ε[γ]⟦F₁.args.params ·⟧)
      (F₁.args.denoteInputs ε ![] γ))
    (hh : ∀ i δ, ε[![]] ⊨ δ : ((Γ ++ (E.get F₁.args.head).block.inputTele F₁.args.levels F₁.args.params i).snoc
      (F₁.args.inputs i)) → ε[δ] ⊨ F₁.sections i ≡ F₂.sections i : F₁.predicates i)
    (hu : (E.get F₁.args.head).block.RecAllowed E F₁.level)
    (hm : ∀ s, ε[γ]⟦F₁.motive s⟧ ∈ ε[γ]⟦F₁.motiveType s E⟧)
    (hc : ∀ s c, ε[γ] ⊨ F₁.minor s c ≡ F₂.minor s c : F₁.caseFnType E s c)
    (hq : ∀ s c j, SemChoiceEq E ε
      (Γ ++ ((E.get F₁.args.head).block.ctors s c).ordinaryFieldTele F₁.args.levels F₁.args.params)
      (F₁.subst (Subst.wkN _)) (F₁.args.recField E s c j) (F₁.choices s c j) (F₂.choices s c j))
    (hi : (ε[γ]⟦is₁ ·⟧) = (ε[γ]⟦is₂ ·⟧))
    (hx : ε[γ] ⊨ maj₁ ≡ maj₂ : F₁.args.ind s is₁) :
    ε[γ] ⊨ F₁.apply s is₁ maj₁ ≡ F₂.apply s is₂ maj₂ : motiveResult (F₁.motive s) is₁ maj₁ := by
  have hy := h.run (F := F₁) (hs := F₂.denoteSections ε ![] γ)
    (mins := F₂.minor) (qs := F₂.choices) hγ hp ha le_rfl (fun i xs hxs x hx => by
      have hδ := SemCtx.substN F₁.args.params rfl hp hγ hxs
      have h := hh i _ (hδ.snoc hx)
      exact ⟨h.eq, h.mem⟩)
    hu hm hc hq ⟨s, (ε[γ]⟦is₁ ·⟧)⟩ ε[γ]⟦maj₁⟧ hx.mem
  constructor
  · refine hy.1.trans ?_
    rw [hη, hl, he, hi, hx.eq]
    rfl
  · simp only [Expr.denote, Expr.denote_apps]
    exact hy.2

end Metalean
