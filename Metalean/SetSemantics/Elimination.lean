/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Case
public import Metalean.SetSemantics.Choice
public import Metalean.SetSemantics.Constructor
public import Metalean.SetSemantics.Fibre

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {F : Eliminator ζ 0 n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nrecFields}

theorem SmallInputs.mono {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0}
    {ps : Slots ι.nparams} {as₁ as₂ : ι.Inputs} (h : SmallInputs ε I ls ps as₁)
    (ha : as₂ ≤ as₁) :
    SmallInputs ε I ls ps as₂ := by
  constructor
  intro i xs hx
  have ⟨A, hA, he⟩ := h.small i xs hx
  have hs : as₂ i xs ⊆ {x | x ∈ A} := he ▸ ha i xs
  let B := A.sep (fun x => x ∈ as₂ i xs)
  have hb : B ⊆ A := fun _ h => (mem_sep.mp h).1
  refine ⟨B, ?_, Set.ext fun x => ⟨fun hx => mem_sep.mpr ⟨hs hx, hx⟩, fun hx => (mem_sep.mp hx).2⟩⟩
  cases hl : (I.inputLevels i){ls}.eval ![] with
  | zero =>
    rw [hl] at hA
    exact mem_powerset.mpr fun _ hx => mem_powerset.mp hA (hb hx)
  | succ k =>
    rw [hl] at hA
    exact mem_type_of_subset hA hb

variable {as : ι.Inputs.{u}} {hs : ι.Sections.{u}}

theorem Inductive.Sound.run (h : Inductive.Sound E ε F.args.head F.args.levels)
    (hγ : ε[![]] ⊨ γ : Γ)
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (ha : SmallInputs ε (E.get F.args.head).block F.args.levels (ε[γ]⟦F.args.params ·⟧)
      (F.args.denoteInputs ε ![] γ))
    (hb : as ≤ F.args.denoteInputs ε ![] γ)
    (hh : ∀ i xs, (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.inputs i){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits xs →
      ∀ x ∈ as i xs, F.denoteSections ε ![] γ i xs x = hs i xs x ∧
      F.denoteSections ε ![] γ i xs x ∈ ε[Fin.snoc (Fin.append γ xs) x]⟦F.predicates i⟧)
    (hl : (E.get F.args.head).block.RecAllowed E F.level)
    (hm : ∀ s, ε[γ]⟦F.motive s⟧ ∈ ε[γ]⟦F.motiveType s E⟧)
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {qs : (s : Fin ι.nsorts) → (c : Fin (ι.nctors s)) → (j : Fin (ι.ctors s c).nrecFields) →
      FieldElim ζ 0 (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (hc : ∀ s c, ε[γ] ⊨ F.minor s c ≡ mins s c : F.caseFnType E s c)
    (hq : ∀ s c j, SemChoiceEq E ε
      (Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params)
      (F.subst (Subst.wkN _)) (F.args.recField E s c j) (F.choices s c j) (qs s c j))
    (key : ι.Key) (x : ZFSet)
    (hx : x ∈ (ε.get F.args.head F.args.levels).block (ε[γ]⟦F.args.params ·⟧) as key) :
    F.denote ε ![] γ key x =
      (ε.get F.args.head F.args.levels).run (ε[γ]⟦F.args.params ·⟧) hs (ε[γ]⟦mins · ·⟧)
        (fun s c j fs => (qs s c j).denote ε ![] (Fin.append γ fs)) key x ∧
    F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x := by
  let I := (E.get F.args.head).block
  let J := ε.get F.args.head F.args.levels
  let ps : Slots ι.nparams := (ε[γ]⟦F.args.params ·⟧)
  let qs₂ : ι.Choices := fun s c j fs => (qs s c j).denote ε ![] (Fin.append γ fs)
  let r₂ := J.run ps hs (ε[γ]⟦mins · ·⟧) qs₂
  let P (key : ι.Key) (x : ZFSet) : Prop :=
    F.denote ε ![] γ key x = r₂ key x ∧
    F.denote ε ![] γ key x ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key x
  apply h.induction hp (ha.mono hb) P _ key x hx
  intro s c fs rs hf hr
  let X (key : ι.Key) : Set ZFSet := {x ∈ J.block ps as key | P key x}
  let fd (j : Fin (ι.ctors s c).nrecFields) := ((I.ctors s c).recursive j){F.args.levels}
  let ys (j : Fin (ι.ctors s c).nrecFields) := ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).value⟧
  let key' : ι.Key := ⟨s, fun i => ε[Fin.append ps fs]⟦((I.ctors s c).targetIndices i){F.args.levels}⟧⟩
  let x' := propVal (I.level{F.args.levels}.eval ![]) (entryValue s c fs rs)
  have hX : X ≤ (fun key => {x | x ∈ J.block ps as key}) := fun _ _ hx => hx.1
  have hD : X ≤ F.args.denote ε ![] γ := fun key x hx => J.block_mono ps hb key (hX key hx)
  have hr' (j : Fin (ι.ctors s c).nrecFields) :=
    (fd j).values_mono hX le_rfl (hr j)
  have htypes (j : Fin (ι.ctors s c).nrecFields) :
      rs j ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧ := by
    change rs j ∈ {x | x ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧}
    rw [F.field_values E fs j]
    exact (fd j).values_mono hD hb (hr j)
  have hγ' : ε[![]] ⊨ Fin.append γ fs :
      (Γ ++ (I.ctors s c).ordinaryFieldTele F.args.levels F.args.params) :=
    SemCtx.substN F.args.params rfl hp hγ hf
  have hσ : (ε[Fin.append γ fs]⟦F.args.params.liftN (ι.ctors s c).nfields ·⟧) = Fin.append ps fs := by
    rw [Expr.denote_substLiftN]
    simp [ps]
  have hys (j : Fin (ι.ctors s c).nrecFields) :
      ys j = (fd j).hyp ε ![] r₂ hs (Fin.append ps fs) (qs₂ s c j fs) (rs j) ∧
      ys j ∈ ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).predicate⟧ := by
    have hfield : SemField E ε I F.args.levels ps (Fin.append γ fs) (F.args.recField E s c j) :=
      (h.semField hp hf j).subst _ hσ
    have hval : rs j ∈ (F.args.recField E s c j).values ε ![] X as (Fin.append γ fs) := by
      rw [IndArgs.recField, RecField.values_subst, hσ]
      exact hr j
    have he := (hq s c j).subst (Subst.denote_wkN γ fs)
      hγ' hp ha hfield hD hb (fun _ _ hx => hx.2) hh _ hval
    simpa [ys, fd, qs₂, Eliminator.field, IndArgs.recField, hσ] using he
  let ys₁ (j : Fin (ι.ctors s c).nrecFields) := (fd j).hyp ε ![] (F.denote ε ![] γ)
    (F.denoteSections ε ![] γ) (Fin.append ps fs) (F.denoteChoices ε ![] γ s c j fs) (rs j)
  let ys₂ (j : Fin (ι.ctors s c).nrecFields) := (fd j).hyp ε ![] r₂ hs
    (Fin.append ps fs) (qs₂ s c j fs) (rs j)
  have hy₁ : ys₁ = ys := funext fun j => (F.field_value E fs j (rs j)).symm
  have hy₂ : ys₂ = ys := funext fun j => (hys j).1.symm
  let v := Aczel.apps (Aczel.apps ε[γ]⟦F.minor s c⟧ fs) (Fin.interleave rs ys)
  have hv₁ : F.denote ε ![] γ key' x' = StrongInductiveModel.result (E := E) (I := I) (ls := F.args.levels) v := by
    have he : F.denote ε ![] γ key' x' =
        StrongInductiveModel.result
          (Aczel.apps (Aczel.apps ε[γ]⟦F.minor s c⟧ fs) (Fin.interleave rs ys₁)) :=
      h.run_eq hp (ha.mono hb) hf hr' (F.denoteSections ε ![] γ)
        (ε[γ]⟦F.minor · ·⟧) (F.denoteChoices ε ![] γ)
    rw [hy₁] at he
    exact he
  have hv₂ : r₂ key' x' = StrongInductiveModel.result (E := E) (I := I) (ls := F.args.levels) v := by
    have he : r₂ key' x' =
        StrongInductiveModel.result
          (Aczel.apps (Aczel.apps ε[γ]⟦mins s c⟧ fs) (Fin.interleave rs ys₂)) :=
      h.run_eq hp (ha.mono hb) hf hr' hs (ε[γ]⟦mins · ·⟧) qs₂
    rw [hy₂, ← (hc s c).eq] at he
    exact he
  have hcase : v ∈ ι.applyMotive (ε[γ]⟦F.motive ·⟧) key' x' := by
    have he := Eliminator.case_mem hp hf htypes (fun j => (hys j).2) (hc s c).mem
    rw [h.regular.level] at he
    exact he
  change P key' x'
  constructor
  · exact hv₁.trans hv₂.symm
  · rw [hv₁, StrongInductiveModel.result]
    by_cases hz : I.level{F.args.levels}.eval ![] = 0 ∧ ¬ I.Subsingleton E
    · rw [ite_eq_left hz]
      have hl₀ : F.level = .zero := hl.resolve_left (fun hl' => hz.2 (hl'.subsingleton hz.1))
      have hx' : x' ∈ F.args.denote ε ![] γ key' :=
        J.block_mono ps hb key' (h.mem hp (ha.mono hb) hf hr')
      have ht := Eliminator.motive_mem hp (h.target hp hf) hx' (hm s)
      rw [hl₀, Level.eval_zero] at ht
      rw [eq_verum_of_mem ht hcase]
      exact proof_mem_verum
    · rw [ite_eq_right hz]
      exact hcase

end Metalean
