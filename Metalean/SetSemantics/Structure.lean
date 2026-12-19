/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Case
public import Metalean.SetSemantics.Constructor

import Metalean.Syntax.Structure.Projection

public section

universe u

namespace Metalean

open ZFSet Inductive

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {Γ : Ctx ζ 0 0 n} {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {F : Eliminator ζ 0 n ι}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fs : Slots.{u} (ι.ctors s c).nfields}
  {rs : Slots.{u} (ι.ctors s c).nrecFields}

theorem Inductive.Sound.cases {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    {ps : Slots ι.nparams} {as : ι.Inputs} {is : Slots (ι.nindices s)} {x : ZFSet}
    (h : Inductive.Sound E ε η ls) (hp : ε[![]] ⊨ ps : (E.get η).block.params{ls})
    (ha : SmallInputs ε (E.get η).block ls ps as)
    (hx : x ∈ (ε.get η ls).block ps as ⟨s, is⟩) :
    ∃ c, ∃ fs : Slots (ι.ctors s c).nfields, ∃ rs : Slots (ι.ctors s c).nrecFields,
      (Ctx.domains ε ![] (E.get η).block.params{ls}
        ((E.get η).block.ctors s c).ordinaryTele{ls} ps).Fits fs ∧
      (∀ j, rs j ∈ (((E.get η).block.ctors s c).recursive j){ls}.values ε ![]
        (fun key => {x | x ∈ (ε.get η ls).block ps as key}) as (Fin.append ps fs)) ∧
      propVal ((E.get η).block.level{ls}.eval ![]) (entryValue s c fs rs) = x := by
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp ha ⊢
  rw [hd] at hx ⊢
  have hp₀ : M.interp[![]] ⊨ ps : I₀.params{ls} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have hblock := M.block_eq hp₀ (ha.of_map pre.sigs hm)
  have ⟨c, fs, rs, hf, hr, hi, he⟩ := M.fibre_cases hx
  simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm]
  simp only [Ctor.map, ← RecField.map_instL, RecField.values_map pre.sigs hm, hblock]
  exact ⟨c, fs, rs, hf, hr, he⟩

theorem Inductive.Sound.projection (h : Inductive.Sound E ε a.head a.levels)
    (hstruct : (E.get a.head).block.IsStructure E s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hf : (Ctx.domains ε ![] (E.get a.head).block.params{a.levels}
      ((E.get a.head).block.ctors s c).ordinaryTele{a.levels} (ε[γ]⟦a.params ·⟧)).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get a.head).block.ctors s c).recursive j){a.levels}.values ε ![]
      (a.denote ε ![] γ) (a.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦a.params ·⟧) fs))
    {maj : Expr ζ 0 n}
    (he : propVal ((E.get a.head).block.level{a.levels}.eval ![]) (entryValue s c fs rs) = ε[γ]⟦maj⟧)
    (l : Level 0) (t : Expr ζ 0 (n + 1))
    (e : Expr ζ 0 (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)) :
    ε[γ]⟦(hstruct.projection a l t e).apply s hstruct.indices maj⟧ =
      ε[Fin.append (Fin.append γ fs) (Fin.interleave rs rs)]⟦e⟧ := by
  let F := hstruct.projection a l t e
  let θ := (ε[γ]⟦a.params ·⟧)
  have hi : (ε[γ]⟦(hstruct.indices : Subst ζ 0 (ι.nindices s) n) ·⟧) =
      (fun i => ε[Fin.append θ fs]⟦(((E.get a.head).block.ctors s c).targetIndices i){a.levels}⟧) :=
    funext hstruct.no_indices.elim
  have hrun := h.run_eq hp ha hf hr (F.denoteSections ε ![] γ)
    (ε[γ]⟦F.minor · ·⟧) (F.denoteChoices ε ![] γ)
  have hn : ¬ ((E.get a.head).block.level{a.levels}.eval ![] = 0 ∧
      ¬ (E.get a.head).block.Subsingleton E) := fun h => h.2 (hstruct.largeElim.subsingleton h.1)
  have hq : F.denoteChoices ε ![] γ = fun _ _ _ _ => .skip := rfl
  simp only [StrongInductiveModel.result, ite_eq_right hn, hq, RecField.hyp_skip, id_eq] at hrun
  change (ε.get a.head a.levels).run θ (F.denoteSections ε ![] γ) (ε[γ]⟦F.minor · ·⟧)
    (F.denoteChoices ε ![] γ) ⟨s, (ε[γ]⟦(hstruct.indices : Subst ζ 0 (ι.nindices s) n) ·⟧)⟩
    ε[γ]⟦maj⟧ = _
  rw [hi, ← he, hq, hrun]
  let Δ := ((E.get a.head).block.ctors s c).ordinaryFieldTele a.levels a.params
  let Θ := Lifting.tele (F.field E s c)
  have hminor : F.minor s c = (Δ ++ Θ).lam e := hstruct.projectionCases_self a l t e
  rw [hminor, Ctx.lam, Tele.foldr_append]
  have ho := Ctx.apps_lam Δ (xs := fs) (Θ.lam e) (Ctx.proj_mem_substN hp hf)
  rw [ho]
  have hfields (j : Fin (ι.ctors s c).nrecFields) :
      rs j ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧ := by
    change rs j ∈ {x | x ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧}
    rw [Eliminator.field_values]
    exact hr j
  have hpred (j : Fin (ι.ctors s c).nrecFields) :
      rs j ∈ ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).predicate⟧ := by
    have hfield : F.field E s c j =
        (a.recField E s c j).skip E (a.subst (Subst.wkN _)) :=
      RecField.interpret_skip E (F.subst (Subst.wkN _)) (a.recField E s c j)
    have he : (F.field E s c j).predicate = (F.field E s c j).type.wk := by rw [hfield]; rfl
    rw [he, Expr.denote_wk]
    exact hfields j
  exact Ctx.apps_lam Θ e (Lifting.interleave_mem (F.field E s c) hfields hpred)

theorem Inductive.Sound.etaStruct {is maj} (h : Inductive.Sound E ε a.head a.levels)
    (hstruct : (E.get a.head).block.IsStructure E s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hm : ε[γ]⟦maj⟧ ∈ ε[γ]⟦a.ind s is⟧) :
    ε[γ]⟦hstruct.rebuildTerm a maj⟧ = ε[γ]⟦maj⟧ := by
  have hm' : ε[γ]⟦maj⟧ ∈ (ε.get a.head a.levels).block (ε[γ]⟦a.params ·⟧)
      (a.denoteInputs ε ![] γ) ⟨s, (ε[γ]⟦is ·⟧)⟩ := hm
  have ⟨c', fs, rs, hf, hr, he⟩ := h.cases hp ha hm'
  have hc := hstruct.ctor_unique c'
  subst c'
  have hfs (f : Fin (ι.ctors s c).nfields) : ε[γ]⟦hstruct.projTerm a f maj⟧ = fs f := by
    rw [hstruct.projTerm_eq_recr, h.projection hstruct hp ha hf hr he]
    simp [CtorSig.caseOrdinary, Expr.boundVars, Expr.denote]
  have hrs (j : Fin (ι.ctors s c).nrecFields) : ε[γ]⟦hstruct.projRecursive a j maj⟧ = rs j := by
    rw [IsStructure.projRecursive, h.projection hstruct hp ha hf hr he]
    change Fin.append (Fin.append γ fs) (Fin.interleave rs rs)
      (Fin.natAdd (n + (ι.ctors s c).nfields) ⟨2 * j.val, by omega⟩) = rs j
    rw [Fin.append_right, Fin.interleave_left]
  simpa [IsStructure.rebuildTerm, IndArgs.ctor, Expr.denote, h.regular.level, hfs, hrs] using he

end Metalean
