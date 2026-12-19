/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Block
public import Metalean.SetSemantics.Interpretation
public import Metalean.SetSemantics.Lifting

import Metalean.Syntax.Structure.Projection

public section

universe u

namespace Metalean

open ZFSet

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {γ : Slots.{u} n} {F : Eliminator ζ 0 n ι} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {fs : Slots.{u} (ι.ctors s c).nfields} {rs ys : Slots.{u} (ι.ctors s c).nrecFields}

theorem Ctx.proj_mem_substN {m k : Nat} {Δ : Ctx ζ 0 m (m + k)} {Γ : Ctx ζ 0 0 m}
    {ps : Subst ζ 0 m n} {xs : Slots k} (hp : ε[![]] ⊨ (ε[γ]⟦ps ·⟧) : Γ)
    (hx : (Ctx.domains ε ![] Γ Δ (ε[γ]⟦ps ·⟧)).Fits xs) (i : Fin k) :
    xs i ∈ ε[Fin.append γ (fun j => xs (j.castLE i.isLt.le))]⟦(Δ.substN ps k).proj i⟧ := by
  rw [Ctx.proj_eq_entry, Ctx.entry_substN ps k Δ i.val (by omega) (by omega) (by omega) (by omega),
    Expr.denote_substLiftN_append, ← Ctx.proj_eq_entry i Δ]
  simpa [Ctx.domains, hp] using hx i

theorem Eliminator.motive_mem
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    {is : Slots (ι.nindices s)} {x : ZFSet}
    (hi : (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.indices s){F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits is)
    (hx : x ∈ F.args.denote ε ![] γ ⟨s, is⟩)
    (hm : ε[γ]⟦F.motive s⟧ ∈ ε[γ]⟦F.motiveType s E⟧) :
    ι.applyMotive (ε[γ]⟦F.motive ·⟧) ⟨s, is⟩ x ∈ S_ (F.level.eval ![]) := by
  let Δ := (E.get F.args.head).block.indexTele F.args.levels s F.args.params
  let a := F.args.subst (Subst.wkN (ι.nindices s))
  let A := a.ind s (Expr.boundVars n (ι.nindices s) 0)
  change ε[γ]⟦F.motive s⟧ ∈ ε[γ]⟦Δ.pi (.forallE A (.sort F.level))⟧ at hm
  have h := Ctx.apps_mem Δ (xs := is) hm (Ctx.proj_mem_substN hp hi)
  have hx' : x ∈ ε[Fin.append γ is]⟦A⟧ := by
    simpa [A, a, IndArgs.ind, IndArgs.subst, IndArgs.denote, IndArgs.denoteInputs,
      Subst.comp, Subst.wkN, Expr.boundVars, Expr.denote, Expr.denote_substLiftN] using! hx
  exact Aczel.app_mem h hx'

theorem Eliminator.case_mem
    (hp : ε[![]] ⊨ (ε[γ]⟦F.args.params ·⟧) : (E.get F.args.head).block.params{F.args.levels})
    (hf : (Ctx.domains ε ![] (E.get F.args.head).block.params{F.args.levels}
      ((E.get F.args.head).block.ctors s c).ordinaryTele{F.args.levels} (ε[γ]⟦F.args.params ·⟧)).Fits fs)
    (hr : ∀ j, rs j ∈ ε[Fin.append γ fs]⟦(F.field E s c j).type⟧)
    (hy : ∀ j, ys j ∈ ε[Fin.snoc (Fin.append γ fs) (rs j)]⟦(F.field E s c j).predicate⟧)
    (hm : ε[γ]⟦F.minor s c⟧ ∈ ε[γ]⟦F.caseFnType E s c⟧) :
    Aczel.apps (Aczel.apps ε[γ]⟦F.minor s c⟧ fs) (Fin.interleave rs ys) ∈
      ι.applyMotive (ε[γ]⟦F.motive ·⟧)
        ⟨s, fun i => ε[Fin.append (ε[γ]⟦F.args.params ·⟧) fs]⟦
          (((E.get F.args.head).block.ctors s c).targetIndices i){F.args.levels}⟧⟩
        (propVal (ε.get F.args.head F.args.levels).level (entryValue s c fs rs)) := by
  let Δ := ((E.get F.args.head).block.ctors s c).ordinaryFieldTele F.args.levels F.args.params
  let Θ := Lifting.tele (F.field E s c)
  change ε[γ]⟦F.minor s c⟧ ∈ ε[γ]⟦(Δ ++ Θ).pi (F.caseType E s c)⟧ at hm
  rw [Ctx.pi, Tele.foldr_append] at hm
  have h := Ctx.apps_mem Δ (xs := fs) hm (Ctx.proj_mem_substN hp hf)
  have h' := Lifting.apps_mem (F.field E s c) h hr hy
  have hrs (j : Fin (ι.ctors s c).nrecFields) :
      ε[Fin.append (Fin.append γ fs) (Fin.interleave rs ys)]⟦(ι.ctors s c).caseRecursive j⟧ = rs j := by
    change Fin.append (Fin.append γ fs) (Fin.interleave rs ys)
      (Fin.natAdd (n + (ι.ctors s c).nfields) ⟨2 * j.val, by omega⟩) = rs j
    rw [Fin.append_right, Fin.interleave_left]
  simpa [Eliminator.caseType, Eliminator.iotaType, Eliminator.targetIndices, Ctor.targetIndex,
    CtorSig.caseOrdinary, Expr.boundVars, IndArgs.ctor, Eliminator.subst,
    IndArgs.subst, Subst.comp, Subst.wkN, Expr.denote, Fin.append_comp, IndSig.applyMotive, hrs] using! h'

end Metalean
