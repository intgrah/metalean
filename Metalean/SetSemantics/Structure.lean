/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Case
public import Metalean.SetSemantics.Constructor

public section

universe u

namespace Metalean

open ZFSet Inductive

variable {ζ : Sigs} {E : Env ζ} {ε : SemEnv.{u} ζ 0} {ι : IndSig} {n : Nat}
  {γ : Slots.{u} n} {a : IndArgs ζ 0 n ι} {maj : Expr ζ 0 n}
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
  have ⟨c, fs, rs, hf, hr, _, he⟩ := M.fibre_cases hx
  simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL, Ctx.domains_map pre.sigs hm]
  simp only [Ctor.map, ← RecField.map_instL, RecField.values_map pre.sigs hm, hblock]
  exact ⟨c, fs, rs, hf, hr, he⟩

private theorem Inductive.Sound.projection_fields_erased
    (h : Inductive.Sound E ε a.head a.levels) (hs : Projectible ι s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hf : (Ctx.domains ε ![] (E.get a.head).block.params{a.levels}
      ((E.get a.head).block.ctors s c).ordinaryTele{a.levels} (ε[γ]⟦a.params ·⟧)).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get a.head).block.ctors s c).recursive j){a.levels}.values ε ![]
      (a.denote ε ![] γ) (a.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦a.params ·⟧) fs))
    (hz : (E.get a.head).block.level{a.levels}.eval ![] = 0) :
    (∀ f, fs f = proof) ∧ (∀ j, rs j = proof) := by
  have .intro (I := I₀) pre M hm hb hd := h
  rw [hb] at hp ha hf hr hz
  have hp₀ : M.interp[![]] ⊨ (ε[γ]⟦a.params ·⟧) : I₀.params{a.levels} := by
    simpa [Inductive.map, ← Ctx.map_instL, SemCtx.map pre.sigs hm] using hp
  have ha₀ := ha.of_map pre.sigs hm
  have hblock := M.block_eq hp₀ ha₀
  have hcarrier : a.denote ε ![] γ =
      M.meaning.carrier (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ) := by
    rw [← hblock]
    funext key
    simp [IndArgs.denote, hd]
  simp only [Inductive.map, ← Ctor.ordinaryTeleAux_map, ← Ctx.map_instL,
    Ctx.domains_map pre.sigs hm] at hf
  simp only [Inductive.map, Ctor.map, ← RecField.map_instL, RecField.values_map pre.sigs hm,
    hcarrier] at hr
  have hzero {l : Level ι.nlevels} (hl : l ≤ I₀.level) : l{a.levels}.eval ![] = 0 := by
    have he : I₀.level{a.levels}.eval ![] = 0 := hz
    apply Nat.eq_zero_of_le_zero
    calc
      l{a.levels}.eval ![] ≤ I₀.level{a.levels}.eval ![] := by
        simpa [Level.eval_inst] using hl (Level.eval ![] ∘ a.levels)
      _ = 0 := he
  exact ⟨fun f => M.ordinary_eq_proof hp₀ hf f (hzero (M.wf.projection_field_level hs f)),
    fun j => (M.semField hp₀ hf j).erased M.earlier ha₀.erased
      (fun hz' key x hx => M.carrier_erased hz' key x hx)
      (by simpa using hzero (M.wf.projection_recursive_level hs j)) (hr j)⟩

theorem Inductive.Sound.projection (h : Inductive.Sound E ε a.head a.levels)
    (hs : Projectible ι s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hf : (Ctx.domains ε ![] (E.get a.head).block.params{a.levels}
      ((E.get a.head).block.ctors s c).ordinaryTele{a.levels} (ε[γ]⟦a.params ·⟧)).Fits fs)
    (hr : ∀ j, rs j ∈ (((E.get a.head).block.ctors s c).recursive j){a.levels}.values ε ![]
      (a.denote ε ![] γ) (a.denoteInputs ε ![] γ) (Fin.append (ε[γ]⟦a.params ·⟧) fs))
    (he : propVal ((E.get a.head).block.level{a.levels}.eval ![]) (entryValue s c fs rs) = ε[γ]⟦maj⟧)
    (f : (ι.ctors s c).Field) :
    ε[γ]⟦.proj f.index maj⟧ = Sum.elim fs rs f := by
  rw [Expr.denote, ← he]
  by_cases hz : (E.get a.head).block.level{a.levels}.eval ![] = 0
  · have ⟨hf₀, hr₀⟩ := h.projection_fields_erased hs hp ha hf hr hz
    cases f with
    | inl f => simp [hz, hf₀ f]
    | inr j => simp [hz, hr₀ j]
  · simp [propVal_of_ne_zero hz, fieldValue_entryValue f]

theorem Inductive.Sound.projection_mem (h : Inductive.Sound E ε a.head a.levels)
    (hs : Projectible ι s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hm : ε[γ]⟦maj⟧ ∈ ε[γ]⟦a.ind s hs.indices⟧)
    (f : (ι.ctors s c).Field) :
    ε[γ]⟦.proj f.index maj⟧ ∈ ε[γ]⟦hs.projectionType E a f maj⟧ := by
  have ⟨d, fs, rs, hf, hr, he⟩ := h.cases (s := s) hp ha hm
  obtain rfl := hs.ctor_unique d
  have hproj := h.projection hs hp ha hf hr he
  have hfield (g : Fin (ι.ctors s d).nfields) : ε[γ]⟦.proj g.val maj⟧ = fs g := hproj (.inl g)
  rw [hproj]
  cases f with
  | inl f =>
    have hv := hf f
    simp only [Ctx.domains, ite_eq_left hp] at hv
    rw [Ctx.proj_eq_entry, ← Ctx.entry_instL, Ctx.entry_ofEntries] at hv
    have hfs := congrArg (fun xs => fun i : Fin f.val => xs (i.castLE f.isLt.le)) (funext hfield)
    rw [Projectible.projectionType, Sum.elim_inl, Projectible.projType, Ctor.ordinaryFieldExpr,
      Ctor.fieldType, Expr.denote_subst, Fin.append_comp, hfs]
    exact hv
  | inr j =>
    have hv : rs j ∈ {x | x ∈ ε[γ]⟦hs.projRecursiveType E a j maj⟧} := by
      rw [Projectible.projRecursiveType, Ctor.recursiveFieldExpr, RecField.instantiatedType,
        RecField.denote_type, RecField.values_subst, Fin.append_comp, funext hfield]
      exact hr j
    exact hv

theorem Inductive.Sound.projection_iota {fds recFds} (h : Inductive.Sound E ε a.head a.levels)
    (hs : Projectible ι s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hf : ∀ f, ε[γ]⟦fds f⟧ ∈ ε[γ]⟦((E.get a.head).block.ctors s c).ordinaryFieldExpr
      a.levels a.params fds f⟧)
    (hr : ∀ j, ε[γ]⟦recFds j⟧ ∈ ε[γ]⟦((E.get a.head).block.ctors s c).recursiveFieldExpr a fds j⟧)
    (f : (ι.ctors s c).Field) :
    ε[γ]⟦.proj f.index (a.ctor s c fds recFds)⟧ = ε[γ]⟦Sum.elim fds recFds f⟧ := by
  have he : propVal ((E.get a.head).block.level{a.levels}.eval ![])
      (entryValue s c (ε[γ]⟦fds ·⟧) (ε[γ]⟦recFds ·⟧)) = ε[γ]⟦a.ctor s c fds recFds⟧ := by
    rw [IndArgs.ctor, Expr.denote, h.regular.level]
  have hpj := h.projection hs hp ha (SemCtx.ordinary hp hf) (Ctor.recursive_mem hr) he f
  cases f <;> exact hpj

theorem Inductive.Sound.etaStruct {is} (h : Inductive.Sound E ε a.head a.levels)
    (hs : IsStructure ι s c)
    (hp : ε[![]] ⊨ (ε[γ]⟦a.params ·⟧) : (E.get a.head).block.params{a.levels})
    (ha : SmallInputs ε (E.get a.head).block a.levels (ε[γ]⟦a.params ·⟧) (a.denoteInputs ε ![] γ))
    (hm : ε[γ]⟦maj⟧ ∈ ε[γ]⟦a.ind s is⟧) :
    ε[γ]⟦hs.rebuildTerm a maj⟧ = ε[γ]⟦maj⟧ := by
  have ⟨d, fs, rs, hf, hr, he⟩ := h.cases (s := s) hp ha hm
  obtain rfl := hs.ctor_unique d
  have hproj := h.projection hs.toProjectible hp ha hf hr he
  have hfs : (fun (f : Fin (ι.ctors s d).nfields) => ε[γ]⟦.proj f.val maj⟧) = fs :=
    funext fun f => hproj (.inl f)
  have hrs : (fun (j : Fin (ι.ctors s d).nrecFields) =>
      ε[γ]⟦.proj ((ι.ctors s d).nfields + j.val) maj⟧) = rs := funext fun j => hproj (.inr j)
  rw [Projectible.rebuildTerm, IndArgs.ctor, Expr.denote, h.regular.level, hfs, hrs]
  exact he

end Metalean
