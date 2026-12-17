/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Constructor
public import Metalean.Syntax.Inductive.Recursor.Substitution

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat}
  {pre : Env.Prefix E₀ E} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ms : Fin ι.nsorts → Expr ζ ℓ n}

theorem Valid.paramVars (D : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ)
    (p : Fin ι.nparams) :
    E[D.params{ls}] ⊨ .var p : D.paramType ls Expr.var p := by
  simpa using Valid.var (E := E) (Γ := D.params{ls}) p

theorem Valid.motiveVars (D : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) :
    let Δ := D.params{ls} ++ D.motiveBinders η ls u
    let ps := fun p : Fin ι.nparams => Expr.var (ζ := ζ) (ℓ := ℓ) (p.castAdd ι.nsorts)
    let ms := fun t : Fin ι.nsorts => Expr.var (ζ := ζ) (ℓ := ℓ) (t.natAdd ι.nparams)
    (∀ p, E[Δ] ⊨ ps p : D.paramType ls ps p) ∧
    (∀ t, E[Δ] ⊨ ms t : D.motiveType η ls ps u t) := by
  constructor
  · intro p
    simpa using (Valid.paramVars (E := E) D ls p).wkN (Δ := D.motiveBinders η ls u)
  · intro t
    simpa [Inductive.motiveBinders] using
      Valid.var (Γ := D.params{ls} ++ D.motiveBinders η ls u) (E := E) (t.natAdd ι.nparams)

namespace Earlier

variable (hE : EnvWF E) (h : Earlier ℓ pre) (h₀ : EnvWF E₀) (η : Head ζ₀ (.inductive ι))
  (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  (hform : IndFormation E ℓ (η.map pre.sigs))
  (hΓ : E[Γ] ⊨ ok)
  (hp : ∀ p, E[Γ] ⊨ ps p : (E.get (η.map pre.sigs)).block.paramType ls ps p)
  (hm : ∀ t, E[Γ] ⊨ ms t :
    (E.get (η.map pre.sigs)).block.motiveType (η.map pre.sigs) ls ps u t)

include hp hm in
private theorem fieldInputs :
    let D := (E.get (η.map pre.sigs)).block
    let csig := ι.ctors s c
    let Δ := Γ ++ (D.ctors s c).fieldTele (η.map pre.sigs) ls ps
    let ps' := csig.fieldParams ps
    (∀ p, E[Δ] ⊨ ps' p : D.paramType ls ps' p) ∧
    (∀ t, let m := ((ms t).wkN csig.nfields).wkN csig.nrecFields
      E[Δ] ⊨ m : D.motiveType (η.map pre.sigs) ls ps' u t) := by
  unfold CtorSig.fieldParams Ctor.fieldTele
  simp only [← Tele.append_assoc]
  refine ⟨fun p => ?_, fun t => ?_⟩
  · simpa using (hp p).wkN.wkN
  · simpa using (hm t).wkN.wkN

include hE h h₀ hform

theorem recursiveField (r : Fin (ι.ctors s c).nrecFields) :
    let D := (E.get (η.map pre.sigs)).block
    let C := D.ctors s c
    let R := C.recursive r
    let ps := fun p : Fin ι.nparams =>
      (Expr.var (p.castAdd (ι.ctors s c).nfields)).wkN ((ι.ctors s c).recursiveArity r)
    let A := R.tele{ls}.pi (.ind (η.map pre.sigs) ((ι.ctors s c).recursiveTarget r) ls ps R.indices{ls})
    ∃ v, (v = Level.zero ↔ D.level{ls} = .zero) ∧
      E[(D.params ++ C.ordinaryTele){ls}] ⊨ A : .sort v := by
  intro D C R ps A
  have ⟨hΔ, hj⟩ := h.recursiveSpec h₀ η ls s c r
  refine Valid.piTeleLevel hE hΔ (Valid.ind hE hform (fun p => ?_) (by simpa [ps] using hj))
  simpa [D, C, R, ps] using ((Valid.paramVars (E := E) D ls p).wkN
    (Δ := C.ordinaryTele{ls})).wkN (Δ := R.tele{ls})

include hΓ hp

include hm in
theorem ihType {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hf : ∀ f, E[Γ] ⊨ fs f :
      ((E.get (η.map pre.sigs)).block.ctors s c).ordinaryFieldExpr ls ps fs f)
    (r : Fin (ι.ctors s c).nrecFields) {a : Expr ζ ℓ n}
    (ha : E[Γ] ⊨ a :
      ((E.get (η.map pre.sigs)).block.ctors s c).recursiveFieldExpr (η.map pre.sigs) ls ps fs r) :
    let R := ((E.get (η.map pre.sigs)).block.ctors s c).recursive r
    ∃ v, (v = Level.zero ↔ u = .zero) ∧ E[Γ] ⊨ R.ihType ls ms (Fin.append ps fs) a : .sort v := by
  have ⟨hΔ, hj⟩ := h.recursive h₀ η ls s c r hΓ hp hf
  have hp' (p) := (hp p).wkN (Δ := (((E.get (η.map pre.sigs)).block.ctors s c).recursive r
    |>.instantiatedTelescope ls (Fin.append ps fs)))
  simp only [Inductive.paramType_wkN] at hp'
  have ht := Valid.ind hE hform hp' hj
  have he := Valid.applyBound hE hΔ ht ha
  refine Valid.piTeleLevel hE hΔ (Valid.motiveResult (u := u) hE ?_ hj he)
  rw [← Inductive.motiveType_wkN]
  exact (hm _).wkN

theorem fieldTele :
    E[Γ ++ ((E.get (η.map pre.sigs)).block.ctors s c).fieldTele
      (η.map pre.sigs) ls ps] ⊨ ok := by
  have hd := h.fields h₀ η ls s c
  have hΔ := hΓ.ordinary hd hp
  rw [Ctor.fieldTele, ← Tele.append_assoc]
  apply hΔ.ofTypes
  intro r
  have ⟨v, _, ht⟩ := h.recursiveField (ls := ls) hE h₀ η s c hform r
  rw [Ctx.instL_append] at ht
  rw [← Subst.liftN_eq_append]
  have ht := ht.substitution ((ValidSubst.params hp).liftN _)
  simp [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux] at ht ⊢
  exact ⟨v, ht⟩

include hm

theorem caseTele :
    E[Γ ++ (E.get (η.map pre.sigs)).block.caseTele (η.map pre.sigs) ls ps ms s c] ⊨ ok := by
  have hΔ := h.fieldTele hE h₀ η s c hform hΓ hp
  have ⟨hp', hm'⟩ := fieldInputs η s c hp hm
  rw [Inductive.caseTele, ← Tele.append_assoc]
  apply hΔ.ofTypes
  intro r
  have ⟨_, _, ht⟩ := h.ihType hE h₀ η s c hform hΔ hp' hm'
    (Valid.fieldOrdinary hp) r (Valid.fieldRecursive r)
  exact ⟨_, ht⟩

theorem caseFnTypeLevel :
    let A := (E.get (η.map pre.sigs)).block.caseFnType (η.map pre.sigs) ls ps ms s c
    ∃ v, (v = Level.zero ↔ u = .zero) ∧ E[Γ] ⊨ A : .sort v := by
  let C := (E.get (η.map pre.sigs)).block.ctors s c
  have ⟨hp', hm'⟩ := fieldInputs η s c hp hm
  have hf := Valid.fieldOrdinary (s := s) (j := c) hp
  have hj := h.validTarget h₀ η ls s c hp' hf
  have ha := Valid.ctor hE hform hp' hf (fun r => Valid.fieldRecursive r) hj
  have ht := Valid.motiveResult hE (hm' s) hj ha
  have hw := ht.wkN (Δ := C.ihTele ls ps ms)
  rw [Tele.append_assoc, Expr.wkN_sort, Expr.wkN_eq_subst, Inductive.motiveResult_subst] at hw
  simp only [Ctor.targetIndex_subst, Expr.subst, ← Expr.wkN_eq_subst] at hw
  exact Valid.piTeleLevel hE (h.caseTele hE h₀ η s c hform hΓ hp hm) hw

omit hΓ hp hm

theorem motiveCtx (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ) (s : Fin ι.nsorts) :
    let D := (E.get (η.map pre.sigs)).block
    E[D.params{ls} ++ D.motiveBinders (η.map pre.sigs) ls u] ⊨ ok := by
  let D := (E.get (η.map pre.sigs)).block
  have hΓ : E[D.params{ls}] ⊨ ok := by
    have hΔ := h.args h₀ η ls s
    rw [Inductive.argTele, Ctx.instL_append] at hΔ
    exact hΔ.of_append
  apply hΓ.ofTypes
  intro t
  have hΔ := hΓ.motiveTele hE hform (h.args h₀ η ls t) (Valid.paramVars D ls)
  exact Valid.piTele hE hΔ (.sort u)

theorem recrTele (s : Fin ι.nsorts) :
    E[(E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u] ⊨ ok := by
  let D := (E.get (η.map pre.sigs)).block
  let Δ := D.params{ls} ++ D.motiveBinders (η.map pre.sigs) ls u
  have hΔ := h.motiveCtx hE h₀ η hform ls u s
  have ⟨hp, hm⟩ := Valid.motiveVars (E := E) D (η.map pre.sigs) ls u
  have hΘ : E[Δ ++ D.caseBinders (η.map pre.sigs) ls] ⊨ ok := by
    apply hΔ.ofTypes
    intro tag
    have ⟨t, c⟩ := Fin.decodeSigma ι.nctors tag
    have ⟨_, _, ht⟩ := h.caseFnTypeLevel hE h₀ η t c hform hΔ hp hm
    exact ⟨_, ht⟩
  unfold Inductive.recrTele
  apply hΘ.motiveTele hE hform (h.args h₀ η ls s)
  intro p
  simpa [Fin.castAdd] using (hp p).wkN (Δ := D.caseBinders (η.map pre.sigs) ls)

end Earlier

section

variable {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {a : Expr ζ ℓ n}

theorem ComputableSubst.recrMotives {η : Head ζ (.inductive ι)}
    (w : ComputableSubst E ((E.get η).block.recrTele η s ls u) Γ
      (Inductive.recrSubst ps ms cs is a)) :
    ComputableSubst E ((E.get η).block.params{ls} ++ (E.get η).block.motiveBinders η ls u)
      Γ (Fin.append ps ms) := by
  unfold Inductive.recrTele Inductive.motiveTele Inductive.recrSubst at w
  rw [← Subst.extend] at w
  exact w.of_snoc.1.of_append.of_append

theorem Earlier.caseFnAt (hE : EnvWF E) (h : Earlier ℓ pre) (h₀ : EnvWF E₀) (η : Head ζ₀ (.inductive ι))
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t))
    (hc : IndFormation E ℓ (η.map pre.sigs)) (hu : u ≠ .zero)
    (w : ComputableSubst E ((E.get (η.map pre.sigs)).block.recrTele (η.map pre.sigs) s ls u) Γ
      (Inductive.recrSubst ps ms cs is a)) :
    let D := (E.get (η.map pre.sigs)).block
    DataType E Γ (D.caseFnType (η.map pre.sigs) ls ps ms t c) := by
  have hΔ := h.motiveCtx hE h₀ η hc ls u s
  have ⟨hp, hm⟩ := Valid.motiveVars (E := E) (E.get (η.map pre.sigs)).block (η.map pre.sigs) ls u
  have ⟨_, hv, ht⟩ := h.caseFnTypeLevel hE h₀ η t c hc hΔ hp hm
  exact .intro (hv.not.mpr hu) (by simpa using ht.subst w.recrMotives)

end

variable {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n} {rs : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n}

theorem Computable.iotaRhs (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ht : DataType E Γ ((E.get η).block.caseFnType η ls ps ms s c))
    (hc : E[Γ] ⊩ cs s c : (E.get η).block.caseFnType η ls ps ms s c)
    (hf : ∀ f, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ fs f : C.ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, let C := (E.get η).block.ctors s c
      E[Γ] ⊩ rs r : C.recursiveFieldExpr η ls ps fs r)
    (hi : ∀ r, let D := (E.get η).block
      let C := D.ctors s c
      E[Γ] ⊩ D.iotaIHs η ls u ps ms cs s c fs rs r : C.ihTypeWith ls ms ps fs rs r) :
    E[Γ] ⊩ (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs :
      (E.get η).block.iotaType η ls ps ms s c fs rs := by
  unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele Ctx.pi at ht hc
  simp only [Tele.foldr_append] at ht hc
  rw [← Expr.subst_id (Tele.foldr ..)] at ht hc
  have ⟨ht, hfs⟩ := ht.apps (xs := fs) hE hΓ fun f => by
    simp only [Ctor.ordinaryFieldTele]
    simpa [Expr.boundVars, Ctor.ordinaryFieldExpr, Ctor.fieldType] using hf f
  have ⟨ht, hrs⟩ := ht.apps (xs := rs) hE hΓ fun r => by
    simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes, Expr.wkN_subst_append]
    simpa [Expr.boundVars, Ctor.recursiveFieldExpr] using hr r
  let ihs := (E.get η).block.iotaIHs η ls u ps ms cs s c fs rs
  have ⟨_, hihs⟩ := ht.apps (xs := ihs) hE hΓ fun r => by
    simp only [Ctor.ihTele, Ctx.entry_ofTypes, Expr.wkN_subst_append, Ctor.ihType]
    simpa [ihs, Ctor.ihTypeWith, CtorSig.fieldParams, CtorSig.fieldOrdinary,
      CtorSig.fieldRecursive] using hi r
  have he := hihs (hrs (hfs hc))
  change E[Γ] ⊩ (E.get η).block.iotaRhs η ls u ps ms cs s c fs rs :
    ((E.get η).block.caseType η ls ps ms s c).subst ((ι.ctors s c).caseSubst fs rs ihs) at he
  simpa! [Inductive.caseType, Inductive.iotaType] using he

end Metalean.Normalisation
