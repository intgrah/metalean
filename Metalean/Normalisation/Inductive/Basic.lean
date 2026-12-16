/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Model.Domains
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inductive
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {j : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}

theorem ComputableSubst.ofParams {Γ : Ctx ζ ℓ 0 n}
    (D : Inductive ζ ι) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p) :
    ComputableSubst E D.params{ls} Γ ps := by
  refine ⟨hΓ, fun p => ?_⟩
  rw [← Ctx.get_instL, D.paramType_eq_get_subst]
  exact hp p

theorem ComputableSubst.ofOrdinary
    {fs : Fin (ι.ctors s j).nfields → Expr ζ ℓ n}
    (D : Inductive ζ ι) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊩ fs f : (D.ctors s j).ordinaryFieldExpr ls ps fs f) :
    ComputableSubst E (D.params ++ (D.ctors s j).ordinaryTele){ls} Γ (Fin.append ps fs) :=
  ⟨hΓ, Ctor.forall_ordinarySubst (motive := fun a _ A => E[Γ] ⊩ a : A)
    (ps₂ := ps) (fds₂ := fs) le_rfl hp hf⟩

theorem ComputableSubst.ordinaryArgs {Γ : Ctx ζ ℓ 0 n}
    {D : Inductive ζ ι} {c : Fin (ι.nctors s)} {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (w : ComputableSubst E (D.params ++ (D.ctors s c).ordinaryTele){ls} Γ (Fin.append ps fs)) :
    let C := D.ctors s c
    (∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p) ∧
    (∀ f, E[Γ] ⊩ fs f : C.ordinaryFieldExpr ls ps fs f) := by
  rw [Ctx.instL_append] at w
  constructor
  · intro p
    rw [← D.paramType_eq_get_subst, Ctx.get_instL]
    exact w.of_append.var p
  · intro f
    have h := w.entry f
    rw [← Ctx.entry_instL] at h
    simpa [Ctor.ordinaryFieldExpr, Ctor.fieldType] using h

structure IndFormation (E : Env ζ) (ℓ : Nat) (η : Head ζ (.inductive ι)) : Prop where
  form : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {s ls ps is ps' is'},
    let D := (E.get η).block
    E[Γ] ⊢ ok →
    D.level{ls} ≠ .zero →
    (∀ p, E[Γ] ⊩ ps p : D.paramType ls ps p) →
    (∀ p, E[Γ] ⊢ ps p ⇓ ps' p : D.paramType ls ps p) →
    E[Γ] ⊢ .ind η s ls ps is ⇓ .ind η s ls ps' is' : .sort D.level{ls} →
    Reducible E Γ D.level{ls} (.ind η s ls ps is)
      (Terms E Γ (.ind η s ls ps is) (Accessible E η ls (FieldDomains.ofParams E Γ D ls ps) ps' s))

theorem IndFormation.computable (hE : EnvWF E) (hf : IndFormation E ℓ η)
    (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊩ ps p : (E.get η).block.paramType ls ps p)
    (hp' : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (ht : DataType E Γ (.ind η s ls ps is)) :
    Computable E Γ (.ind η s ls ps is) = Terms E Γ (.ind η s ls ps is)
      (Accessible E η ls (FieldDomains.ofParams E Γ (E.get η).block ls ps) ps' s) := by
  have .intro _ ht := ht
  have ⟨_, _, _, hn, _⟩ := (ht.decode hE hΓ).ind_inv hz
  obtain rfl := hn.indParams hp'
  exact (hf.form hΓ hz hp hp' hn).eq_computable hE hΓ

theorem Valid.ind (hE : EnvWF E) (hf : IndFormation E ℓ η)
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p)
    (hi : ∀ i, E[Γ] ⊨ is i : (E.get η).block.indexType ls s ps is i) :
    E[Γ] ⊨ .ind η s ls ps is : .sort (E.get η).block.level{ls} := by
  constructor
  intro m Δ σ w
  have ep := fun p => (hp p).subst w
  have ei := fun i => (hi i).subst w
  simp only [Inductive.paramType_subst, Inductive.indexType_subst] at ep ei
  choose xs hx using fun p => (ep p).reify hE w.target
  choose ys hy using fun i => (ei i).reify hE w.target
  have ht := normal_ind (η := η) (s := s) (ls := ls) hx hy
  by_cases hz : (E.get η).block.level{ls} = .zero
  · rw [hz] at ht ⊢
    exact .universe (Reducible.proof ht)
  exact .universe (hf.form w.target hz ep hx ht)

theorem Computable.piIndData {p d : Nat} {Ξ : Ctx ζ ℓ p d}
    {ps : Fin ι.nparams → Expr ζ ℓ d} {is : Fin (ι.nindices s) → Expr ζ ℓ d}
    {τ : Subst ζ ℓ p n} {a : Expr ζ ℓ n}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (ha : E[Γ] ⊩ a : (Ξ.pi (.ind η s ls ps is)).subst τ) :
    DataType E Γ ((Ξ.pi (.ind η s ls ps is)).subst τ) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le Ξ.le
  apply ha.dataType
  intro x u ht
  rw [Ctx.pi_subst, Expr.subst] at ht
  exact ht.pi_ne_zero fun h => h.ind_inv.1.symm ▸ hz

theorem ValidSubst.params {D : Inductive ζ ι}
    (hp : ∀ p, E[Γ] ⊨ ps p : D.paramType ls ps p) :
    ValidSubst E D.params{ls} Γ ps := by
  apply of_valid
  intro p
  rw [← Ctx.get_instL, D.paramType_eq_get_subst]
  exact hp p

section
variable (hE : EnvWF E)
include hE

theorem ValidCtx.motiveTele (hform : IndFormation E ℓ η) (hΓ : E[Γ] ⊨ ok)
    (hD : E[((E.get η).block.argTele s){ls}] ⊨ ok)
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ ++ (E.get η).block.motiveTele η ls ps s] ⊨ ok := by
  have h := hD
  rw [Inductive.argTele, Ctx.instL_append] at h
  have hσ := ValidSubst.params hp
  refine .snoc (h.substN hΓ hσ) (Valid.ind hE hform (fun p => ?_) fun i => ?_)
  · rw [← Inductive.paramType_wkN]
    exact (hp p).wkN
  · have hv := Valid.var (E := E) (Γ := Γ ++ (E.get η).block.indexTele ls s ps) (i.natAdd n)
    rw [Inductive.indexTele_get] at hv
    exact hv

theorem Computable.motiveResult {m a : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hm : E[Γ] ⊩ m : (E.get η).block.motiveType η ls ps u s)
    (hj : ∀ i, E[Γ] ⊩ is i : (E.get η).block.indexType ls s ps is i)
    (ha : E[Γ] ⊩ a : .ind η s ls ps is) :
    E[Γ] ⊩ Inductive.motiveResult m is a : .sort u := by
  have hd := hm.dataType fun ht =>
    Normalises.pi_ne_zero (Δ := (E.get η).block.motiveTele η ls ps s) (B := .sort u)
      (fun he => (he.level_unique (normal_sort _ _ _)) ▸ Level.succ_ne_zero _) ht
  let A := Expr.ind η s ls (fun p => (ps p).wkN (ι.nindices s)) (fun i => .var (Fin.natAdd n i))
  let T := ((E.get η).block.indexTele ls s ps).pi (.forallE A (.sort u))
  change DataType E Γ T at hd
  change E[Γ] ⊩ m : T at hm
  rw [← Expr.subst_id T] at hd hm
  have ⟨hπ, happ⟩ := hd.apps (xs := is) hE hΓ (fun i => by simpa using hj i)
  have hf := happ hm
  simp [A] at hπ hf
  simpa [Inductive.motiveResult, Expr.inst] using (hπ.app hE hΓ ha).2 hf

theorem Valid.motiveResult {m a : Expr ζ ℓ n}
    (hm : E[Γ] ⊨ m : (E.get η).block.motiveType η ls ps u s)
    (his : ∀ i, E[Γ] ⊨ is i : (E.get η).block.indexType ls s ps is i)
    (ha : E[Γ] ⊨ a : .ind η s ls ps is) :
    E[Γ] ⊨ Inductive.motiveResult m is a : .sort u := by
  constructor
  intro k Δ σ w
  have hm := hm.subst w
  have hj := fun i => (his i).subst w
  simp only [Inductive.motiveType_subst, Inductive.indexType_subst] at hm hj
  rw [Expr.subst, Inductive.motiveResult_subst]
  exact .motiveResult hE w.target hm hj (ha.subst w)

end

section

variable {ms : Fin ι.nsorts → Expr ζ ℓ n}

theorem ValidCtx.ordinary (hΓ : E[Γ] ⊨ ok)
    (hd : E[((E.get η).block.params ++
      ((E.get η).block.ctors s j).ordinaryTele){ls}] ⊨ ok)
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p) :
    E[Γ ++ ((E.get η).block.ctors s j).ordinaryFieldTele η ls ps] ⊨ ok := by
  rw [Ctx.instL_append] at hd
  exact hd.substN hΓ (.params hp)

theorem Valid.boundOrdinary
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p)
    (f : Fin (ι.ctors s j).nfields) :
    let C := (E.get η).block.ctors s j
    let fs := Expr.boundVars (ζ := ζ) (ℓ := ℓ) n (ι.ctors s j).nfields 0
    E[Γ ++ C.ordinaryFieldTele η ls ps] ⊨ fs f :
      C.ordinaryFieldExpr ls (fun p => (ps p).wkN (ι.ctors s j).nfields) fs f := by
  have w := (ValidSubst.params hp).liftN (((E.get η).block.ctors s j).ordinaryTele{ls})
  have he := (Valid.var (Fin.natAdd ι.nparams f)).substitution w
  rw [← Ctx.instL_append, Subst.liftN_eq_append,
    Ctx.get_subst _ _ _ _ (by omega) rfl, ← Ctx.entry_instL,
    Ctx.entry_append_right (E.get η).block.params _ (by omega) (by simp) (by omega)] at he
  simpa [Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctor.ordinaryFieldExpr,
    Ctor.fieldType] using he

theorem Valid.fieldOrdinary
    (hp : ∀ p, E[Γ] ⊨ ps p : (E.get η).block.paramType ls ps p)
    (f : Fin (ι.ctors s j).nfields) :
    let C := (E.get η).block.ctors s j
    let csig := ι.ctors s j
    E[Γ ++ C.fieldTele η ls ps] ⊨ csig.fieldOrdinary f :
      C.ordinaryFieldExpr ls (csig.fieldParams ps) csig.fieldOrdinary f := by
  have hl := (Valid.boundOrdinary (s := s) (j := j) hp f).wkN
    (Δ := ((E.get η).block.ctors s j).recursiveFieldTele η ls
      (fun p => (ps p).wkN (ι.ctors s j).nfields) (Expr.boundVars n (ι.ctors s j).nfields 0))
  unfold CtorSig.fieldParams CtorSig.fieldOrdinary
  simpa [Tele.append_assoc, Expr.boundVars, Ctor.fieldTele, Ctor.ordinaryFieldExpr] using hl

theorem Valid.fieldRecursive (f : Fin (ι.ctors s j).nrecFields) :
    let C := (E.get η).block.ctors s j
    let csig := ι.ctors s j
    E[Γ ++ C.fieldTele η ls ps] ⊨ csig.fieldRecursive f :
      C.recursiveFieldExpr η ls (csig.fieldParams ps) csig.fieldOrdinary f := by
  dsimp only [Ctor.fieldTele]
  rw [← Tele.append_assoc]
  have hl := Valid.var (E := E)
    (Γ := Γ ++ ((E.get η).block.ctors s j).fieldTele η ls ps)
    (Fin.natAdd (n + (ι.ctors s j).nfields) f)
  rw [Ctor.fieldTele, ← Tele.append_assoc, Ctor.recursiveFieldTeleAux,
    Ctx.get_append_ofTypes _ _ f, RecField.instantiatedType_wkN] at hl
  have hsub := (ι.ctors s j).fieldSubst_eq ps
  rw [Subst.liftN_eq_append] at hsub
  rw [hsub] at hl
  exact hl

end

theorem Normalises.ctor {T : Expr ζ ℓ n}
    {fs : Fin (ι.ctors s j).nfields → Expr ζ ℓ n}
    {rs : Fin (ι.ctors s j).nrecFields → Expr ζ ℓ n}
    {fs' : Fin (ι.ctors s j).nfields → Form E ℓ n .normal}
    {rs' : Fin (ι.ctors s j).nrecFields → Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hs : ∀ c, ¬(E.get η).block.IsStructure s c)
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (hf : ∀ f, E[Γ] ⊢ fs f ⇓ fs' f : ((E.get η).block.ctors s j).ordinaryFieldExpr ls ps fs f)
    (hr : ∀ r, E[Γ] ⊢ rs r ⇓ rs' r : ((E.get η).block.ctors s j).recursiveFieldExpr η ls ps fs r)
    (ht : TypeNorm Γ (.ind η s ls ps (((E.get η).block.ctors s j).targetIndex ls ps fs))
      T (E.get η).block.level{ls} (.ind η s ls ps' is')) :
    E[Γ] ⊢ .ctor η s j ls ps fs rs ⇓ .ctor η s j ls ps' fs' rs' : T := by
  have hc := ht.defeq hE hΓ
  have ⟨_, et, ct⟩ := ht.right.type_inv
  have he := Defeq.defeqDF (hc.trans et.defeq) (.ctor_congr (c := j) (hE.entryWF η).block
    (fun p => (hp p).typed) (fun f => (hf f).typed) (fun r => (hr r).typed))
  refine .term hz et ct (.refl .ctor he) ?_
  cases ct
  exact .ctor hz hs he hp hf hr

end Metalean.Normalisation
