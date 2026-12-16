/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Telescope
public import Metalean.Typing.Env.Defs
import Metalean.Injectivity.Inversion
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Inductive
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p k : Nat}

theorem Initial.valid {Ξ : Ctx ζ ℓ m (m + p)} {Δ : Ctx ζ ℓ m n}
    {Θ : Ctx ζ ℓ 0 m} (h : Initial Ξ Δ)
    (hv : E[Θ ++ Δ] ⊨ ok) : E[Θ ++ Ξ] ⊨ ok := by
  induction h with
  | refl => exact hv
  | snoc _ ih =>
    have .snoc hv _ := hv
    exact ih hv

variable {Γ : Ctx ζ ℓ 0 n} {Θ : Ctx ζ ℓ 0 m} {Ξ : Ctx ζ ℓ m (m + p)} {σ : Subst ζ ℓ m n}

theorem ValidCtx.domains (hE : EnvWF E) (ht : TeleWF E (fun u => rank u ≤ k) Θ Ξ)
    (h : E[Θ ++ Ξ] ⊨ ok) (wf : ComputableSubst E Θ Γ σ) :
    Domains E k (Normalisation.below E k) Γ k σ Ξ
      (fun xs => ComputableSubst E (Θ ++ Ξ) Γ (Fin.append σ xs)) := by
  induction Ξ using Tele.addInduction with
  | nil => exact .nil fun _ => by simpa using wf
  | snoc p Ξ A ih =>
    have .snoc ht hb := ht
    have .snoc h ha := h
    have ⟨u, hu, hA⟩ := hb
    refine .snoc (Q := fun xs => Computable E Γ (A.subst (Fin.append σ xs))) hu (ih ht h) ?_ ?_
    · intro xs w
      have hA := hA.substitution w.typed
      have hr := ha.subst w
      obtain rfl := (Defeq.uniqTy hE w.target hA hr.typed).sort_inj hE w.target
      exact (hr.decode hE w.target).mono hu
    intro xs a
    rw [Fin.append_snoc, ← Subst.extend]
    exact ⟨fun w => w.of_snoc, fun ⟨w, ha⟩ => w.snoc ha⟩

variable {ι : IndSig} {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
  {Δ : Ctx ζ ℓ 0 m}

def FieldDomains.ofParams (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (D : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n) :
    FieldDomains E Γ ι where
  ordinary := fun {_ Δ σ} _ s c fs =>
    let ρ := Subst.comp ps σ
    ComputableSubst E (D.params{ls} ++ (D.ctors s c).ordinaryTele{ls}) Δ
      (Fin.append ρ fs)
  recursive := fun {_ Δ σ} _ s c fs _ {_} Ξ xs =>
    let C := D.ctors s c
    let ρ := Fin.append (Subst.comp ps σ) fs
    ComputableSubst E ((D.params ++ C.ordinaryTele){ls} ++ Ξ) Δ
      (Fin.append ρ xs)

@[simp] theorem FieldDomains.ofParams_map {σ : Subst ζ ℓ n m}
    (hσ : Embedding E Γ Δ σ) (D : Inductive ζ ι) :
    (FieldDomains.ofParams E Γ D ls ps).map hσ =
      FieldDomains.ofParams E Δ D ls (Subst.comp ps σ) := by
  simp [FieldDomains.map, FieldDomains.ofParams, Subst.comp_assoc]

variable {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {j : Fin (ι.nctors s)} {u : Level ℓ}
  {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}

theorem ComputableSubst.ofParams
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

end Metalean.Normalisation
