/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.NormalForm
public import Metalean.Normalisation.Computation
public import Metalean.Normalisation.Read
import Metalean.Typing.Structure
import Metalean.Typing.Inductive
import Metalean.Typing.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
  {a A : Expr ζ ℓ n} {z : Form E ℓ n .neutral} {x : Form E ℓ n .normal}

theorem Scrutinee.of_not_typeEq {c : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hI : InductiveWF E (E.get η).block)
    (hz : (E.get η).block.level{ls} = .zero)
    (hf : IsEmpty (Fin (ι.ctors s c).nfields)) (hunique : ∀ j, j = c)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ (ps' p).denote Γ : (E.get η).block.paramType ls ps p)
    (hi : ∀ i, E[Γ] ⊢ is i ≡ (is' i).denote Γ : (E.get η).block.indexType ls s ps is i)
    (hne : ¬E[Γ] ⊢ .ind η s ls ps is ≡
      .ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fs) typ) :
    Scrutinee Γ η s ls ps' is' (.proof (.ind η s ls ps' is')) := by
  apply Scrutinee.proof hz
  intro j fs' rs' hj
  obtain rfl := hunique j
  have he := Defeq.indDF hp hi
  have ht := Defeq.indDF hp
    (is₁ := ((E.get η).block.ctors s _).targetIndex ls ps fs)
    (is₂ := ((E.get η).block.ctors s _).targetIndex ls (fun p => (ps' p).denote Γ) fs')
    (fun i => (hI.ctors s _).targetIndex_congr hI.params i hp hf.elim)
  exact hne (((TypeEq.ofDefEq he).trans hj.ctor_result).trans (.ofDefEq ht.symm))

theorem Read.eq_of_defeq {b B : Expr ζ ℓ n} {y : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A)
    (ha : Read Γ a A x) (hb : Read Γ b B y) : x = y := by
  have ⟨hx, ra⟩ := ha.here hΓ
  have ⟨hy, rb⟩ := hb.here hΓ
  exact hx.denote_inj hE hΓ hy (((ra.sound (.id hΓ)).symm.trans he).trans
    ((rb.sound (.id hΓ)).retype hE hΓ he.right))

private structure Stuck (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (e : Expr ζ ℓ n) : Prop where
  proof : ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {s ls u ps ms cs is a}
    {ps' : Fin ι.nparams → Form E ℓ n .normal} {is' : Fin (ι.nindices s) → Form E ℓ n .normal},
    e = .recr η s ls u ps ms cs is a →
    (E.get η).block.level{ls} = .zero →
    (∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p)) →
    (∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i)) →
    ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ} (w : Extension E Γ Δ σ),
    let qs := fun p => (ps' p).rename w.index
    let js := fun i => (is' i).rename w.index
    Scrutinee Δ η s ls qs js (.proof (.ind η s ls qs js))

private theorem Stuck.mismatch {c : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {js : Fin (ι.nindices s) → Expr ζ ℓ n} {js' : Fin (ι.nindices s) → Form E ℓ n .normal}
    {ms : Fin ι.nsorts → Expr ζ ℓ n}
    {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
    (hE : EnvWF E) (hc : SingletonCase (E := E) η (s := s) c)
    (eq : js = ((E.get η).block.ctors s c).targetIndex ls ps fs)
    (hne : is' ≠ js')
    (hi : ∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i))
    (hj : ∀ i, Read Γ (js i) ((E.get η).block.indexType ls s ps js i) (js' i)) :
    Stuck E Γ (.recr η s ls u ps ms cs is a) := by
  constructor
  intro ι η s ls u qs ms cs ks a qs' ks' h
  cases h
  intro hz hp hi' m Δ σ w
  subst js
  refine .of_not_typeEq (fs := Subst.comp fs σ) (ps := Subst.comp ps σ) (is := Subst.comp is σ)
    (hE.entryWF _).block hz hc.fields hc.unique (fun p => ?_) (fun i => ?_) ?_
  · simpa [Subst.comp] using ((hp p).atExt w).2.sound (.id w.target)
  · simpa [Subst.comp] using ((hi' i).atExt w).2.sound (.id w.target)
  intro he
  have ⟨_, _, eq⟩ := he.ind_inj hE w.target
  refine hne (funext fun i => Form.rename_injective w.inj ?_)
  have e := eq i
  simp only [Subst.comp, ← Ctor.targetIndex_subst, ← Inductive.indexType_subst] at e
  exact Read.eq_of_defeq hE w.target e ((hi i).map w) ((hj i).map w)

theorem Neutral.typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ a : A := by
  revert hΓ
  apply Neutral.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun Γ a _ A _ => E[Γ] ⊢ ok → E[Γ] ⊢ a : A)
    (motive_7 := fun _ _ _ _ _ => True)
    (t := h)
  all_goals intros
  all_goals try exact True.intro
  case var ht _ => exact .var ht.choose_spec
  case const ht _ => exact .constDF ht.choose_spec
  case app hr ha _ ih _ _ hΓ => exact (Defeq.defeqDF hr.defeq (ih hΓ)).app ha.typed
  case quotLift hα hr hβ hf hp _ he _ _ _ _ _ ih hΓ =>
    exact .quotLiftDF hα.typed hr.typed hβ.typed hf.typed hp.typed (he.conv (ih hΓ))
  case proj hs _ hp _ ht _ eq _ ih hΓ =>
    rw [eq]
    exact hs.projTerm_hasType (hE.entryWF _).block _ hΓ (fun p => (hp p).typed) (ht.conv (ih hΓ))
  case recr hl _ _ hp hm hc hi ha _ _ _ _ _ _ _ _ =>
    exact .recr (.inl hl) (fun p => (hp p).typed) (fun t => (hm t).typed)
      (fun t c => (hc t c).typed) (fun i => (hi i).typed) ha.typed

theorem Normalises.read (hE : EnvWF E) (h : E[Γ] ⊢ a ⇓ x : A) : Read Γ a A x := by
  apply Normalises.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun Γ a _ => Stuck E Γ a)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun Γ a x A _ => Read Γ a A x)
    (motive_6 := fun Γ a z A _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} (_ : Extension E Γ Δ σ) {u},
      u ≠ Level.zero → E[Δ] ⊢ A.subst σ : .sort u → Read Γ a A z)
    (motive_7 := fun Γ a x A _ => ∀ {u d}, u ≠ Level.zero → E[Γ] ⊢ A : .sort u →
      E[Γ] ⊢ A ⇓ᵥ d : .sort u → Read Γ A (.sort u) d → Read Γ a A x)
    (t := h)
  all_goals intros
  all_goals try exact True.intro
  case var | const | app | quotLift =>
    constructor
    intros
    contradiction
  case recr hz _ _ _ =>
    constructor
    intro ι η s ls u ps ms cs is a ps' is' h
    cases h
    exact fun e => (hz e).elim
  case empty _ hn =>
    constructor
    intro ι η s ls u ps ms cs is a ps' is' h
    cases h
    intro hz _ _ _ _ _ _
    exact .proof hz fun c => hn.elim c
  case mismatch _ hc _ _ he hn ihi ihj => exact .mismatch hE hc he hn ihi ihj
  case proof ha ht _ _ ih =>
    exact ((ih (Level.succ_ne_zero _) .sortDF .sort (.sort _)).expand ht.defeq).proof ha
  case term hu ht hc ha _ _ iht _ ih =>
    have hr := ih hu ht.defeq.right hc (iht (Level.succ_ne_zero _) .sortDF .sort (.sort _))
    exact (hr.expand ha.defeq).conv (.ofDefEq ht.defeq.symm)
  case var => exact .var _
  case const ht _ _ _ _ _ _ _ =>
    refine ⟨fun w => ⟨.const, ⟨fun h => ?_⟩⟩⟩
    rw [Expr.wkClosed_subst]
    exact .constDF (by simpa using (ht.choose_spec.substitution w.typed).substitution h)
  case app hr ha _ ihf _ iha _ _ _ w u hu hA =>
    have ⟨v, v', _, hc, he⟩ := hr.defeq.right.forallE_ty_inv
    have eq := (Defeq.uniqTy hE w.target ((hc.inst_congr ha.typed).substitution w.typed)
      hA).sort_inj hE w.target
    have hv := (Level.imax_eq_zero_iff v v').not.mpr (fun e => hu (eq.symm.trans e))
    have hs := (he.substitution w.typed).sort_inj hE w.target
    have rf := ihf w (fun e => hv (hs.symm.trans e)) (hr.defeq.left.substitution w.typed)
    exact (rf.conv (.ofDefEq hr.defeq)).app iha
  case quotLift hα hr hβ _ _ _ he iα ir iβ ifn ip ia _ _ _ w u hu hA =>
    have eq := (Defeq.uniqTy hE w.target (hβ.typed.substitution w.typed) hA).sort_inj hE w.target
    have ra := ia w (Level.max_one_ne_zero _) ((he.substitution w.typed).symm.sortEq hE w.target
      ((Defeq.quotDF hα.typed hr.typed).substitution w.typed)).right
    exact .quotLift (fun e => hu (eq.symm.trans e)) iα ir iβ ifn ip (ra.conv he)
  case proj hs hz hp _ ht _ he ip ia _ _ _ w _ _ _ =>
    rw [he]
    have ra := ia w hz ((ht.substitution w.typed).symm.sortEq hE w.target
      ((hs.indType fun p => (hp p).typed).substitution w.typed)).right
    exact .proj hs (hE.entryWF _).block hz _ ip (ra.conv ht)
  case recr hw hl hu hs hp _ _ hi ha _ ihw ip im ic ii ia _ _ _ _ _ _ _ =>
    refine .recr hu hl ip im ic ii ia fun w => ?_
    cases hw with
    | recr hz hn =>
      obtain ⟨_, rfl⟩ := ha.ind_ne hz hs hn
      exact .neutral hz hs
    | empty hz | mismatch hz =>
      rw [ha.unique (.of_proof ha.typed (hz ▸ normal_ind hp hi))]
      exact ihw.proof rfl hz ip ii w
  case sort => exact .sort _
  case pi hd _ id ic _ _ _ _ _ _ => exact .forallE ⟨_, hd.typed⟩ id ic
  case lam hf _ _ _ _ id ib _ _ hu ht _ _ => exact .eta hu ht hf id ib
  case quot iα ir _ _ _ _ _ _ => exact .quot iα ir
  case quotMk he iα ir ia _ _ _ _ _ _ => exact (Read.quotMk iα ir ia).conv he.quotMk_inv.symm
  case ind ip ii _ _ _ _ _ _ => exact .ind ip ii
  case ctor hz _ he _ _ _ ip ifs ir _ _ _ _ _ _ =>
    exact (Read.ctor (hE.entryWF _).block hz ip ifs ir).conv he.ctor_result.symm
  case eta hs hz he _ _ _ _ ip ifs _ _ _ _ _ _ =>
    exact .etaStruct hs (hE.entryWF _).block hz ip he ifs
  case ne hp hs _ _ ht _ _ _ ih _ u d hu hA hc hd =>
    refine ⟨fun w => ?_⟩
    have hr := ih w hu ((ht.substitution w.typed).symm.sortEq hE w.target
      (hA.substitution w.typed)).right
    refine (Read.ne hu ?_ hd (hr.conv ht)).atExt w
    cases hc with
    | sort => exact .inr ⟨_, rfl⟩
    | pi => exact (hp _ _ rfl).elim
    | ind => exact .inl (.ind fun c => hs _ _ _ _ _ c rfl)
    | quot => exact .inl .quot
    | ne => exact .inl .ne

theorem Normalises.represents (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ x : A) :
    Represents Γ a A x :=
  ((h.read hE).here hΓ).2

theorem Normalises.defeq {b B : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a ⇓ x : A) (hb : E[Γ] ⊢ b ⇓ x : B) : E[Γ] ⊢ a ≡ b : A := by
  have ra := ha.represents hE hΓ
  have rb := hb.represents hE hΓ
  have ht := Defeq.uniqTy hE hΓ (rb.sound (.id hΓ)).right (ra.sound (.id hΓ)).right
  exact ra.defeq hΓ (rb.conv ht)

theorem Normalises.eq_of_defeq {b B : Expr ζ ℓ n} {y : Form E ℓ n .normal}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a ≡ b : A)
    (ha : E[Γ] ⊢ a ⇓ x : A) (hb : E[Γ] ⊢ b ⇓ y : B) : x = y :=
  Read.eq_of_defeq hE hΓ he (ha.read hE) (hb.read hE)

theorem Normalises.eq_of_typeEq {Δ : Ctx ζ ℓ 0 n} {B : Expr ζ ℓ n} {y : Form E ℓ n .normal}
    {v : Level ℓ} (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) (w : E[Δ] ⊢ Subst.id ⊣ Γ)
    (he : E[Δ] ⊢ A ≡ B typ) (ha : E[Γ] ⊢ A ⇓ x : .sort u) (hb : E[Γ] ⊢ B ⇓ y : .sort v) :
    x = y := by
  have h : Extension E Γ Δ Subst.id := ⟨Ren.id, Function.injective_id, fun _ => rfl, w, hΔ⟩
  have ra := (ha.read hE).map h
  have rb := (hb.read hE).map h
  simp only [Expr.subst_id, Extension.rename_id] at ra rb
  exact Read.eq_of_defeq hE hΔ (he.sortEq hE hΔ (ra.typed hΔ)) ra rb

end Metalean.Normalisation
