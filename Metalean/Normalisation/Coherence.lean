/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.NormalForm
public import Metalean.NormalForm.Determinism
public import Metalean.Normalisation.Eliminator

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {u : Level ℓ}
  {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
  {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {as' : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
  {a A : Expr ζ ℓ n} {z : Form E ℓ n .neutral} {x : Form E ℓ n .normal}

theorem Scrutinee.of_not_typeEq {c : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    (hI : InductiveWF E (E.get η).block)
    (hz : (E.get η).block.level{ls} = .zero)
    (hf : IsEmpty (Fin (ι.ctors s c).nfields)) (hunique : ∀ j, j = c)
    (hp : ∀ p, E[Γ] ⊢ ps p ≡ (ps' p).denote Γ : (E.get η).block.paramType ls ps p)
    (ha : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ≡
      (as' i).denote (Γ ++ (E.get η).block.inputTele ls (fun p => (ps' p).denote Γ) i) :
        .sort ((E.get η).block.inputLevels i){ls})
    (hi : ∀ i, E[Γ] ⊢ is i ≡ (is' i).denote Γ : (E.get η).block.indexType ls s ps is i)
    (hne : ¬E[Γ] ⊢ .ind η s ls ps as is ≡
      .ind η s ls ps as (((E.get η).block.ctors s c).targetIndex ls ps fs) typ) :
    Scrutinee Γ η s ls ps' as' is' (.proof (.ind η s ls ps' as' is')) := by
  apply Scrutinee.proof hz
  intro j fs' rs' hj
  obtain rfl := hunique j
  let b₁ : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
  let qs := fun p => (ps' p).denote Γ
  let b₂ : IndArgs ζ ℓ n ι :=
    ⟨η, ls, qs, fun i => (as' i).denote (Γ ++ (E.get η).block.inputTele ls qs i)⟩
  have he := Defeq.indDF (a₁ := b₁) (a₂ := b₂) rfl rfl hp ha hi
  have ht := Defeq.indDF (a₁ := b₁) (a₂ := b₂) rfl rfl hp ha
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
  proof : ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {s ls ps as vs preds sections b is a}
    {ps' : Fin ι.nparams → Form E ℓ n .normal}
    {as' : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
    {is' : Fin (ι.nindices s) → Form E ℓ n .normal},
    e = .recr η s ls ps as vs preds sections b is a →
    (E.get η).block.level{ls} = .zero →
    (∀ p, Read Γ (ps p) ((E.get η).block.paramType ls ps p) (ps' p)) →
    (∀ i, Read (Γ ++ (E.get η).block.inputTele ls ps i) (as i)
      (.sort ((E.get η).block.inputLevels i){ls}) (as' i)) →
    (∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i)) →
    ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ} (w : Extension E Γ Δ σ),
    let qs := fun p => (ps' p).rename w.index
    let bs := fun i => (as' i).rename (Ren.liftN w.index _)
    let js := fun i => (is' i).rename w.index
    Scrutinee Δ η s ls qs bs js (.proof (.ind η s ls qs bs js))

private theorem Stuck.mismatch {c : Fin (ι.nctors s)}
    {fs : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {js : Fin (ι.nindices s) → Expr ζ ℓ n} {js' : Fin (ι.nindices s) → Form E ℓ n .normal}
    {vs : Fin ι.nnestables → Level ℓ}
    {preds sections : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i + 1)}
    {b : BlockElim ζ ℓ n ι}
    (hE : EnvWF E) (hc : SingletonCase E η c)
    (eq : js = ((E.get η).block.ctors s c).targetIndex ls ps fs)
    (hne : is' ≠ js')
    (hi : ∀ i, Read Γ (is i) ((E.get η).block.indexType ls s ps is i) (is' i))
    (hj : ∀ i, Read Γ (js i) ((E.get η).block.indexType ls s ps js i) (js' i)) :
    Stuck E Γ (.recr η s ls ps as vs preds sections b is a) := by
  constructor
  intro ι η s ls qs bs vs preds sections b ks a qs' bs' ks' h
  cases h
  intro hz hp ha hi' m Δ σ w
  subst js
  refine .of_not_typeEq (fs := Subst.comp fs σ) (ps := Subst.comp ps σ)
    (as := fun i => (as i).subst (σ.liftN _)) (is := Subst.comp is σ)
    (hE.entryWF _).block hz hc.fields hc.unique (Read.params (b := ⟨η, ls, ps, as⟩) w hp (.id w.target))
    (fun i => (Read.input (b := ⟨η, ls, ps, as⟩) hE hp ha w i).1.2 (.id w.target)) (fun i => ?_) ?_
  · simpa [Subst.comp] using ((hi' i).atExt w).2.sound (.id w.target)
  intro he
  have ⟨_, _, _, eq⟩ := he.ind_inj hE w.target
  refine hne (funext fun i => Form.rename_injective w.inj ?_)
  have e := eq i
  simp only [Subst.comp, ← Ctor.targetIndex_subst, ← Inductive.indexType_subst] at e
  exact Read.eq_of_defeq hE w.target e ((hi i).map w) ((hj i).map w)

theorem Neutral.typed_subst {m : Nat} {Δ : Ctx ζ ℓ 0 m}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    ∀ σ : Subst ζ ℓ n m, E[Δ] ⊢ σ ⊣ Γ →
    E[Δ] ⊢ a.subst σ : A.subst σ := by
  apply Neutral.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun {n} Γ a _ A _ => ∀ σ : Subst ζ ℓ n m,
      E[Δ] ⊢ σ ⊣ Γ → E[Δ] ⊢ a.subst σ : A.subst σ)
    (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun {_} Γ {_} F {_} fd q _ _ => ChoiceEq E Γ F F fd fd q q)
    (t := h) <;> try ((repeat intro _); exact True.intro)
  next =>
    intro n Γ i ht
    have ⟨_, ht⟩ := ht
    exact fun _ hσ => (Defeq.var ht).substitution hσ
  next =>
    intro n k kind Γ η ls h ht
    have ⟨_, ht⟩ := ht
    exact fun _ hσ => (Defeq.constDF ht).substitution hσ
  next =>
    intro n Γ f f' a a' F A B u _ hr ha _ ih _ _
    exact fun σ hσ => by
      simpa [Expr.inst_subst] using
        (Defeq.defeqDF (hr.defeq.substitution hσ) (ih σ hσ)).app (ha.typed.substitution hσ)
  next =>
    intro n Γ η u v α r β f h a α' r' β' f' h' a' A hα hr hβ hf hp _ he _ _ _ _ _ ih
    exact fun σ hσ =>
      .quotLiftDF (hα.typed.substitution hσ) (by simpa [Quot.relType] using hr.typed.substitution hσ)
        (hβ.typed.substitution hσ) (by simpa using hf.typed.substitution hσ)
        (by rw [← Quot.compatType_subst]; exact hp.typed.substitution hσ)
        ((he.substitution hσ).conv (ih σ hσ))
  next =>
    intro n Γ ι η s c f idx ls ps as is a _ A u hs hidx _ ht _ ih _ σ hσ
    let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
    rw [hs.indices_eq is] at ht
    have hd : E[Δ] ⊢ A.subst σ ≡ (b.subst σ).ind s hs.indices : .sort u := by
      have he : E[Δ] ⊢ A.subst σ ≡ (b.ind s hs.indices).subst σ : .sort u := ht.defeq.substitution hσ
      simpa using he
    have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := b.subst σ) hE hΔ hd.right
    rw [← hidx]
    simpa using hs.projection_hasType hE (.id hΔ) f hp ha (.defeqDF hd (ih σ hσ))
  next =>
    intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a _ _ _ _ _ _ _ _ _
      _ hl _ _ hp ha hP hh hm hc _ hi hj _ _ _ _ _ _ _ _ ihq _ _ σ hσ
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    exact (Defeq.recr (F₁ := F) (F₂ := F) rfl rfl (fun p => (hp p).typed) (fun i => (ha i).typed) rfl
      (fun i => (hP i).typed) (fun i => (hh i).typed) rfl (.inl hl)
      (fun t => (hm t).typed) (fun t c => (hc t c).typed) ihq (fun i => (hi i).typed) hj.typed).substitution hσ
  next => exact .skip
  next => exact fun _ ih => .pi ih
  next => exact .leaf
  next => exact .input
  next =>
    exact fun hr hm hc _ _ _ _ ihq ihe =>
      .nested ihe hr (fun t => (hm t).typed) (fun t c => (hc t c).typed) ihq

theorem Neutral.typed (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ a : A := by
  simpa using h.typed_subst hE hΓ Subst.id (.id hΓ)

theorem projectionType_prop {b : IndArgs ζ ℓ n ι} {c : Fin (ι.nctors s)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : (E.get b.head).block.Projection E s c)
    (f : (ι.ctors s c).Field)
    (ht : E[Γ] ⊢ b.ind s h.indices : .prop) (hm : E[Γ] ⊢ a : b.ind s h.indices) :
    E[Γ] ⊢ h.projectionType E b f a : .prop := by
  have hz := (Defeq.ind_result (a₂ := b) ht).sort_inj hE hΓ
  have ⟨hp, ha, _⟩ := Defeq.ind_typed (a := b) hE hΓ ht
  have hB := (hE.entryWF b.head).block
  have hl {v : Level ι.nlevels} (hv : v ≤ (E.get b.head).block.level) :
      v{b.levels} = .zero := Level.ext fun ν => by
    apply Nat.eq_zero_of_le_zero
    rw [← Level.eval_zero ν, hz, Level.eval_inst, Level.eval_inst]
    exact hv _
  cases f with
  | inl f =>
    have he := h.projection_spec hE (.id hΓ) rfl rfl hp ha f hm
    simpa [Projectible.projectionType, hl (hB.projection_field_level h f)] using he.left
  | inr j =>
    have he := h.recursive_projection_spec hE (.id hΓ) rfl rfl hp ha j hm
    simpa [Projectible.projectionType, hl (hB.projection_recursive_level h j)] using he.left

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
    (motive_8 := fun {_} Γ {_} F {_} fd q x _ => ChoiceRead E Γ F fd q x)
    (t := h) <;> try ((repeat intro _); exact True.intro)
  next => exact ⟨fun h => nomatch h⟩
  next => exact fun _ => ⟨fun h => nomatch h⟩
  next => exact fun _ _ => ⟨fun h => nomatch h⟩
  next => exact fun _ _ => ⟨fun h => nomatch h⟩
  next => exact fun _ _ => ⟨fun h => nomatch h⟩
  next =>
    exact fun hz _ _ _ => ⟨fun h => by
      cases h
      exact fun e => (hz e).elim⟩
  next =>
    exact fun _ hn => ⟨fun h => by
      cases h
      intro hz _ _ _ m Δ σ w
      exact .proof hz fun c => hn.elim c⟩
  next => exact fun _ hc _ _ he hn ihi ihj => .mismatch hE hc he hn ihi ihj
  next =>
    exact fun ha ht _ _ ih =>
      ((ih (Level.succ_ne_zero _) .sortDF .sort (.sort _)).expand ht.defeq).proof ha
  next =>
    intro n Γ a a₀ A A₀ u A' a' hu ht hc ha _ _ iht _ ih
    have hr := ih hu ht.defeq.right hc (iht (Level.succ_ne_zero _) .sortDF .sort (.sort _))
    exact (hr.expand ha.defeq).conv (.ofDefEq ht.defeq.symm)
  next =>
    intro n Γ i _ m Δ σ w u hu hA
    exact .var i
  next =>
    intro n k kind Γ η ls hn ht m Δ σ w u hu hA
    have ⟨_, ht⟩ := ht
    exact ⟨fun w => ⟨.const, ⟨fun h => by
      rw [Expr.wkClosed_subst]
      exact .constDF (by simpa using (ht.substitution w.typed).substitution h)⟩⟩⟩
  next =>
    intro n Γ f f' a a' F A B v _ hr ha _ ihf _ iha m Δ σ w u hu hA
    have ⟨v, v', _, hc, he⟩ := hr.defeq.right.forallE_ty_inv
    have eq := (Defeq.uniqTy hE w.target ((hc.inst_congr ha.typed).substitution w.typed)
      hA).sort_inj hE w.target
    have hv : v.imax v' ≠ .zero := by
      intro h
      have he : v' = .zero := Level.ext fun ν => by simpa using congrArg (Level.eval ν) h
      exact hu (eq.symm.trans he)
    have hs := (he.substitution w.typed).sort_inj hE w.target
    have rf := ihf w (fun e => hv (hs.symm.trans e)) (hr.defeq.left.substitution w.typed)
    exact (rf.conv (.ofDefEq hr.defeq)).app iha
  next =>
    intro n Γ η v₁ v₂ α r β f h a α' r' β' f' h' a' A hα hr hβ _ _ _ he iα ir iβ ifn ip ia
      m Δ σ w u hu hA
    have eq := (Defeq.uniqTy hE w.target (hβ.typed.substitution w.typed) hA).sort_inj hE w.target
    have hz {v : Level ℓ} : Level.max .one v ≠ .zero := by
      intro h
      have he := congrArg (Level.eval fun _ => 1) h
      simp at he
    have ra := ia w hz ((he.substitution w.typed).symm.sortEq hE w.target
      ((Defeq.quotDF hα.typed hr.typed).substitution w.typed)).right
    exact .quotLift (fun e => hu (eq.symm.trans e)) iα ir iβ ifn ip (ra.conv he)
  next =>
    intro n Γ ι η s c f idx ls ps as is a _ A _ hs hidx hm ht _ ih _ m Δ σ w v hv hvtype
    let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
    rw [hs.indices_eq is] at ht
    have hb := (Defeq.ind_result (a₂ := b) ht.defeq.right).conv ht.defeq.right
    have he := TypeEq.ofDefEq ht.defeq
    have hz : (E.get b.head).block.level{b.levels} ≠ .zero := by
      intro hz
      have hm' := (he.substitution w.typed).conv (hm.typed_subst hE w.target σ w.typed)
      have hb₀ : E[Γ] ⊢ b.ind s hs.indices : .sort (E.get b.head).block.level{b.levels} := hb
      rw [hz] at hb₀
      have hm₀ : E[Δ] ⊢ a.subst σ : (b.ind s hs.indices).subst σ := hm'
      have hb' := projectionType_prop (b := b.subst σ) hE w.target hs f
        (by simpa using hb₀.substitution w.typed) (by simpa using hm₀)
      exact hv ((Defeq.uniqTy hE w.target hvtype (by simpa using! hb')).sort_inj hE w.target)
    have ra := ih w hz ((he.symm.substitution w.typed).sortEq hE w.target (hb.substitution w.typed)).right
    rw [← hidx]
    exact Read.proj (b := b) hs hE hz f hb (ra.conv he)
  next =>
    intro n Γ ι η s ls u ps as vs preds sections ms cs qs is a ps' as' _ _ _ _ _ is' _
      hw hl hu hs hp ha _ _ _ _ _ hi hx _ ihw ip ia iP ih im ic iq ii ix _ _ _ _ _ _ _
    let F : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps, as⟩, vs, preds, sections, u, ms, cs, qs⟩
    apply Read.recr (F := F) hE hu hl ip ia iP ih im ic iq ii ix
    intro m Δ σ w
    cases hw with
    | recr hz hn _ =>
      obtain ⟨_, rfl⟩ := hx.ind_ne hz hs hn
      exact .neutral hz hs
    | empty hz | mismatch hz =>
      rw [hx.unique (.of_proof hx.typed (hz ▸ normal_ind hp ha hi))]
      exact ihw.proof rfl hz ip ia ii w
  next => exact fun _ _ _ _ => .sort _
  next => exact fun _ _ id ic _ _ _ _ _ _ => .forallE id ic
  next => exact fun hf _ _ _ _ id ib _ _ hu ht _ _ => .eta hu ht hf id ib
  next => exact fun _ _ iα ir _ _ _ _ _ _ => .quot iα ir
  next => exact fun _ _ _ he iα ir ia _ _ _ _ _ _ => (Read.quotMk iα ir ia).conv he.quotMk_inv.symm
  next =>
    intro n Γ ι η s ls ps as is ps' as' is' _ _ _ ip ia ii _ _ _ _ _ _
    exact Read.ind (b := ⟨η, ls, ps, as⟩) hE ip ia ii
  next =>
    intro n Γ ι η s c ls ps as fs rs _ _ _ _ _ _ _ hz _ he _ _ _ _ ip ia ifs ir _ _ _ _ _ _
    let b : IndArgs ζ ℓ n ι := ⟨η, ls, ps, as⟩
    exact (Read.ctor (b := b) hE hz ip ia ifs ir).conv (Defeq.ctor_result (a₂ := b) he).symm
  next =>
    exact fun hs hz he _ _ _ _ _ _ ip ia ifs ir _ _ _ _ _ _ => .etaStruct hs hE hz ip ia he ifs ir
  next =>
    intro n Γ A T a a' _ hp hs _ _ ht _ _ _ ih _ u d hu hA hc hd
    constructor
    intro m Δ σ w
    have hr := ih w hu ((ht.substitution w.typed).symm.sortEq hE w.target
      (hA.substitution w.typed)).right
    have hrigid : Rigid d ∨ ∃ v, d = .sort v := by
      cases hc with
      | sort => exact .inr ⟨_, rfl⟩
      | pi => exact (hp _ _ rfl).elim
      | ind => exact .inl (.ind fun c => hs _ _ _ _ _ _ c rfl)
      | quot => exact .inl .quot
      | ne => exact .inl .ne
    exact (Read.ne hu hrigid hd (hr.conv ht)).atExt w
  next => exact .skip
  next => exact fun _ ih => .pi ih
  next => exact .leaf
  next => exact .input
  next => exact fun hr _ _ _ _ hm hc hq he => .nested hr hm hc hq he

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

end Metalean.Normalisation
