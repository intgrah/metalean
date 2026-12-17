/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Normal
public import Metalean.Injectivity.Inversion
import Metalean.Meta.Judgement
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Normalisation

open IndSig

variable {ζ : Sigs}

mutual

judgement Image (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Form E ℓ n .normal → Prop where

  E[Γ] ⊢ a : A
  E[Γ] ⊢ A : .prop
  Image E Γ (name E Γ .prop A) p
  ──────────────────── proof {n} {Γ : Ctx ζ ℓ 0 n} {a A p}
  Image E Γ a (.proof p)

  E[Γ] ⊢ a : .forallE A B
  E[Γ] ⊢ .forallE A B : .sort u
  u ≠ .zero
  E[Γ] ⊢ x.denote Γ typ
  Image E Γ (typeName E Γ A) x
  Image E (Γ.snoc (x.denote Γ)) (.app a.wk (.var (Fin.last n))) y
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {a A B u} {x : Form E ℓ n .normal} {y}
  Image E Γ a (.lam x y)

  ValueImage E Γ a (unpack (value E Γ a)) x
  ──────────────────── rigid {n} {Γ : Ctx ζ ℓ 0 n} {a x}
  Image E Γ a x

judgement ValueImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Layer ζ ℓ n (V ζ ℓ n) → Form E ℓ n .normal → Prop where

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {a u}
  ValueImage E Γ a (.sort u) (.sort u)

  E[Γ] ⊢ x.denote Γ typ
  Image E Γ A x
  Image E (Γ.snoc (x.denote Γ)) B y
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {a A B d f} {x : Form E ℓ n .normal} {y}
  ValueImage E Γ a (.pi A B d f) (.forallE x y)

  ∀ p, Image E Γ (ps p) (ps' p)
  ∀ i, Image E Γ (is i) (is' i)
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {a s ls ps is g ps' is'}
  ValueImage E Γ a (.ind η s ls ps is g) (.ind η s ls ps' is')

  ∀ p, Image E Γ (ps p) (ps' p)
  ∀ f, Image E Γ (fs f) (fs' f)
  ∀ r, Image E Γ (rs r) (rs' r)
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {a s c ls ps fs rs vs ws ps' fs' rs'}
  ValueImage E Γ a (.ctor η s c ls ps fs rs vs ws) (.ctor η s c ls ps' fs' rs')

  Image E Γ α x
  Image E Γ r y
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {a η u α r x y}
  ValueImage E Γ a (.quot η u α r) (.quot η u x y)

  E[Γ] ⊢ a : A
  unpack (value E Γ A) = .quot η u α r
  Image E Γ α x
  Image E Γ r y
  Image E Γ t z
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {a A η u α r t d x y z}
  ValueImage E Γ a (.quotMk t d) (.quotMk η u x y z)

  SpineImage E Γ z x
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a z x}
  ValueImage E Γ a (.ne z) (.ne x)

  E[Γ] ⊢ a : .prop
  SpineImage E Γ z x
  ──────────────────── propNe {n} {Γ : Ctx ζ ℓ 0 n} {a z x}
  ValueImage E Γ a (.propNe z) (.ne x)

judgement SpineImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Layer.Spine ζ ℓ n → Form E ℓ n .neutral → Prop where

  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  SpineImage E Γ (.var i) (.var i)

  ──────────────────── const {n k kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind k)} {ls h}
  SpineImage E Γ (.const η ls) (.const η ls h)

  SpineImage E Γ f x
  Image E Γ a y
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a x y}
  SpineImage E Γ (.app f a) (.app x y)

  ∀ p, Image E Γ (ps p) (ps' p)
  SpineImage E Γ a x
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s c ls ps f a ps' x} {h : (E.get η).block.IsStructure s c}
  SpineImage E Γ (.proj η s c ls ps f a) (.proj η h ls ps' f x)

  ∀ p, Image E Γ (σ (RecrBinder.param p).resolve) (ps p)
  ∀ t, Image E Γ (σ (RecrBinder.motive t).resolve) (ms t)
  ∀ t c, Image E Γ (σ (RecrBinder.case t c).resolve) (cs t c)
  ∀ i, Image E Γ (σ (RecrBinder.index i).resolve) (is i)
  Image E Γ (σ RecrBinder.major.resolve) a
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {η : Head ζ (.inductive ι)}
    {s ls u} {σ : Args ζ ℓ n s} {ps ms cs is a}
  SpineImage E Γ (.recr η s ls u σ) (.recr η s ls u ps ms cs is a)

  Image E Γ α α'
  Image E Γ r r'
  Image E Γ β β'
  Image E Γ f f'
  Image E Γ h h'
  SpineImage E Γ a a'
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a α' r' β' f' h' a'}
  SpineImage E Γ (.quotLift η u v α r β f h a) (.quotLift η u v α' r' β' f' h' a')

end

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u : Level ℓ} {a b A : Expr ζ ℓ n} {x y : Form E ℓ n .normal} {z : Form E ℓ n .neutral}

private theorem ValueImage.notProof (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a : A) (hA : E[Γ] ⊢ A : .prop)
    (h : ValueImage E Γ a (unpack (value E Γ a)) x) : False := by
  have he : value E Γ a = ⊥ := (sound hE ha).empty (sound hE hA) (admissible hΓ)
  rw [he, unpack_bot] at h
  cases h

private theorem ValueImage.notLam {B : Expr ζ ℓ (n + 1)}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : .forallE A B)
    (h : ValueImage E Γ a (unpack (value E Γ a)) x) : False := by
  have he := (sound hE ha).fixed (admissible hΓ)
  rw [eval_pi, project_pi] at he
  unfold value at h
  rw [← he] at h
  unfold lam at h
  split at h
  · rw [unpack_bot] at h
    cases h
  · rw [unpack_pack] at h
    cases h

theorem Image.unique (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h₁ : Image E Γ a x) (h₂ : Image E Γ a y) : x = y := by
  induction h₁ using Image.rec
    (motive_2 := fun Γ a d x _ => E[Γ] ⊢ ok → ∀ {y}, ValueImage E Γ a d y → x = y)
    (motive_3 := fun Γ z x _ => E[Γ] ⊢ ok → ∀ {y}, SpineImage E Γ z y → x = y)
  case proof ha hA _ ih =>
    cases h₂ with
    | proof hb hB hp =>
      have he := (Defeq.uniqTy hE hΓ ha hb).sortEq hE hΓ hA
      rw [← name_eq (.ofDefEq .sortDF) he] at hp
      rw [ih hΓ hp]
    | lam hb hB hz => exact (hz ((Defeq.uniqTy hE hΓ hb ha).level_eq hE hΓ hB hA)).elim
    | rigid hv => exact (hv.notProof hE hΓ ha hA).elim
  case lam ha hA hz ht _ _ ih₁ ih₂ =>
    cases h₂ with
    | proof hb hB => exact (hz ((Defeq.uniqTy hE hΓ ha hb).level_eq hE hΓ hA hB)).elim
    | lam hb _ _ _ hd hc =>
      have ⟨he, _, _⟩ := (Defeq.uniqTy hE hΓ ha hb).forallE_inj hE hΓ
      rw [← typeName_eq he] at hd
      obtain rfl := ih₁ hΓ hd
      rw [ih₂ (hΓ.snoc ht) hc]
    | rigid hv => exact (hv.notLam hE hΓ ha).elim
  case rigid hv ih =>
    cases h₂ with
    | proof ha hA => exact (hv.notProof hE hΓ ha hA).elim
    | lam ha => exact (hv.notLam hE hΓ ha).elim
    | rigid hw => exact ih hΓ hw
  case sort h₂ | var h₂ | const h₂ => cases h₂; rfl
  case pi hA _ _ ih₁ ih₂ hΓ _ h₂ =>
    cases h₂ with
    | pi _ hd hc =>
      obtain rfl := ih₁ hΓ hd
      rw [ih₂ (hΓ.snoc hA) hc]
  case ind ihp ihi hΓ _ h₂ =>
    cases h₂ with
    | ind hp hi => rw [funext fun p => ihp p hΓ (hp p), funext fun i => ihi i hΓ (hi i)]
  case ctor ihp ihf ihr hΓ _ h₂ =>
    cases h₂ with
    | ctor hp hf hr =>
      rw [funext fun p => ihp p hΓ (hp p), funext fun f => ihf f hΓ (hf f),
        funext fun r => ihr r hΓ (hr r)]
  case quot ihα ihr hΓ _ h₂ =>
    cases h₂ with
    | quot hα hr => rw [ihα hΓ hα, ihr hΓ hr]
  case quotMk ha hA _ _ _ ihα ihr iht hΓ _ h₂ =>
    cases h₂ with
    | quotMk hb hB hα hr ht =>
      rw [← typeValue_eq hE hΓ (Defeq.uniqTy hE hΓ ha hb), hA] at hB
      cases hB
      rw [ihα hΓ hα, ihr hΓ hr, iht hΓ ht]
  case ne ih hΓ _ h₂ =>
    cases h₂ with
    | ne h => rw [ih hΓ h]
  case propNe _ ih hΓ _ h₂ =>
    cases h₂ with
    | propNe _ h => rw [ih hΓ h]
  case app ihf iha hΓ _ h₂ =>
    cases h₂ with
    | app hf ha => rw [ihf hΓ hf, iha hΓ ha]
  case proj ihp iha hΓ _ h₂ =>
    cases h₂ with
    | proj hp ha => rw [funext fun p => ihp p hΓ (hp p), iha hΓ ha]
  case recr ihp ihm ihc ihi iha hΓ _ h₂ =>
    cases h₂ with
    | recr hp hm hc hi ha =>
      rw [funext fun p => ihp p hΓ (hp p), funext fun t => ihm t hΓ (hm t),
        funext fun t => funext fun c => ihc t c hΓ (hc t c),
        funext fun i => ihi i hΓ (hi i), iha hΓ ha]
  case quotLift ihα ihr ihβ ihf ihh iha hΓ _ h₂ =>
    cases h₂ with
    | quotLift hα hr hβ hf hh ha =>
      rw [ihα hΓ hα, ihr hΓ hr, ihβ hΓ hβ, ihf hΓ hf, ihh hΓ hh, iha hΓ ha]

private theorem Image.ne_value (h : Image E Γ a (.ne z)) (hp : ¬E[Γ] ⊢ a : .prop) :
    ∃ s, value E Γ a = pack (.ne s) := by
  have .rigid hv := h
  generalize e : unpack (value E Γ a) = v at hv
  cases hv with
  | ne => exact ⟨_, by simpa using congrArg pack e⟩
  | propNe ha => exact (hp ha).elim

private theorem imageOfNeutral (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    {s : Layer.Spine ζ ℓ n} (h : Reflects E Γ (valuation E Γ) a s (x.denote Γ))
    (hs : SpineImage E Γ s z) (hx : Rigid x ∨ ∃ v, x = .sort v)
    (hu : u ≠ .zero) (ht : E[Γ] ⊢ x.denote Γ : .sort u) (hi : Image E Γ (x.denote Γ) x)
    (he : E[Γ] ⊢ a ≡ b : A) : Image E Γ b (.ne z) := by
  have hv : value E Γ a =
      project E Γ (name E Γ (x.denote Γ) a) (value E Γ (x.denote Γ), pack (.ne s)) := h.eq
  apply Image.rigid
  rw [← value_eq hE hΓ he]
  rcases hx with hx | ⟨v, rfl⟩
  · suffices value E Γ a = pack (.ne s) by
      rw [this, unpack_pack]
      exact .ne hs
    cases hx with
    | ne =>
      have ⟨_, hA⟩ := hi.ne_value fun hp => hu ((Defeq.uniqTy hE hΓ ht hp).sort_inj hE hΓ)
      rw [hv, hA, project_ne]
    | quot =>
      have e := ht.quot_inv.sort_inj hE hΓ
      rw [hv, Form.denote, value, eval_eq, evaluate, project_unfold, next, unpack_pack, reflect]
      simp [← e, hu]
    | ind hn =>
      have e := ht.ind_result.sort_inj hE hΓ
      rw [hv, Form.denote, value, eval_eq, evaluate, inductiveCode, project_unfold, next, unpack_pack, reflect]
      simp [← e, hu, hn]
  · simp only [Form.denote] at h
    unfold value
    rw [h.sort]
    by_cases hv : v = .zero
    · subst v
      simp
      exact .propNe (he.retype hE hΓ h.typed).right hs
    simp [hv]
    exact .ne hs

private theorem lam_body {B e : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (hd : E[Γ] ⊢ A typ) (hb : E[Γ.snoc A] ⊢ e : B)
    (he : E[Γ] ⊢ .lam A e ≡ b : .forallE A B) :
    E[Γ.snoc A] ⊢ e ≡ .app b.wk (.var (Fin.last n)) : B := by
  have hv := CtxWF.varLast (hΓ.snoc hd)
  have hw := he.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_lam (Nat.le_refl n)] at hw
  have h := ((hb.wkFrom Γ #t[A] A).beta_inst hv).symm.trans (hw.app hv)
  simpa! [Expr.wk, Expr.inst_wkFrom_last] using h

private abbrev Quoted (Γ : Ctx ζ ℓ 0 n) (x : Form E ℓ n .normal) :=
  ∀ {b A}, E[Γ] ⊢ x.denote Γ ≡ b : A → Image E Γ b x

private abbrev Reflected (Γ : Ctx ζ ℓ 0 n) (z : Form E ℓ n .neutral) :=
  ∀ {A}, E[Γ] ⊢ z.denote Γ : A →
    ∃ s, SpineImage E Γ s z ∧ Reflects E Γ (valuation E Γ) (z.denote Γ) s A

private theorem Normal.image {k} {x : Form E ℓ n k} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ x nf) :
    Kind.rec (motive := fun k => Form E ℓ n k → Prop) (Quoted Γ) (Reflected Γ) k x := by
  induction h with
  | @proof _ Γ p _ ht hw ih =>
    have hw : E[Γ] ⊢ witness E Γ (p.denote Γ) : p.denote Γ :=
      Classical.epsilon_spec (p := fun a => E[Γ] ⊢ a : p.denote Γ) hw
    intro b A he
    exact .proof (he.retype hE hΓ hw).right ht (ih hΓ (eq_name ht))
  | sort =>
    intro b A he
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, unpack_pack]
    exact .sort
  | forallE _ _ id ic =>
    intro b A he
    have ⟨_, _, h₁, h₂, _⟩ := he.left.forallE_ty_inv
    have e := eq_typeName ⟨_, h₁⟩
    have ec := eq_typeName ⟨_, Defeq.snocConvTy e h₂⟩
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_pi, pi, unpack_pack]
    simp only [Expr.subst_id, Subst.lift_id]
    exact .pi ⟨_, h₁⟩ (id hΓ (e.sortEq hE hΓ h₁))
      (ic (hΓ.snoc ⟨_, h₁⟩) ((e.symm.snocConvTy ec).sortEq hE (hΓ.snoc ⟨_, h₁⟩) h₂))
  | lam _ _ hu ht ha id ib =>
    intro b A he
    have ⟨_, hd, hb, e⟩ := ha.lam_inv
    have he := e.conv (he.retype hE hΓ ha)
    have ⟨_, h₁⟩ := hd
    exact .lam he.right (e.sortEq hE hΓ ht).right hu hd
      (id hΓ ((eq_typeName hd).sortEq hE hΓ h₁)) (ib (hΓ.snoc hd) (lam_body hΓ hd hb he))
  | ind _ _ ip ii =>
    intro b A he
    have ⟨hp, hi⟩ := he.left.ind_typed hE
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, inductiveCode, unpack_pack]
    simp only [Expr.subst_id]
    exact .ind (fun p => ip p hΓ (eq_name (hp p))) (fun i => ii i hΓ (eq_name (hi i)))
  | ctor hz _ _ _ ip ifs ir =>
    intro b A he
    have ⟨hp, hf, hr⟩ := he.left.ctor_typed hE
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate]
    simp [constructorValue, hz]
    exact .ctor (fun p => ip p hΓ (eq_name (hp p))) (fun f => ifs f hΓ (eq_name (hf f)))
      (fun r => ir r hΓ (eq_name (hr r)))
  | quot _ _ iα ir =>
    intro b A he
    have ⟨hα, hr⟩ := he.left.quot_formation_inv
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, unpack_pack]
    simp only [Expr.subst_id]
    exact .quot (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr))
  | quotMk hu _ _ _ iα ir ia =>
    intro b A he
    have ⟨hα, hr, ha⟩ := he.left.quotMk_typed
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, Metalean.quotMk]
    simp [hu]
    refine .quotMk (he.left.quotMk_inv.conv he.right) ?_ (iα hΓ (eq_name hα))
      (ir hΓ (eq_name hr)) (ia hΓ (eq_name ha))
    rw [value, eval_eq, evaluate, unpack_pack]
    simp
  | ne _ _ hx hu ht ha ia it =>
    intro b A he
    have ⟨_, hs, hv⟩ := ia hΓ ha
    exact imageOfNeutral hE hΓ hv hs hx hu ht (it hΓ ht) he
  | var =>
    intro A ha
    exact ⟨_, .var, .var hE hΓ ha⟩
  | @const _ _ _ _ _ _ h =>
    intro A ha
    exact ⟨_, .const, (Reflects.const h ha).conv hE hΓ ha.const_inv.symm⟩
  | app _ _ iff ia =>
    intro A ha
    have ⟨_, _, hf, ht, he⟩ := ha.app_inv
    have ⟨_, hs, hv⟩ := iff hΓ hf
    exact ⟨_, .app hs (ia hΓ (eq_name ht)), (hv.app hE (admissible hΓ) ht).conv hE hΓ he.symm⟩
  | @proj _ _ _ _ _ _ h _ _ f _ _ _ hz ip ia =>
    intro A ha
    rw [Form.denote, h.projTerm_eq_recr] at ha
    have ⟨_, hp, _, _, _, ht⟩ := ha.recr_typed hE
    have ⟨_, hs, hv⟩ := ia hΓ ht
    have hv := hv.proj hE (admissible hΓ) h hz hp f
    rw [← h.projTerm_eq_recr] at ha
    exact ⟨_, .proj (fun p => ip p hΓ (eq_name (hp p))) hs,
      hv.conv hE hΓ (Defeq.uniqTy hE hΓ hv.typed ha)⟩
  | @recr _ Γ _ η s ls u ps ms cs is a _ _ _ _ _ _ _ hs ip im ic ii ia =>
    intro A ha
    have ⟨_, hp, hm, hc, hi, ht⟩ := ha.recr_typed hE
    refine ⟨_, ?_, (Reflects.recr ha ?_ ?_).conv hE hΓ ha.recr_result.symm⟩
    · have e := canonical_at (E := E) (Δ := Γ) (η := η) (ls := ls) u
        (fun p => (ps p).denote Γ) (fun t => (ms t).denote Γ) (fun t c => (cs t c).denote Γ)
        (fun i => (is i).denote Γ) (a.denote Γ) Subst.id
      simp only [Subst.comp_id, Expr.subst_id] at e
      refine .recr (fun p => ?_) (fun t => ?_) (fun t c => ?_) (fun i => ?_) ?_
      · rw [e, Inductive.recrSubst_param]
        exact ip p hΓ (eq_name (hp p))
      · rw [e, Inductive.recrSubst_motive]
        exact im t hΓ (eq_name (hm t))
      · rw [e, Inductive.recrSubst_case]
        exact ic t c hΓ (eq_name (hc t c))
      · rw [e]
        simpa [Inductive.recrBinderType] using ii i hΓ (eq_name (hi i))
      · rw [e, Inductive.recrSubst_major]
        exact ia hΓ (eq_name ht)
    · intro hz
      cases hs with
      | proof h => exact (hz h).elim
      | neutral =>
        refine (ia hΓ ht).ne_value fun he => ?_
        have eq := congrArg unpack (typeValue_eq hE hΓ (Defeq.uniqTy hE hΓ ht he))
        simp [Expr.prop, value, eval_eq E Γ (.ind ..), eval_eq E Γ (.sort ..), evaluate,
          inductiveCode] at eq
    intro hz
    cases hs with
    | neutral h => exact (h hz).elim
    | proof _ hn => exact noMatch hE hp hi hn
  | @quotLift _ _ η _ _ _ _ _ _ _ _ hu _ _ _ _ _ _ _ iα ir iβ iff ih ia =>
    intro A ha
    have ⟨hα, hr, hβ, hf, hh, ht⟩ := ha.quotLift_typed (hE.eqBlock η)
    have ⟨_, hs, hv⟩ := ia hΓ ht
    refine ⟨_, ?_, (hv.quotLift hu ha).conv hE hΓ ha.quotLift_inv.symm⟩
    exact .quotLift (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr)) (iβ hΓ (eq_name hβ))
      (iff hΓ (eq_name hf)) (ih hΓ (eq_name hh)) hs

theorem Normal.denote_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x nf) (hy : E[Γ] ⊢ y nf) (he : E[Γ] ⊢ x.denote Γ ≡ y.denote Γ : A) :
    x = y :=
  Image.unique hE hΓ (hx.image hE hΓ he) (hy.image hE hΓ he.right)

end Metalean.Normalisation
