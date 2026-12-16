/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Normal
public import Metalean.Injectivity.Inversion
import Metalean.Meta.Judgement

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

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {a A : Expr ζ ℓ n}
  {x y : Form E ℓ n .normal}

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

end Metalean.Normalisation
