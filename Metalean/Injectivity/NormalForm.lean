/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Inversion
public import Metalean.NormalForm.Normal

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean

open scoped Domain

section Reflection

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat}

/-- The value of `a` is the projection of the neutral spine `z` at the interpreted type `A`. -/
structure Reflects (E : Env ζ) (Γ : Ctx ζ ℓ 0 n)
    (a : Expr ζ ℓ n) (z : Layer.Spine ζ ℓ n) (A : Expr ζ ℓ n) : Prop where
  typed : E[Γ] ⊢ a : A
  eq : E[Γ]⟦a⟧ = project E Γ (name E Γ A a) (E[Γ]⟦A⟧, pack (.ne z))

variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n}
  {A T f a : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {z : Layer.Spine ζ ℓ n}

theorem Reflects.conv (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ha : Reflects E Γ a z A)
    (he : E[Γ] ⊢ A ≡ T typ) : Reflects E Γ a z T :=
  ⟨he.conv ha.typed, ha.eq.trans
    congr(project E Γ $(name_eq he ha.typed) ($(typeValue_eq hE hΓ he), pack (.ne z)))⟩

theorem Reflects.sort {u : Level ℓ} (ha : Reflects E Γ a z (.sort u)) :
    unpack (E[Γ]⟦a⟧) = if u.rel then .ne z else .propNe z := by
  rw [ha.eq, value, eval_eq E Γ (.sort _), evaluate, project_unfold, next, unpack_pack, reflect]
  split <;> simp

theorem Reflects.var {i : Fin n} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ .var i : A) :
    Reflects E Γ (.var i) (.var i) A :=
  Reflects.conv hE hΓ ⟨hΓ.var i, (eval_eq ..).trans (valuation_eq E Γ i)⟩ ht.var_inv.symm

theorem Reflects.const {k : Nat} {kind : ConstKind} {η : Head ζ (.const kind k)}
    {ls : Fin k → Level ℓ} (h : kind ≠ .def) (ht : E[Γ] ⊢ .const η ls : A) :
    Reflects E Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := by
  refine ⟨ht.const_inv.conv ht, ?_⟩
  have he : constant (fun _ => eval E Γ) η ls (E.get η) = pack (.ne (.const η ls)) := by
    cases kind with
    | «def» => exact (h rfl).elim
    | _ => cases E.get η; rfl
  simp [value, eval_eq E Γ (.const ..), evaluate, eval_closed, he]

theorem Reflects.app (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : Reflects E Γ f z (.forallE A B)) (ha : E[Γ] ⊢ a : A) :
    Reflects E Γ (.app f a) (.app z (name E Γ A a)) (B.inst a) := by
  have w := admissible hΓ
  have ⟨hf, hval⟩ := h
  refine ⟨.app hf ha, ?_⟩
  unfold value at hval ⊢
  have ⟨_, hπ⟩ := hf.regular
  have ⟨_, _, hA, hB, _⟩ := hπ.forallE_ty_inv
  have ht := w.refl.sub ha
  have e := eq_typeName (w.refl.type hA).left
  have p := (sound hE ha).fixed w
  have j := w.refl.extend (sound hE hA) (eq_name ht) p
  have d := body_point (B := B) (ρ := valuation E Γ) (e.conv (eq_name ht).right)
    (name_eq e (eq_name ht)).symm (E[Γ; Subst.id; valuation E Γ]⟦a⟧)
  rw [p, ← (sound hE hB).agrees j, ← eval_inst] at d
  rw [eval_app, hval, eval_pi, project_pi, app_lam, bind_typed _ (e.conv ht)]
  simp only [ContinuousHom.ofFun_apply, ← name_eq e ht, p, d]
  simp [app_name ha hB hf]

theorem Reflects.quotLift {η : Head ζ .init_quot} {u v : Level ℓ} {α r β h : Expr ζ ℓ n}
    (ha : Reflects E Γ a z (.quot η u α r))
    (ht : E[Γ] ⊢ .quotLift η u v α r β f h a : T) :
    Reflects E Γ (.quotLift η u v α r β f h a) (liftSpine E Γ η u v α r β f h z) β := by
  refine ⟨ht.quotLift_inv.conv ht, ?_⟩
  have hv := ha.eq
  unfold value at hv ⊢
  rw [eval_eq E Γ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect] at hv
  simp [eval_eq E Γ (.quotLift ..), evaluate, hv, liftAt]

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {b : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}

theorem Reflects.projections (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : Projectible ι s c) (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (ht : Reflects E Γ a z (b.ind s h.indices)) :
    (∀ f : Fin (ι.ctors s c).nfields, Reflects E Γ (.proj f.val a) (.proj f.val z)
      (h.projType E b f a)) ∧
    ∀ i : Fin (ι.ctors s c).nposFields,
    Reflects E Γ (.proj ((ι.ctors s c).nfields + i.val) a) (.proj ((ι.ctors s c).nfields + i.val) z)
      (h.projPositiveType E b i a) := by
  have w := admissible hΓ
  have j : Block E Γ (E.get b.head).block :=
    (interpret_prefix (Δ := Γ) hE .refl).2 b.head
  have hl : (E.get b.head).block.level{b.levels}.rel := by simp [hz]
  have ⟨_, hA⟩ := ht.typed.regular
  have ⟨hp, ha, _⟩ := hA.ind_typed hE hΓ
  have hp' p := sound (Δ := Γ) hE (hp p)
  have ha' i := sound (Δ := Γ) hE (ha i)
  have ⟨hn, hk⟩ := projection_names hE h w ht.typed
  simp only [Expr.subst_id, IndArgs.subst_id] at hn hk
  have he := ht.eq
  unfold value at he
  simp only [IndArgs.ind, eval_eq E Γ (.ind ..), evaluate, IndArgs.subst_id, Subst.comp_id,
    project_record h hl, unpack_pack, Layer.components, Layer.field_ne, Layer.posField_ne] at he
  have eq := congrArg (fun x => (unpack x).components) he.symm
  simp only [components_withFields_ctor] at eq
  have hv (f : Fin (ι.ctors s c).nfields) := projectionValue_of_components eq (.inl f)
  simp only [CtorSig.Field.index, Sum.elim_inl] at hv
  have e := eq_indArgsName (a₁ := b) hE hΓ hp ha
  have ef f := h.projTerm_congr hE f e (eq_name ht.typed)
  have hf f := sound (Δ := Γ) hE (ef f).left
  constructor
  · intro f
    refine ⟨(ef f).left, ?_⟩
    have hd := j.fieldType w hp' hf (fun p => by simpa using e.params p)
      (fun i => by simpa [Projectible.projType] using ef i) f
    simp only [eval_proj, hv] at hd
    unfold value
    rw [hn f, eval_proj, hv f, projectField]
    simp only [Projectible.projType, hd]
    rfl
  · intro i
    have hargs : E[Γ] ⊨[Γ] b ≡ b args := ⟨rfl, rfl, hp', ha'⟩
    refine ⟨h.projPositive_congr hE (.id hΓ) i hargs.eq ht.typed, ?_⟩
    have ⟨hΞ, _⟩ := j.fieldTele hE hΓ hargs s c
    have hd := apps_fieldFamily w hΞ hf (fun f => by simpa [Projectible.projType] using ef f)
      i (j.posField hE hΓ hargs c i)
    simp only [eval_proj, hv] at hd
    unfold value
    rw [hk i, eval_proj]
    simp only [Projectible.projPositiveType, ← hd]
    exact projectionValue_of_components eq (.inr i)

theorem noMatch (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) {X : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ b.ind s is : X)
    (hn : ∀ c fs rs, ¬E[Γ] ⊢ b.ctor s c fs rs : b.ind s is) :
    ¬∃ v, Matches E Γ s (indArgsName E Γ b) (indexNames E Γ b s is) v := by
  intro ⟨⟨c, fs, rs⟩, d, hd, he⟩
  have ⟨_, hT⟩ := hd.regular
  have ⟨hargs, hi⟩ := indName_inj hE hΓ he hT ht
  have ⟨_, _, hf, hr⟩ := hd.ctor_typed hE hΓ
  exact hn c fs rs (.defeqDF (.indDF hargs.head hargs.levels hargs.params hargs.inputs hi)
    (Defeq.ctor_congr hE (.id hΓ) hargs hf hr).right)

theorem Reflects.recr {F : Eliminator ζ ℓ n ι}
    (ht : E[Γ] ⊢ F.apply s is a : T)
    (hd : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      ∃ z, (unpack (E[Γ]⟦a⟧)).major = pack (.ne z))
    (hp : (E.get F.args.head).block.level{F.args.levels} = .zero →
      ¬∃ v, Matches E Γ s (indArgsName E Γ F.args) (indexNames E Γ F.args s is) v) :
    Reflects E Γ (F.apply s is a)
      (.recr (canonical E Γ F) s (indexNames E Γ F.args s is) (name E Γ (F.args.ind s is) a))
      (Inductive.motiveResult (F.motive s) is a) := by
  refine ⟨ht.recr_result.conv ht, ?_⟩
  unfold value at hd ⊢
  rw [eval_eq, Eliminator.apply, Eliminator.blockElim, evaluate, recursor,
    Eliminator.subst_id, Subst.comp_id, Expr.subst_id]
  by_cases hz : (E.get F.args.head).block.level{F.args.levels} = .zero
  · have hl : ¬(E.get (canonical E Γ F).args.head).block.level{(canonical E Γ F).args.levels}.rel :=
      by
      simp [canonical, indArgsName, hz]
    have hn : ¬∃ v, Matches E Γ s (canonical E Γ F).args (indexNames E Γ F.args s is) v := hp hz
    rw [eliminate, ite_eq_right hl, dite_eq_right hn]
    rfl
  have ⟨_, he⟩ := hd hz
  have hl : (E.get (canonical E Γ F).args.head).block.level{(canonical E Γ F).args.levels}.rel := by
    simp [canonical, indArgsName, hz]
  rw [eliminate, ite_eq_left hl, he, unpack_pack, dataCase]
  rfl

end Reflection

section Spine

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

theorem TypeEq.spine_inj {a₁ a₂ : Expr ζ ℓ n} {z₁ z₂ : Layer.Spine ζ ℓ n} {u₁ u₂ : Level ℓ}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ a₁ ≡ a₂ typ)
    (h₁ : Reflects E Γ a₁ z₁ (.sort u₁))
    (h₂ : Reflects E Γ a₂ z₂ (.sort u₂)) : z₁ = z₂ := by
  have e := congrArg unpack (typeValue_eq hE hΓ he)
  simp only [h₁.sort, h₂.sort] at e
  split at e <;> split at e <;> cases e <;> rfl

theorem TypeEq.var_inj (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) {i₁ i₂ : Fin n}
    (h : E[Γ] ⊢ .var i₁ ≡ .var i₂ typ) : i₁ = i₂ := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  exact Layer.Spine.var.inj (h.spine_inj hE hΓ (.var hE hΓ h₁) (.var hE hΓ h₂))

theorem TypeEq.const_inj {k : Nat} {kind : ConstKind} {η₁ η₂ : Head ζ (.const kind k)}
    {ls₁ ls₂ : Fin k → Level ℓ} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (hk : kind ≠ .def)
    (h : E[Γ] ⊢ .const η₁ ls₁ ≡ .const η₂ ls₂ typ) : η₁ = η₂ ∧ ls₁ = ls₂ := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  simpa using h.spine_inj hE hΓ (.conv hE hΓ (.const hk h₁) h₁.const_inv.symm)
    (.conv hE hΓ (.const hk h₂) h₂.const_inv.symm)

theorem TypeEq.var_app_inj (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) {i₁ i₂ : Fin n}
    {a₁ a₂ : Expr ζ ℓ n} (h : E[Γ] ⊢ .app (.var i₁) a₁ ≡ .app (.var i₂) a₂ typ) :
    i₁ = i₂ ∧ ∃ A, E[Γ] ⊢ a₁ ≡ a₂ : A := by
  have ⟨_, h₁⟩ := h.left
  have ⟨_, h₂⟩ := h.right
  have ⟨_, _, hf₁, ha₁, ht₁⟩ := h₁.app_inv
  have ⟨_, _, hf₂, ha₂, ht₂⟩ := h₂.app_inv
  have e := h.spine_inj hE hΓ
    (.conv hE hΓ (.app hE hΓ (.var hE hΓ hf₁) ha₁) ht₁.symm)
    (.conv hE hΓ (.app hE hΓ (.var hE hΓ hf₂) ha₂) ht₂.symm)
  have ⟨hi, ha⟩ := Layer.Spine.app.inj e
  obtain rfl := Layer.Spine.var.inj hi
  have ⟨hd, _, _⟩ := (hf₁.var_inv.trans hf₂.var_inv.symm).forallE_inj hE hΓ
  exact ⟨rfl, _, of_name_eq hd ha₁ ha₂ ha⟩

end Spine

namespace Normalisation

variable {ζ : Sigs}

set_option hygiene false in
notation:65 (name := Image.notation) E "[" Γ "]" " ⊨ " a:66 " ⇓ " x:66 => Image E Γ a x

set_option hygiene false in
notation:65 (name := ValueImage.notation)
  E "[" Γ "]" " ⊨ " "[" a "] " v:66 " ⇓ᵥ " x:66 => ValueImage E Γ a v x

set_option hygiene false in
notation:65 (name := SpineImage.notation) E "[" Γ "]" " ⊨ " z:66 " ⇓ₙₑ " x:66 => SpineImage E Γ z x

set_option hygiene false in
notation:65 (name := ChoiceImage.notation)
  E "[" Γ "]" " ⊨ " "[" fd "] " q:66 " ⇓ " x:66 => ChoiceImage E Γ fd q x

mutual

/--
The normal form is an image of the term class in the domain model. This relation can
be used before a normalisation derivation for a representative is available.
-/
judgement Image (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Nf E ℓ n → Prop where

  E[Γ] ⊢ a : A
  E[Γ] ⊢ A : .prop
  E[Γ] ⊨ name E Γ .prop A ⇓ p
  ──────────────────── proof {n} {Γ : Ctx ζ ℓ 0 n} {a A p}
  E[Γ] ⊨ a ⇓ .proof p

  E[Γ] ⊢ a : .forallE A B
  E[Γ] ⊢ .forallE A B : .sort u
  u ≠ .zero
  E[Γ] ⊢ x.denote Γ typ
  E[Γ] ⊨ typeName E Γ A ⇓ x
  E[Γ.snoc (x.denote Γ)] ⊨ .app a.wk (.var (Fin.last n)) ⇓ y
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {a A B u} {x : Nf E ℓ n} {y}
  E[Γ] ⊨ a ⇓ .lam x y

  E[Γ] ⊨ [a] unpack (unpack (E[Γ]⟦a⟧)).major ⇓ᵥ x
  ──────────────────── rigid {n} {Γ : Ctx ζ ℓ 0 n} {a x}
  E[Γ] ⊨ a ⇓ x

/-- A rigid normal form is obtained by inspecting the outer layer of the semantic value. -/
judgement ValueImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Layer ζ ℓ n (V ζ ℓ n) → Nf E ℓ n → Prop where

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {a u}
  E[Γ] ⊨ [a] .sort u ⇓ᵥ .sort u

  E[Γ] ⊢ x.denote Γ typ
  E[Γ] ⊨ A ⇓ x
  E[Γ.snoc (x.denote Γ)] ⊨ B ⇓ y
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {a A B d f} {x : Nf E ℓ n} {y}
  E[Γ] ⊨ [a] .pi A B d f ⇓ᵥ .forallE x y

  IndArgsImage E Γ b ps as
  ∀ i, E[Γ] ⊨ is i ⇓ is' i
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {a s is f g ps as is'}
  E[Γ] ⊨ [a] .ind b s is f g ⇓ᵥ .ind b.head s b.levels ps as is'

  IndArgsImage E Γ b ps as
  ∀ f, E[Γ] ⊨ fs f ⇓ fs' f
  ∀ r, E[Γ] ⊨ rs r ⇓ rs' r
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι}
    {a s c fs rs vs ws ps as fs' rs'}
  E[Γ] ⊨ [a] .ctor b s c fs rs vs ws ⇓ᵥ .ctor b.head s c b.levels ps as fs' rs'

  E[Γ] ⊨ α ⇓ x
  E[Γ] ⊨ r ⇓ y
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {a η u α r x y}
  E[Γ] ⊨ [a] .quot η u α r ⇓ᵥ .quot η u x y

  E[Γ] ⊢ a : A
  unpack (E[Γ]⟦A⟧) = .quot η u α r
  E[Γ] ⊨ α ⇓ x
  E[Γ] ⊨ r ⇓ y
  E[Γ] ⊨ t ⇓ z
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {a A η u α r t d x y z}
  E[Γ] ⊨ [a] .quotMk t d ⇓ᵥ .quotMk η u x y z

  ∀ u, E[Γ] ⊢ a : .sort u → unpack (E[Γ]⟦a⟧) = .ne z
  E[Γ] ⊨ z ⇓ₙₑ x
  ──────────────────── ne {n} {Γ : Ctx ζ ℓ 0 n} {a z x}
  E[Γ] ⊨ [a] .ne z ⇓ᵥ .ne x

  E[Γ] ⊢ a : .prop
  E[Γ] ⊨ z ⇓ₙₑ x
  ──────────────────── propNe {n} {Γ : Ctx ζ ℓ 0 n} {a z x}
  E[Γ] ⊨ [a] .propNe z ⇓ᵥ .ne x

/--
A neutral spine gives a neutral form by taking images of its arguments and elimination data.
-/
judgement SpineImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Layer.Spine ζ ℓ n → Neu E ℓ n → Prop where

  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {i}
  E[Γ] ⊨ .var i ⇓ₙₑ .var i

  ──────────────────── const {n k kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind k)} {ls h}
  E[Γ] ⊨ .const η ls ⇓ₙₑ .const η ls h

  E[Γ] ⊨ f ⇓ₙₑ x
  E[Γ] ⊨ a ⇓ y
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f a x y}
  E[Γ] ⊨ .app f a ⇓ₙₑ .app x y

  E[Γ] ⊨ a ⇓ₙₑ x
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {idx a x}
  E[Γ] ⊨ .proj idx a ⇓ₙₑ .proj idx x

  IndArgsImage E Γ F.args ps as
  ∀ i, let Δ := Γ ++ (E.get F.args.head).block.inputTele F.args.levels (fun p => (ps p).denote Γ) i
    E[Δ.snoc ((as i).denote Δ)] ⊨ F.predicates i ⇓ preds i
  ∀ i, let Δ := Γ ++ (E.get F.args.head).block.inputTele F.args.levels (fun p => (ps p).denote Γ) i
    E[Δ.snoc ((as i).denote Δ)] ⊨ F.sections i ⇓ sections i
  ∀ t, E[Γ] ⊨ F.motive t ⇓ ms t
  ∀ t c, E[Γ] ⊨ F.minor t c ⇓ cs t c
  ∀ t c j,
    let C := (E.get F.args.head).block.ctors t c
    let ps' := fun p => (ps p).denote Γ
    E[Γ ++ C.ordinaryFieldTele F.args.levels ps'] ⊨
      [(C.positive j){F.args.levels}.subst (Subst.liftN ps' _)] F.choices t c j ⇓ qs t c j
  ∀ i, E[Γ] ⊨ is i ⇓ is' i
  E[Γ] ⊨ a ⇓ x
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι}
    {s ps as preds sections ms cs qs is is' a x}
  E[Γ] ⊨ .recr F s is a ⇓ₙₑ
    .recr F.args.head s F.args.levels ps as F.predLevels preds sections ⟨F.level, ms, cs, qs⟩ is' x

  E[Γ] ⊨ α ⇓ α'
  E[Γ] ⊨ r ⇓ r'
  E[Γ] ⊨ β ⇓ β'
  E[Γ] ⊨ f ⇓ f'
  E[Γ] ⊨ h ⇓ h'
  E[Γ] ⊨ a ⇓ₙₑ a'
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η u v α r β f h a α' r' β' f' h' a'}
  E[Γ] ⊨ .quotLift η u v α r β f h a ⇓ₙₑ .quotLift η u v α' r' β' f' h' a'

/--
Take images of the ordinary arguments and of the nestable arguments under their
instantiated input telescopes.
-/
judgement IndArgsImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {ι : IndSig} → IndArgs ζ ℓ n ι →
    (Fin ι.nparams → Nf E ℓ n) →
    ((i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)) → Prop where

  ∀ p, E[Γ] ⊨ b.params p ⇓ ps p
  ∀ i, let Δ := Γ ++ (E.get b.head).block.inputTele b.levels (fun p => (ps p).denote Γ) i
    E[Δ] ⊢ ok
  ∀ i, let Δ := Γ ++ (E.get b.head).block.inputTele b.levels (fun p => (ps p).denote Γ) i
    E[Δ] ⊢ (as i).denote Δ typ
  ∀ i, let Δ := Γ ++ (E.get b.head).block.inputTele b.levels (fun p => (ps p).denote Γ) i
    E[Δ] ⊨ b.inputs i ⇓ as i
  ──────────────────── intro {n} {Γ : Ctx ζ ℓ 0 n} {ι} {b : IndArgs ζ ℓ n ι} {ps as}
  IndArgsImage E Γ b ps as

/-- The image preserves the choice constructors and takes images under the field's binders. -/
judgement ChoiceImage (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → {α : IndArity} → {d : FieldSig α} →
    PosField ζ ℓ n d → FieldElim ζ ℓ n d → Form.Choice E ℓ n d → Prop where

  ──────────────────── skip {n} {Γ : Ctx ζ ℓ 0 n} {α} {d : FieldSig α} {fd : PosField ζ ℓ n d}
  E[Γ] ⊨ [fd] .skip ⇓ .skip

  E[Γ.snoc t] ⊨ [fd] q ⇓ x
  ──────────────────── pi {n} {Γ : Ctx ζ ℓ 0 n} {α} {d : FieldSig α}
    {t u} {fd : PosField ζ ℓ (n + 1) d} {q x}
  E[Γ] ⊨ [.pi t u fd] .pi q ⇓ .pi x

  ──────────────────── leaf {n} {Γ : Ctx ζ ℓ 0 n} {α : IndArity} {t} {is :
    Subst ζ ℓ (α.nindices t) n}
  E[Γ] ⊨ [.leaf is] .leaf ⇓ .leaf

  ──────────────────── input {n} {Γ : Ctx ζ ℓ 0 n} {α : IndArity} {i} {xs : Subst ζ ℓ (α.arity i) n}
  E[Γ] ⊨ [.input xs] .input ⇓ .input

  E[Γ] ⊢ ok
  ∀ s, E[Γ] ⊨ ms s ⇓ ms' s
  ∀ s c, E[Γ] ⊨ cs s c ⇓ cs' s c
  ∀ s c j,
    let C := (E.get η).block.ctors s c
    E[Γ ++ C.ordinaryFieldTele ls ps] ⊨ [(C.positive j){ls}.subst (ps.liftN _)] qs s c j ⇓ qs' s c j
  ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊨ [args i] es i ⇓ es' i
  ──────────────────── nested {n} {Γ : Ctx ζ ℓ 0 n} {α κ : IndArity} {fields t}
    {η : Head ζ (.inductive ⟨κ, fields⟩)}
    {ds : Fin κ.nnestables → FieldSig α}
    {args : (i : Fin κ.nnestables) → PosField ζ ℓ (n + κ.arity i) (ds i)}
    {ls ps} {is : Subst ζ ℓ (κ.nindices t) n} {u ms cs qs es ms' cs' qs' es'}
  E[Γ] ⊨ [.nested η ls ps args is] .nested ⟨u, ms, cs, qs⟩ es ⇓ .nested ⟨u, ms', cs', qs'⟩ es'

end

attribute [inherit_doc Image] Image.notation
attribute [inherit_doc ValueImage] ValueImage.notation
attribute [inherit_doc SpineImage] SpineImage.notation
attribute [inherit_doc ChoiceImage] ChoiceImage.notation

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u : Level ℓ} {a b A : Expr ζ ℓ n} {x y : Nf E ℓ n} {z : Neu E ℓ n}

private theorem ValueImage.notProof (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ha : E[Γ] ⊢ a : A) (hA : E[Γ] ⊢ A : .prop)
    (h : E[Γ] ⊨ [a] unpack (unpack (E[Γ]⟦a⟧)).major ⇓ᵥ x) : False := by
  have he : E[Γ]⟦a⟧ = ⊥ := (sound hE ha).empty (sound hE hA) (admissible hΓ)
  simp only [Layer.major, he, unpack_bot, pack_bot] at h
  cases h

private theorem ValueImage.notLam {B : Expr ζ ℓ (n + 1)}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : .forallE A B)
    (h : E[Γ] ⊨ [a] unpack (unpack (E[Γ]⟦a⟧)).major ⇓ᵥ x) : False := by
  have he := (sound hE ha).fixed (admissible hΓ)
  rw [eval_pi, project_pi] at he
  unfold value at h
  rw [← he] at h
  unfold lam at h
  split at h
  · simp only [Layer.major, unpack_bot, pack_bot] at h
    cases h
  · simp only [Layer.major, Expr.subst_id, Subst.lift_id, Expr.subst, unpack_pack] at h
    cases h

theorem Image.unique (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h₁ : E[Γ] ⊨ a ⇓ x) (h₂ : E[Γ] ⊨ a ⇓ y) : x = y :=
  Image.rec
    (motive_1 := fun Γ a x _ => E[Γ] ⊢ ok → ∀ {y}, E[Γ] ⊨ a ⇓ y → x = y)
    (motive_2 := fun Γ a d x _ => E[Γ] ⊢ ok → ∀ {y}, E[Γ] ⊨ [a] d ⇓ᵥ y → x = y)
    (motive_3 := fun Γ z x _ => E[Γ] ⊢ ok → ∀ {y}, E[Γ] ⊨ z ⇓ₙₑ y → x = y)
    (motive_4 := fun {_} Γ {_} b ps as _ => E[Γ] ⊢ ok → ∀ {qs bs},
      IndArgsImage E Γ b qs bs → ps = qs ∧ as = bs)
    (motive_5 := fun {_} Γ {_} {_} fd q x _ => ∀ {y}, E[Γ] ⊨ [fd] q ⇓ y → x = y)
    (fun ha hA _ ih hΓ _ h₂ => by
      cases h₂ with
      | proof hb hB hp =>
        have he := (Defeq.uniqTy hE hΓ ha hb).sortEq hE hΓ hA
        rw [← name_eq (.ofDefEq .sortDF) he] at hp
        rw [ih hΓ hp]
      | lam hb hB hz => exact (hz ((Defeq.uniqTy hE hΓ hb ha).level_eq hE hΓ hB hA)).elim
      | rigid hv => exact (hv.notProof hE hΓ ha hA).elim)
    (fun ha hA hz ht _ _ ih₁ ih₂ hΓ _ h₂ => by
      cases h₂ with
      | proof hb hB => exact (hz ((Defeq.uniqTy hE hΓ ha hb).level_eq hE hΓ hA hB)).elim
      | lam hb _ _ _ hd hc =>
        have ⟨he, _, _⟩ := (Defeq.uniqTy hE hΓ ha hb).forallE_inj hE hΓ
        rw [← typeName_eq he] at hd
        obtain rfl := ih₁ hΓ hd
        rw [ih₂ (hΓ.snoc ht) hc]
      | rigid hv => exact (hv.notLam hE hΓ ha).elim)
    (fun hv ih hΓ _ h₂ => by
      cases h₂ with
      | proof ha hA => exact (hv.notProof hE hΓ ha hA).elim
      | lam ha => exact (hv.notLam hE hΓ ha).elim
      | rigid hw => exact ih hΓ hw)
    (fun _ _ .sort => rfl)
    (fun hA _ _ ih₁ ih₂ hΓ _ (.pi _ hd hc) => by
      obtain rfl := ih₁ hΓ hd
      rw [ih₂ (hΓ.snoc hA) hc])
    (fun _ _ ihb ihi hΓ _ (.ind hb hi) => by
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      rw [funext fun i => ihi i hΓ (hi i)])
    (fun _ _ _ ihb ihf ihr hΓ _ (.ctor hb hf hr) => by
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      rw [funext fun f => ihf f hΓ (hf f), funext fun r => ihr r hΓ (hr r)])
    (fun _ _ ihα ihr hΓ _ (.quot hα hr) => by rw [ihα hΓ hα, ihr hΓ hr])
    (fun ha hA _ _ _ ihα ihr iht hΓ _ (.quotMk hb hB hα hr ht) => by
      rw [← typeValue_eq hE hΓ (Defeq.uniqTy hE hΓ ha hb), hA] at hB
      cases hB
      rw [ihα hΓ hα, ihr hΓ hr, iht hΓ ht])
    (fun _ _ ih hΓ _ (.ne _ h) => by rw [ih hΓ h])
    (fun _ _ ih hΓ _ (.propNe _ h) => by rw [ih hΓ h])
    (fun _ _ .var => rfl)
    (fun _ _ .const => rfl)
    (fun _ _ ihf iha hΓ _ (.app hf ha) => by rw [ihf hΓ hf, iha hΓ ha])
    (fun _ iha hΓ _ (.proj ha) => by rw [iha hΓ ha])
    (fun ⟨_, hΔ, hA, _⟩ _ _ _ _ _ _ _ ihb ihp ihs ihm ihc ihq ihi iha hΓ _
      (.recr hb hp hs hm hc hq hi ha) => by
      obtain ⟨rfl, rfl⟩ := ihb hΓ hb
      have hw i := (hΔ i).snoc (hA i)
      rw [funext fun i => ihp i (hw i) (hp i), funext fun i => ihs i (hw i) (hs i),
        funext fun t => ihm t hΓ (hm t), funext₂ fun t c => ihc t c hΓ (hc t c),
        funext₃ fun t c j => ihq t c j (hq t c j),
        funext fun i => ihi i hΓ (hi i), iha hΓ ha])
    (fun _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha hΓ _ (.quotLift hα hr hβ hf hh ha) => by
      rw [ihα hΓ hα, ihr hΓ hr, ihβ hΓ hβ, ihf hΓ hf, ihh hΓ hh, iha hΓ ha])
    (fun _ hΔ _ _ ihp iha hΓ _ _ ⟨hp, _, _, ha⟩ => by
      obtain rfl := funext fun p => ihp p hΓ (hp p)
      exact ⟨rfl, funext fun i => iha i (hΔ i) (ha i)⟩)
    (fun .skip => rfl)
    (fun _ ih _ (.pi h) => congrArg Form.Choice.pi (ih h))
    (fun .leaf => rfl)
    (fun .input => rfl)
    (fun hΓ _ _ _ _ ihm ihc ihq ihe _ (.nested _ hm hc hq he) => by
      rw [funext fun s => ihm s hΓ (hm s),
        funext₂ fun s c => ihc s c hΓ (hc s c),
        funext₃ fun s c j => ihq s c j (hq s c j),
        funext fun i => ihe i (he i)])
    h₁ hΓ h₂

private theorem Image.ne_value (h : E[Γ] ⊨ a ⇓ .ne z) (hp : ¬E[Γ] ⊢ a : .prop) :
    ∃ s, (unpack (E[Γ]⟦a⟧)).major = pack (.ne s) ∧
      ∀ u, E[Γ] ⊢ a : .sort u → unpack (E[Γ]⟦a⟧) = .ne s := by
  have .rigid hv := h
  generalize e : unpack (unpack (E[Γ]⟦a⟧)).major = v at hv
  cases hv with
  | ne h => exact ⟨_, by simpa using congrArg pack e, h⟩
  | propNe ha => exact (hp ha).elim

private noncomputable def denoteIndArgs {ι : IndSig} (Γ : Ctx ζ ℓ 0 n)
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Nf E ℓ n)
    (as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)) :
    IndArgs ζ ℓ n ι :=
  let qs := fun p => (ps p).denote Γ
  ⟨η, ls, qs, fun i => (as i).denote (Γ ++ (E.get η).block.inputTele ls qs i)⟩

private theorem imageOfNeutral (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    {s : Layer.Spine ζ ℓ n} (h : Reflects E Γ a s (x.denote Γ))
    (hs : E[Γ] ⊨ s ⇓ₙₑ z) (hx : Rigid x ∨ ∃ v, x = .sort v)
    (hu : u ≠ .zero) (ht : E[Γ] ⊢ x.denote Γ : .sort u) (hi : E[Γ] ⊨ x.denote Γ ⇓ x)
    (he : E[Γ] ⊢ a ≡ b : A) : E[Γ] ⊨ b ⇓ .ne z := by
  have hv := h.eq
  apply Image.rigid
  rcases hx with hx | ⟨v, rfl⟩
  · suffices (unpack (E[Γ]⟦a⟧)).major = pack (.ne s) by
      rw [← value_eq hE hΓ he, this, unpack_pack]
      refine .ne ?_ hs
      intro v hb
      have e := Defeq.uniqTy hE hΓ h.typed (he.symm.retype hE hΓ hb).right
      have hsort := (h.conv hE hΓ e).sort
      rw [hsort] at this
      split at this
      · rw [← value_eq hE hΓ he, hsort, ite_eq_left ‹_›]
      · have eq := congrArg unpack this
        simp [Layer.major] at eq
    cases hx with
    | ne =>
      have ⟨_, _, hA⟩ := hi.ne_value fun hp => hu ((Defeq.uniqTy hE hΓ ht hp).sort_inj hE hΓ)
      rw [hv, project_unfold, next, hA u ht, reflect, unpack_pack]
      rfl
    | quot =>
      rw [hv, Form.denote, value, eval_eq, evaluate, project_unfold, next, unpack_pack, reflect,
        unpack_pack]
      rfl
    | @ind ι η s ls ps as is hn =>
      let d := denoteIndArgs Γ η ls ps as
      have e : u = (E.get η).block.level{ls} := (Defeq.ind_result (a₂ := d) ht).sort_inj hE hΓ
      rw [hv, Form.denote, value, eval_eq, evaluate, inductiveCode, project_unfold,
        next, unpack_pack, reflect]
      simp only [Level.rel, indArgsName, Subst.comp_id, Subst.comp, Expr.subst_id, Subst.liftN_id,
        ← e, ne_eq, hu, not_false_eq_true, decide_true, ↓reduceIte, unpack_pack,
        Fin.val_castLE, OmegaCompletePartialOrder.ContinuousHom.ofFun_apply]
      split
      · next hp => simp [withFields, hn, Layer.major, hp.choose_spec]
      · simp [Layer.major]
  · simp only [Form.denote] at h
    rw [← value_eq hE hΓ he, h.sort]
    by_cases hv : v = .zero
    · subst v
      simp only [Layer.major, Level.rel, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, unpack_pack]
      exact .propNe (he.retype hE hΓ h.typed).right hs
    simp only [Layer.major, Level.rel, ne_eq, hv, not_false_eq_true, decide_true,
      ↓reduceIte, unpack_pack]
    exact .ne (fun _ _ => by
      rw [← value_eq hE hΓ he, h.sort]
      simp [hv]) hs

private theorem lam_body {B e : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (hd : E[Γ] ⊢ A typ) (hb : E[Γ.snoc A] ⊢ e : B)
    (he : E[Γ] ⊢ .lam A e ≡ b : .forallE A B) :
    E[Γ.snoc A] ⊢ e ≡ .app b.wk (.var (Fin.last n)) : B := by
  have hv := CtxWF.varLast (hΓ.snoc hd)
  have hw := he.wk A
  simp only [Expr.wk, Expr.wkFrom_forallE (Nat.le_refl n), Expr.wkFrom_lam (Nat.le_refl n)] at hw
  have h := ((hb.wkFrom Γ #t[A] A).beta_inst hv).symm.trans (hw.app hv)
  simpa! [Expr.wk, Expr.inst_wkFrom_last] using h

private abbrev Quoted (Γ : Ctx ζ ℓ 0 n) (x : Nf E ℓ n) :=
  ∀ {b A}, E[Γ] ⊢ x.denote Γ ≡ b : A → E[Γ] ⊨ b ⇓ x

private abbrev Reflected (Γ : Ctx ζ ℓ 0 n) (z : Neu E ℓ n) :=
  ∀ {A}, E[Γ] ⊢ z.denote Γ : A →
    ∃ s, E[Γ] ⊨ s ⇓ₙₑ z ∧ Reflects E Γ (z.denote Γ) s A

private theorem IndArgsImage.ofQuoted {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Nf E ℓ n}
    {as : (i : Fin ι.nnestables) → Nf E ℓ (n + ι.arity i)}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (ip : ∀ p, E[Γ] ⊢ ok → Quoted Γ (ps p))
    (ia : ∀ i, let Δ := Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i
      E[Δ] ⊢ ok → Quoted Δ (as i))
    (hp : ∀ p, E[Γ] ⊢ (ps p).denote Γ : (E.get η).block.paramType ls (fun p => (ps p).denote Γ) p)
    (ha : ∀ i, let Δ := Γ ++ (E.get η).block.inputTele ls (fun p => (ps p).denote Γ) i
      E[Δ] ⊢ (as i).denote Δ : .sort ((E.get η).block.inputLevels i){ls}) :
    IndArgsImage E Γ (indArgsName E Γ (denoteIndArgs Γ η ls ps as)) ps as := by
  have hw i := ((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ
  have he := eq_indArgsName (a₁ := denoteIndArgs Γ η ls ps as) hE hΓ hp ha
  exact ⟨fun p => ip p hΓ (he.params p), hw, fun i => ⟨_, ha i⟩,
    fun i => ia i (hw i) (he.inputs i)⟩

private abbrev QuotedChoice {α : IndArity} {d : FieldSig α} (Γ : Ctx ζ ℓ 0 n)
    (fd : PosField ζ ℓ n d) (x : Form.Choice E ℓ n d) :=
  ∀ {fields} (F : Eliminator ζ ℓ n ⟨α, fields⟩),
    E[Γ] ⊢ ok →
    E[Γ] ⊢ fd.type F.args typ →
    E[Γ] ⊢ [F; fd] x.denote Γ fd ≡ [F; fd] x.denote Γ fd →
    E[Γ] ⊨ [fd] choiceName E Γ F fd (x.denote Γ fd) ⇓ x

private theorem ChoiceImage.ofCtor {ι : IndSig} {F : Eliminator ζ ℓ n ι} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {j : Fin (ι.ctors s c).nposFields}
    {x : Form.Choice E ℓ (n + (ι.ctors s c).nfields) (ι.fields s c j)}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hp : ∀ p, E[Γ] ⊢ F.args.params p :
      (E.get F.args.head).block.paramType F.args.levels F.args.params p)
    (ha : ∀ i, E[Γ ++ (E.get F.args.head).block.inputTele F.args.levels F.args.params i] ⊢
      F.args.inputs i : .sort ((E.get F.args.head).block.inputLevels i){F.args.levels}) :
    let Δ := Γ ++ ((E.get F.args.head).block.ctors s c).ordinaryFieldTele
      F.args.levels F.args.params
    let G := F.subst (Subst.wkN (ι.ctors s c).nfields)
    let fd := F.args.posField E s c j
    QuotedChoice Δ fd x →
    E[Δ] ⊢ [G; fd] x.denote Δ fd ≡ [G; fd] x.denote Δ fd →
    E[Δ] ⊨ [fd] choiceName E Δ G fd (x.denote Δ fd) ⇓ x := by
  intro Δ G fd ih hq
  have hΔ := (((hE.entryWF F.args.head).block.ctors s c).ordinaryFieldTele hp).appendCtxWF hΓ
  have jB : Block E Γ (E.get F.args.head).block :=
    (interpret_prefix (Δ := Γ) hE .refl).2 F.args.head
  have ht := jB.posField (a₂ := F.args) hE hΓ
    ⟨rfl, rfl, fun p => sound hE (hp p), fun i => sound hE (ha i)⟩ c j
  exact ih G hΔ ⟨_, ht.eq⟩ hq

attribute [local irreducible] Env.find in
private theorem Normal.image {k} {x : Form E ℓ n k} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ x nf) :
    Kind.rec (motive := fun k => Form E ℓ n k → Prop) (Quoted Γ) (Reflected Γ) k x := by
  induction h using Normal.rec
    (motive_2 := fun {_} Γ {_ _} fd x _ => QuotedChoice Γ fd x) with
  | @proof _ Γ p _ ht hw ih =>
    have hw : E[Γ] ⊢ witness E Γ (p.denote Γ) : p.denote Γ :=
      Classical.epsilon_spec (p := fun a => E[Γ] ⊢ a : p.denote Γ) hw
    exact fun {b A} he => .proof (he.retype hE hΓ hw).right ht (ih hΓ (eq_name ht))
  | sort =>
    intro b A he
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate]
    simp only [Layer.major, unpack_pack]
    exact .sort
  | forallE _ _ id ic =>
    intro b A he
    have ⟨_, _, h₁, h₂, _⟩ := he.left.forallE_ty_inv
    have e := eq_typeName ⟨_, h₁⟩
    have ec := eq_typeName ⟨_, Defeq.snocConvTy e h₂⟩
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_pi, pi]
    simp only [Layer.major, Expr.subst_id, Subst.lift_id, unpack_pack]
    exact .pi ⟨_, h₁⟩ (id hΓ (e.sortEq hE hΓ h₁))
      (ic (hΓ.snoc ⟨_, h₁⟩) ((e.symm.snocConvTy ec).sortEq hE (hΓ.snoc ⟨_, h₁⟩) h₂))
  | lam _ _ hu ht ha id ib =>
    intro b A he
    have ⟨_, hd, hb, e⟩ := ha.lam_inv
    have he := e.conv (he.retype hE hΓ ha)
    have ⟨_, h₁⟩ := hd
    exact .lam he.right (e.sortEq hE hΓ ht).right hu hd
      (id hΓ ((eq_typeName hd).sortEq hE hΓ h₁)) (ib (hΓ.snoc hd) (lam_body hΓ hd hb he))
  | @ind _ Γ ι η s ls ps as is _ _ _ ip ia ii =>
    intro b A he
    let d := denoteIndArgs Γ η ls ps as
    have ⟨hp, ha, hi⟩ := Defeq.ind_typed (a := d) hE hΓ he.left
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, inductiveCode]
    simp only [Layer.major, IndArgs.subst_id, Subst.comp_id, unpack_pack]
    exact .ind (.ofQuoted hE hΓ ip ia hp ha) (fun i => ii i hΓ (eq_name (hi i)))
  | @ctor _ Γ ι η s c ls ps as fs rs hz _ _ _ _ ip ia ifs ir =>
    intro b A he
    let d := denoteIndArgs Γ η ls ps as
    have ⟨hp, ha, hf, hr⟩ := Defeq.ctor_typed (a := d)
      hE hΓ he.left
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate]
    simp only [constructorValue, Level.rel, ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte,
      IndArgs.subst_id, Ctor.ordinaryFieldExpr, Subst.comp_id, Subst.comp,
      Expr.subst_id, major_withFields_ctor, unpack_pack]
    exact .ctor (.ofQuoted hE hΓ ip ia hp ha) (fun f => ifs f hΓ (eq_name (hf f)))
      (fun r => ir r hΓ (eq_name (hr r)))
  | quot _ _ iα ir =>
    intro b A he
    have ⟨hα, hr⟩ := he.left.quot_formation_inv
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate]
    simp only [Layer.major, Expr.subst_id, unpack_pack]
    exact .quot (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr))
  | quotMk _ _ _ iα ir ia =>
    intro b A he
    have ⟨hα, hr, ha⟩ := he.left.quotMk_typed
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate]
    simp only [Layer.major, Expr.subst_id, unpack_pack]
    refine .quotMk (he.left.quotMk_inv.conv he.right) ?_ (iα hΓ (eq_name hα))
      (ir hΓ (eq_name hr)) (ia hΓ (eq_name ha))
    rw [value, eval_eq, evaluate, unpack_pack]
    simp
  | ne _ _ hx hu ht ha ia it =>
    intro b A he
    have ⟨_, hs, hv⟩ := ia hΓ ha
    exact imageOfNeutral hE hΓ hv hs hx hu ht (it hΓ ht) he
  | var => exact fun ha => ⟨_, .var, .var hE hΓ ha⟩
  | @const _ _ _ _ _ _ h =>
    exact fun ha => ⟨_, .const, (Reflects.const h ha).conv hE hΓ ha.const_inv.symm⟩
  | app _ _ iff ia =>
    intro A ha
    have ⟨_, _, hf, ht, he⟩ := ha.app_inv
    have ⟨_, hs, hv⟩ := iff hΓ hf
    exact ⟨_, .app hs (ia hΓ (eq_name ht)), (hv.app hE hΓ ht).conv hE hΓ he.symm⟩
  | proj _ hu ht hm ia =>
    intro A ha
    rw [Form.denote] at ha
    have ⟨ι, b, s, c, h, f, hf, _, _, hd, _⟩ := ha.proj_typed hE hΓ
    have he := (Defeq.uniqTy hE hΓ hm hd).sortEq hE hΓ ht
    have hz := (Defeq.ind_result (a₂ := b) he.right).sort_inj hE hΓ
    have ⟨_, hs, hv⟩ := ia hΓ hd
    have ⟨ho, hr⟩ := hv.projections hE hΓ h (hz ▸ hu)
    cases hf
    cases f with
    | inl i => exact ⟨_, .proj hs, (ho i).conv hE hΓ (Defeq.uniqTy hE hΓ (ho i).typed ha)⟩
    | inr j => exact ⟨_, .proj hs, (hr j).conv hE hΓ (Defeq.uniqTy hE hΓ (hr j).typed ha)⟩
  | @recr n Γ ι η s ls ps as vs preds sections u ms cs qs is a
      _ _ _ _ _ _ _ _ _ _ _ hs ip ix iP ih im ic iq ii ia =>
    intro A ha
    let d := denoteIndArgs Γ η ls ps as
    let Δ i := (Γ ++ (E.get η).block.inputTele ls d.params i).snoc (d.inputs i)
    let F : Eliminator ζ ℓ n ι := {
      args := d
      predLevels := vs
      predicates i := (preds i).denote (Δ i)
      sections i := (sections i).denote (Δ i)
      level := u
      motive t := (ms t).denote Γ
      minor t c := (cs t c).denote Γ
      choices t c j := (qs t c j).denote
        (Γ ++ ((E.get η).block.ctors t c).ordinaryFieldTele ls d.params) (d.posField E t c j) }
    change E[Γ] ⊢ F.apply s (fun i => (is i).denote Γ) (a.denote Γ) : A at ha
    have ⟨hp, hx, hP, hh, _, hm, hc, hq, hi, ht⟩ := ha.recr_typed hE hΓ
    have hw i : E[Δ i] ⊢ ok :=
      .snoc (((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ) ⟨_, hx i⟩
    have hd (hz : (E.get η).block.level{ls} ≠ .zero) :
        ∃ z, (unpack (E[Γ]⟦a.denote Γ⟧)).major = pack (.ne z) := by
      cases hs with
      | proof h => exact (hz h).elim
      | neutral =>
        refine Exists.imp (fun _ h => h.1) ((ia hΓ ht).ne_value ?_)
        intro he
        have eq := congrArg unpack (typeValue_eq hE hΓ (Defeq.uniqTy hE hΓ ht he))
        simp [Expr.prop, value, IndArgs.ind, eval_eq E Γ (.ind ..), eval_eq E Γ (.sort ..),
          evaluate, inductiveCode] at eq
    have hn (hz : (E.get η).block.level{ls} = .zero) :
        ¬∃ v, Matches E Γ s (indArgsName E Γ d) (indexNames E Γ d s fun i =>
          (is i).denote Γ) v := by
      cases hs with
      | neutral h => exact (h hz).elim
      | proof _ hn => exact noMatch hE hΓ ht.regular.choose_spec hn
    exact ⟨_, .recr (.ofQuoted hE hΓ ip ix hp hx)
      (fun i => iP i (hw i) (eq_name (hP i))) (fun i => ih i (hw i) (eq_name (hh i)))
      (fun t => im t hΓ (eq_name (hm t))) (fun t c => ic t c hΓ (eq_name (hc t c)))
      (fun t c j => .ofCtor hE hΓ hp hx (iq t c j) (hq t c j))
      (fun i => ii i hΓ (eq_name (hi i))) (ia hΓ (eq_name ht)),
      (Reflects.recr ha hd hn).conv hE hΓ ha.recr_result.symm⟩
  | @quotLift _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iα ir iβ iff ih ia =>
    intro A ha
    have ⟨hα, hr, hβ, hf, hh, ht⟩ := ha.quotLift_typed (hE.eqBlock η)
    have ⟨_, hs, hv⟩ := ia hΓ ht
    refine ⟨_, ?_, (hv.quotLift ha).conv hE hΓ ha.quotLift_inv.symm⟩
    exact .quotLift (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr)) (iβ hΓ (eq_name hβ))
      (iff hΓ (eq_name hf)) (ih hΓ (eq_name hh)) hs

  | skip => exact fun _ _ _ _ => .skip
  | @pi _ Γ _ _ t _ fd q _ ih =>
    intro fields F hΓ ht hq
    have ⟨_, ht⟩ := ht
    have ⟨_, _, hdom, hbody, _⟩ := ht.forallE_ty_inv
    cases hq with
    | pi hq =>
      exact .pi (ih (F.subst Subst.wk) (hΓ.snoc ⟨_, hdom⟩) ⟨_, hbody⟩ hq)
  | leaf => exact fun _ _ _ _ => .leaf
  | input => exact fun _ _ _ _ => .input
  | @nested n Γ α κ fields t η ds args ls ps is u ms cs qs es _ _ _ _ im ic iq ie =>
    intro fields' F hΓ ht hq
    let I := (E.get η).block
    let es' := fun i => (es i).denote (Γ ++ I.inputTele ls ps i) (args i)
    let G := Eliminator.ofLiftings η ls ps
      (fun i => (args i).interpret E (F.subst (Subst.wkN _)) (es' i))
      (Form.BlockElim.denote Γ I ls ps ⟨u, ms, cs, qs⟩)
    have ⟨l, ht⟩ := ht
    have ht' : E[Γ] ⊢ G.args.ind t is : .sort l := by
      simpa [G, Form.BlockElim.denote, Eliminator.ofLiftings, IndArgs.ind,
        PosField.type] using ht
    have ⟨hp, ha, _⟩ := ht'.ind_typed hE hΓ
    have hw (i : Fin κ.nnestables) :=
      ((hE.entryWF η).block.inputTele i hp).appendCtxWF hΓ
    have ha' (i : Fin κ.nnestables) :
        E[Γ ++ I.inputTele ls ps i] ⊢ (args i).type (F.args.subst (Subst.wkN _)) typ :=
      ⟨_, by simpa [G, Form.BlockElim.denote, Eliminator.ofLiftings] using ha i⟩
    cases hq with
    | nested he _ hm hc hq =>
      exact .nested hΓ (fun s => im s hΓ (eq_name (hm s)))
        (fun s c => ic s c hΓ (eq_name (hc s c)))
        (fun s c j => ChoiceImage.ofCtor hE hΓ hp ha (iq s c j) (hq s c j))
        (fun i => ie i (F.subst (Subst.wkN _)) (hw i) (ha' i) (he i))

theorem Normal.denote_inj (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x nf) (hy : E[Γ] ⊢ y nf) (he : E[Γ] ⊢ x.denote Γ ≡ y.denote Γ : A) :
    x = y :=
  Image.unique hE hΓ (hx.image hE hΓ he) (hy.image hE hΓ he.right)

end Normalisation

end Metalean
