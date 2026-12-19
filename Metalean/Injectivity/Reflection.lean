/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Identity

@[expose] public section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n : Nat}

structure Reflects (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (ρ : Val ζ ℓ n n)
    (a : Expr ζ ℓ n) (z : Layer.Spine ζ ℓ n) (A : Expr ζ ℓ n) : Prop where
  typed : E[Γ] ⊢ a : A
  eq : eval E Γ a Subst.id ρ =
    project E Γ (name E Γ A a) (eval E Γ A Subst.id ρ, pack (.ne z))

variable {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {ρ : Val ζ ℓ n n}
  {A T f a : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)} {z : Layer.Spine ζ ℓ n}

theorem Reflects.conv (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ha : Reflects E Γ (valuation E Γ) a z A)
    (he : E[Γ] ⊢ A ≡ T typ) : Reflects E Γ (valuation E Γ) a z T :=
  ⟨he.conv ha.typed, ha.eq.trans
    congr(project E Γ $(name_eq he ha.typed) ($(typeValue_eq hE hΓ he), pack (.ne z)))⟩

theorem Reflects.sort {u : Level ℓ} (ha : Reflects E Γ ρ a z (.sort u)) :
    unpack (eval E Γ a Subst.id ρ) = if u.rel then .ne z else .propNe z := by
  rw [ha.eq, eval_eq E Γ (.sort _), evaluate, project_unfold, next, unpack_pack, reflect]
  split <;> simp

theorem Reflects.var {i : Fin n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ .var i : A) :
    Reflects E Γ (valuation E Γ) (.var i) (.var i) A :=
  Reflects.conv hE hΓ ⟨hΓ.var i, (eval_eq ..).trans (valuation_eq E Γ i)⟩ ht.var_inv.symm

theorem Reflects.const {k : Nat} {kind : ConstKind} {η : Head ζ (.const kind k)}
    {ls : Fin k → Level ℓ} (h : kind ≠ .def) (ht : E[Γ] ⊢ .const η ls : A) :
    Reflects E Γ ρ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed := by
  refine ⟨ht.const_inv.conv ht, ?_⟩
  have he : constant (fun _ => eval E Γ) η ls (E.get η) = pack (.ne (.const η ls)) := by
    cases kind with
    | «def» => exact (h rfl).elim
    | _ => cases E.get η; rfl
  simp [eval_eq E Γ (.const ..), evaluate, eval_closed, he]

theorem Reflects.app (hE : EnvWF E) (w : Admissible E Γ Γ Subst.id ρ)
    (h : Reflects E Γ ρ f z (.forallE A B)) (ha : E[Γ] ⊢ a : A) :
    Reflects E Γ ρ (.app f a) (.app z (name E Γ A a)) (B.inst a) := by
  have ⟨hf, hval⟩ := h
  refine ⟨.app hf ha, ?_⟩
  have ⟨_, hπ⟩ := hf.regular
  have ⟨_, _, hA, hB, _⟩ := hπ.forallE_ty_inv
  have ht := w.refl.sub ha
  have e := eq_typeName (w.refl.type hA).left
  have p := (sound hE ha).fixed w
  have j := w.refl.extend (sound hE hA) (eq_name ht) p
  have d := body_point (B := B) (ρ := ρ) (e.conv (eq_name ht).right)
    (name_eq e (eq_name ht)).symm (eval E Γ a Subst.id ρ)
  rw [p, ← (sound hE hB).agrees j, ← eval_inst] at d
  rw [eval_app, hval, eval_pi, project_pi, app_lam, bind_typed _ (e.conv ht)]
  simp only [ContinuousHom.ofFun_apply, ← name_eq e ht, p, d]
  simp [app_name ha hB hf]

theorem Reflects.quotLift {η : Head ζ .quot} {u v : Level ℓ} {α r β h : Expr ζ ℓ n}
    (ha : Reflects E Γ ρ a z (.quot η u α r))
    (ht : E[Γ] ⊢ .quotLift η u v α r β f h a : T) :
    Reflects E Γ ρ (.quotLift η u v α r β f h a) (liftSpine E Γ η u v α r β f h z) β := by
  refine ⟨ht.quotLift_inv.conv ht, ?_⟩
  have hv := ha.eq
  rw [eval_eq E Γ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect] at hv
  simp [eval_eq E Γ (.quotLift ..), evaluate, hv, liftAt]

variable {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {b : IndArgs ζ ℓ n ι} {is : Subst ζ ℓ (ι.nindices s) n}

theorem Reflects.projections (hE : EnvWF E) (w : Admissible E Γ Γ Subst.id ρ)
    (h : (E.get b.head).block.Projection E s c) (hz : (E.get b.head).block.level{b.levels} ≠ .zero)
    (ht : Reflects E Γ ρ a z (b.ind s h.indices)) :
    (∀ f : Fin (ι.ctors s c).nfields, Reflects E Γ ρ (.proj f.val a) (.proj f.val z)
      (h.projType E b f a)) ∧
    ∀ i : Fin (ι.ctors s c).nrecFields,
    Reflects E Γ ρ (.proj ((ι.ctors s c).nfields + i.val) a) (.proj ((ι.ctors s c).nfields + i.val) z)
      (h.projRecursiveType E b i a) := by
  have j : Block E Γ (E.get b.head).block := by
    simpa [Env.Prefix.sigs] using (interpret_prefix (Δ := Γ) hE .refl).2 b.head
  have hl : (E.get b.head).block.level{b.levels}.rel := by simp [hz]
  have ⟨_, hA⟩ := ht.typed.regular
  have ⟨hp, ha, _⟩ := hA.ind_typed hE w.source
  have hp' p := sound (Δ := Γ) hE (hp p)
  have ha' i := sound (Δ := Γ) hE (ha i)
  have ⟨hn, hk⟩ := projection_names hE h w ht.typed
  simp only [Expr.subst_id, IndArgs.subst_id] at hn hk
  have he := ht.eq
  simp only [IndArgs.ind, eval_eq E Γ (.ind ..), evaluate, IndArgs.subst_id, Subst.comp_id,
    project_record h hl, unpack_pack, Layer.components, Layer.field_ne, Layer.recField_ne] at he
  have eq := congrArg (fun x => (unpack x).components) he.symm
  simp only [components_withFields_ctor] at eq
  have hv (f : Fin (ι.ctors s c).nfields) := projectionValue_of_components eq (.inl f)
  simp only [CtorSig.Field.index, Sum.elim_inl] at hv
  let B := indArgsName E Γ b
  have ep p : E[Γ] ⊢ b.params p ≡ B.params p : (E.get b.head).block.paramType b.levels b.params p :=
    eq_name (hp p)
  have ea := inputs_eq_indArgsName hE w.source hp ha
  have ef f := h.projTerm_congr (a₁ := b) (a₂ := B) hE (.id w.source) f rfl rfl ep ea (eq_name ht.typed)
  have hf f := sound (Δ := Γ) hE (ef f).left
  constructor
  · intro f
    refine ⟨(ef f).left, ?_⟩
    have hd := j.fieldType w hp' hf (fun p => by simpa using ep p)
      (fun i => by simpa [Projectible.projType] using ef i) f
    simp only [eval_proj, hv] at hd
    rw [hn f, eval_proj, hv f, projectField]
    simp only [Projectible.projType, hd]
    rfl
  · intro i
    refine ⟨h.projRecursive_hasType hE (.id w.source) i hp ha ht.typed, ?_⟩
    have ⟨hΞ, _⟩ := j.fieldTele hE w.source hp' ha' s c
    have hd := apps_fieldFamily w hΞ hf (fun f => by simpa [Projectible.projType] using ef f)
      i (j.recField hE w.source rfl rfl hp' ha' c i)
    simp only [eval_proj, hv] at hd
    rw [hk i, eval_proj]
    simp only [Projectible.projRecursiveType, ← hd]
    exact projectionValue_of_components eq (.inr i)

theorem noMatch (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {X : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ b.ind s is : X)
    (hn : ∀ c fs rs, ¬E[Γ] ⊢ b.ctor s c fs rs : b.ind s is) :
    ¬∃ v, Matches E Γ s (indArgsName E Γ b) (indexNames E Γ b s is) v := by
  intro ⟨⟨c, fs, rs⟩, d, hd, he⟩
  have ⟨_, hT⟩ := hd.regular
  have ⟨hη, hl, hp, ha, hi⟩ := indName_inj hE hΓ he hT ht
  have ⟨_, _, hf, hr⟩ := hd.ctor_typed hE hΓ
  exact hn c fs rs (.defeqDF (.indDF hη hl hp ha hi)
    (Defeq.ctor_congr hE (.id hΓ) hη hl hp ha hf hr).right)

theorem Reflects.recr {F : Eliminator ζ ℓ n ι}
    (ht : E[Γ] ⊢ F.apply s is a : T)
    (hd : (E.get F.args.head).block.level{F.args.levels} ≠ .zero →
      ∃ z, (unpack (eval E Γ a Subst.id ρ)).major = pack (.ne z))
    (hp : (E.get F.args.head).block.level{F.args.levels} = .zero →
      ¬∃ v, Matches E Γ s (indArgsName E Γ F.args) (indexNames E Γ F.args s is) v) :
    Reflects E Γ ρ (F.apply s is a)
      (.recr (canonical E Γ F) s (indexNames E Γ F.args s is) (name E Γ (F.args.ind s is) a))
      (Inductive.motiveResult (F.motive s) is a) := by
  refine ⟨ht.recr_result.conv ht, ?_⟩
  rw [eval_eq, Eliminator.apply, Eliminator.blockElim, evaluate, recursor,
    Eliminator.subst_id, Subst.comp_id, Expr.subst_id]
  by_cases hz : (E.get F.args.head).block.level{F.args.levels} = .zero
  · have hl : ¬(E.get (canonical E Γ F).args.head).block.level{(canonical E Γ F).args.levels}.rel := by
      simp [canonical, indArgsName, hz]
    have hn : ¬∃ v, Matches E Γ s (canonical E Γ F).args (indexNames E Γ F.args s is) v := hp hz
    rw [eliminate, ite_eq_right hl, dite_eq_right hn]
    rfl
  have ⟨_, he⟩ := hd hz
  have hl : (E.get (canonical E Γ F).args.head).block.level{(canonical E Γ F).args.levels}.rel := by
    simp [canonical, indArgsName, hz]
  rw [eliminate, ite_eq_left hl, he, unpack_pack, dataCase]
  rfl

end Metalean
