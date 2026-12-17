/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Identity
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure
import Metalean.Typing.Inductive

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
    (he : E[Γ] ⊢ A ≡ T typ) : Reflects E Γ (valuation E Γ) a z T := by
  refine ⟨he.conv ha.typed, ?_⟩
  have e := typeValue_eq hE hΓ he
  unfold value at e
  rw [ha.eq, name_eq he ha.typed, e]

theorem Reflects.sort {u : Level ℓ} (ha : Reflects E Γ ρ a z (.sort u)) :
    unpack (eval E Γ a Subst.id ρ) = if u.rel then .ne z else .propNe z := by
  rw [ha.eq, eval_eq E Γ (.sort _), evaluate, project_unfold, next, unpack_pack, reflect]
  split <;> simp

theorem Reflects.var {i : Fin n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊢ .var i : A) :
    Reflects E Γ (valuation E Γ) (.var i) (.var i) A := by
  refine ⟨ht, ?_⟩
  change value E Γ (.var i) = project E Γ _ (value E Γ A, _)
  rw [name_eq ht.var_inv ht, typeValue_eq hE hΓ ht.var_inv]
  simpa [value, eval_eq E Γ (.var _), evaluate] using valuation_eq E Γ i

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
    (hu : u ≠ .zero)
    (ha : Reflects E Γ ρ a z (.quot η u α r))
    (ht : E[Γ] ⊢ .quotLift η u v α r β f h a : T) :
    Reflects E Γ ρ (.quotLift η u v α r β f h a) (liftSpine E Γ η u v α r β f h z) β := by
  refine ⟨ht.quotLift_inv.conv ht, ?_⟩
  have hv := ha.eq
  rw [eval_eq E Γ (.quot ..), evaluate, project_unfold, next, unpack_pack, reflect] at hv
  simp [hu] at hv
  simp [eval_eq E Γ (.quotLift ..), evaluate, Metalean.quotLift, hu, hv, liftAt]

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}

theorem Reflects.proj (hE : EnvWF E) (w : Admissible E Γ Γ Subst.id ρ)
    (h : (E.get η).block.IsStructure s c) (hz : (E.get η).block.level{ls} ≠ .zero)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (ht : Reflects E Γ ρ a z (.ind η s ls ps h.indices)) (f : Fin (ι.ctors s c).nfields) :
    Reflects E Γ ρ (h.projTerm η ls ps f a) (.proj η s c ls (parameterNames E Γ η ls ps) f z)
      (h.projType η ls ps f a) := by
  have ⟨ha, hval⟩ := ht
  refine ⟨h.projTerm_hasType (hE.entryWF η).block f w.source hp ha, ?_⟩
  have j : Block E Γ (E.get η).block := by
    have ⟨_, _, pre, _, _, hi, he⟩ := hE.block_spec .refl η
    change (E.get η).block = _ at he
    rw [he]
    exact .ofMap (interpret_prefix hE pre) hi
  have hl : (E.get η).block.level{ls}.rel := by simp [hz]
  have hb := (hE.entryWF η).block
  have jp p := sound (Δ := Γ) hE (hp p)
  have v := w.comp (ψ := ps) (j.params ls).wf (fun p => by
    rw [← Ctx.get_instL, Inductive.paramType_eq_get_subst]
    exact jp p)
  have hx := (sound hE ha).fixed w
  have ht := w.refl.sub ha
  rw [eval_eq E Γ (.ind ..), evaluate] at hx hval
  simp only [Expr.subst, h.indices_eq (fun i => (h.indices i : Expr ζ ℓ n).subst Subst.id)]
    at ht hx hval
  have e := eval_projection hE j h hl v ht hx
  rw [project_record h hl] at hval
  simp only [hval, field_ctor, Expr.subst_id] at e
  let qs := parameterNames E Γ η ls ps
  have ep p : E[Γ] ⊢ ps p ≡ qs p : (E.get η).block.paramType ls ps p := eq_name (hp p)
  have ea := eq_name ha
  have en := name_eq (h.projType_congr hb f ep ea) (h.projTerm_congr hb f ep ea)
  have ef i := h.projTerm_congr hb i ep ea
  simp only [h.projType_eq] at ef
  have jf i := sound (Δ := Γ) hE (ef i).left
  let t := name E Γ (.ind η s ls ps h.indices) a
  have d := j.fieldType (qs := qs) (ts := fun i => h.projTerm η ls qs i t)
    w jp jf (fun p => by simpa using ep p) (fun i => by simpa [t] using ef i) f
  have ev := funext fun i : Fin f.val => (e (i.castLE f.isLt.le)).symm
  rw [e f, projectField, ev, en]
  simp [h.projType_eq, d, qs, t]

open IndSig

variable {u : Level ℓ} {ms : Fin ι.nsorts → Expr ζ ℓ n}
  {cs : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
  {is : Fin (ι.nindices s) → Expr ζ ℓ n} {b : Expr ζ ℓ n}

theorem noMatch (hE : EnvWF E)
    (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hi : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hn : ∀ c fs rs, ¬E[Γ] ⊢ .ctor η s c ls ps fs rs : .ind η s ls ps is) :
    ¬∃ a, Matches E Γ η s ls (canonical E Γ η s ls u (Inductive.recrSubst ps ms cs is b)) a := by
  intro ⟨⟨j, gs, rs⟩, qs, ht, he⟩
  have hI := hE.entryWF η
  have ⟨hq, hg, hr⟩ := ht.ctor_typed hE
  have hn' : indName E Γ η s ls ps is =
      indName E Γ η s ls qs (((E.get η).block.ctors s j).targetIndex ls qs gs) := by
    have e := canonical_at (η := η) (ls := ls) (E := E) (Δ := Γ) u ps ms cs is b Subst.id
    have ep p := e (.param p)
    have ei i := e (.index i)
    simp [Inductive.recrBinderType] at ep ei
    rw [he]
    exact congr(Expr.ind η s ls $((funext ep).symm) $((funext ei).symm))
  have ⟨_, hqp, hji⟩ := indName_inj hE (hI.ctorType s j hq hg) (.indDF hp hi) hn'.symm
  exact hn j gs rs (.defeqDF (.indDF hqp hji) (Defeq.ctor_congr hI.block hqp hg hr).right)

theorem Reflects.recr
    (ht : E[Γ] ⊢ .recr η s ls u ps ms cs is a : T)
    (hd : (E.get η).block.level{ls} ≠ .zero → ∃ z, eval E Γ a Subst.id ρ = pack (.ne z))
    (hp : (E.get η).block.level{ls} = .zero →
      ¬∃ v, Matches E Γ η s ls (canonical E Γ η s ls u (Inductive.recrSubst ps ms cs is a)) v) :
    Reflects E Γ ρ (.recr η s ls u ps ms cs is a)
      (.recr η s ls u (canonical E Γ η s ls u (Inductive.recrSubst ps ms cs is a)))
      (Inductive.motiveResult (ms s) is a) := by
  refine ⟨ht.recr_result.conv ht, ?_⟩
  rw [eval_eq, evaluate]
  simp only [recursor]
  rw [← eval_subst, ← Expr.subst_subst, IndSig.recrBody_subst]
  simp only [Subst.comp_id, Expr.subst_id]
  by_cases hz : (E.get η).block.level{ls} = .zero
  · simp [eliminate, hz, hp hz]
  have ⟨_, he⟩ := hd hz
  simp [eliminate, hz, he, dataCase]

end Metalean
