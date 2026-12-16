/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Injectivity.Image
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {u : Level ℓ} {a b A : Expr ζ ℓ n} {x y : Form E ℓ n .normal} {z : Form E ℓ n .neutral}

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
    | quot => rw [hv, Form.denote, value, eval_eq, evaluate, project_unfold, next, unpack_pack, reflect]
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
  | quotMk _ _ _ iα ir ia =>
    intro b A he
    have ⟨hα, hr, ha⟩ := he.left.quotMk_typed
    apply Image.rigid
    rw [← value_eq hE hΓ he, Form.denote, value, eval_eq, evaluate, unpack_pack]
    simp only [Expr.subst_id]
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
  | @quotLift _ _ η _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iα ir iβ iff ih ia =>
    intro A ha
    have ⟨hα, hr, hβ, hf, hh, ht⟩ := ha.quotLift_typed (hE.eqBlock η)
    have ⟨_, hs, hv⟩ := ia hΓ ht
    refine ⟨_, ?_, (hv.quotLift ha).conv hE hΓ ha.quotLift_inv.symm⟩
    exact .quotLift (iα hΓ (eq_name hα)) (ir hΓ (eq_name hr)) (iβ hΓ (eq_name hβ))
      (iff hΓ (eq_name hf)) (ih hΓ (eq_name hh)) hs

theorem Normal.denote_inj (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hx : E[Γ] ⊢ x nf) (hy : E[Γ] ⊢ y nf) (he : E[Γ] ⊢ x.denote Γ ≡ y.denote Γ : A) :
    x = y :=
  Image.unique hE hΓ (hx.image hE hΓ he) (hy.image hE hΓ he.right)

end Metalean.Normalisation
