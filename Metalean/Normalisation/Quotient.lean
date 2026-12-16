/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Validity
public import Metalean.Normalisation.Expansion
public import Metalean.Normalisation.Inductive.NeutralRecursor
import Metalean.Typing.Quot
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ .quot} {u v : Level ℓ} {α r β f p a b : Expr ζ ℓ n}
  {α' r' x : Form E ℓ n .normal}

theorem Normalises.quot
    (hα : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α) :
    E[Γ] ⊢ .quot η u α r ⇓ .quot η u α' r' : .sort (.max .one u) :=
  normal_type (.quotDF hα.typed hr.typed) .quot (.quot hα hr)

theorem Normalises.quotMk {T : Expr ζ ℓ n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α)
    (ha : E[Γ] ⊢ a ⇓ x : α) (ht : E[Γ] ⊢ T ⇓ .quot η u α' r' : .sort (.max .one u)) :
    E[Γ] ⊢ .quotMk η u α r a ⇓ .quotMk η u α' r' x : T := by
  have ⟨_, et, ct⟩ := ht.type_inv
  have hc := (hα.quot hr).defeq hE hΓ ht
  have hd := Defeq.defeqDF (hc.trans et.defeq) (.quotMkDF hα.typed hr.typed ha.typed)
  refine .term (Level.max_one_ne_zero _) et ct (.refl .quotMk hd) ?_
  cases ct
  exact .quotMk hα hr ha hd

theorem NeutralTerms.not_quotMk (h : NeutralTerms E Γ a)
    (hb : E[Γ] ⊢ a ↠ .quotMk η u α r b) : False := by
  have .intro ha hx := h
  cases ha.unique hb
  cases hx.whne

theorem Normalises.quot_ne (hw : E[Γ] ⊢ a whne)
    (h : E[Γ] ⊢ a ⇓ x : .quot η u α r) :
    ∃ z T, x = .ne z ∧ (E[Γ] ⊢ a ⇓ₙₑ z : T) ∧ (E[Γ] ⊢ T ≡ .quot η u α r typ) := by
  have hu {v y} (h : E[Γ] ⊢ .quot η u α r ⇓ y : .sort v) : v ≠ .zero := by
    cases h.canonical_type .quot with
    | quot => exact Level.max_one_ne_zero _
    | ne _ _ _ hn => cases hn
  cases h.canonical .quot (.ne hw) hu with
  | quotMk => cases hw
  | ne _ _ _ _ he ht => exact ⟨_, _, rfl, he, ht⟩

variable (hE : EnvWF E)
include hE

theorem Computable.quotLiftMk {α₁ r₁ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α)
    (hβ : E[Γ] ⊢ β : .sort v) (hf : E[Γ] ⊢ f : .forallE α β.wk)
    (hp : E[Γ] ⊢ p : Quot.compatType (E.get η).eqHead v α r β f)
    (hd : E[Γ] ⊢ α₁ ⇓ α' : .sort u) (he : E[Γ] ⊢ r₁ ⇓ r' : Quot.relType α₁)
    (ha : E[Γ] ⊢ a : α) (h : E[Γ] ⊩ .app f a : β) :
    E[Γ] ⊩ .quotLift η u v α r β f p (.quotMk η u α₁ r₁ a) : β := by
  have ed := hα.defeq hE hΓ hd
  have er := hr.defeq hE hΓ he
  have hm := Defeq.quotMkDF (η := η) ed er ha
  have hl := Defeq.quotLiftDF ed.left er.left hβ hf hp hm.symm
  have hi := Defeq.quotIota ed.left er.left hβ hf hp ha hl.right h.typed
  exact h.expand .quotIota (hl.trans hi)

omit hE in
private theorem Reducible.quot (hd : Reducible E Γ u α (Computable E Γ α))
    (ht : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α) :
    Reducible E Γ (.max .one u) (.quot η u α r)
      (Terms E Γ (.quot η u α r) (QuotTerms E Γ η u α' r' (Computable E Γ α))) :=
  .intro (ht.quot hr) (.quot (.refl .quot) (hd.mono (by simp [rank])))

theorem Computable.quotLift (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α)
    (hβ : E[Γ] ⊩ β : .sort v)
    (hπ : E[Γ] ⊩ .forallE α β.wk : .sort (.imax u v))
    (hf : E[Γ] ⊩ f : .forallE α β.wk)
    (hp : E[Γ] ⊩ p : Quot.compatType (E.get η).eqHead v α r β f)
    (ha : E[Γ] ⊩ a : .quot η u α r) :
    E[Γ] ⊩ .quotLift η u v α r β f p a : β := by
  by_cases h : v = .zero
  · subst v
    exact .of_proof hE hΓ hβ (.quotLiftDF hα.typed hr.typed hβ.typed hf.typed hp.typed ha.typed)
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr'⟩ := hr.reify hE hΓ
  have hab := ha
  rw [(hd.quot ht hr').eq_computable hE hΓ] at hab
  suffices ∀ {b}, E[Γ] ⊢ a ↠ b → E[Γ] ⊩ .quotLift η u v α r β f p b : β →
      E[Γ] ⊩ .quotLift η u v α r β f p a : β by
    cases hab.rel with
    | mk hh hd he _ hb =>
      have hc := Computable.app hE hΓ hπ (by simpa using hβ) hf hb
      rw [Expr.inst_wk] at hc
      exact this hh (hc.quotLiftMk hE hΓ ht hr' hβ.typed hf.typed hp.typed hd he hb.typed)
    | neutral hne =>
      have .intro hh hz := hne
      have he := Defeq.uniqTy hE hΓ (hz.typed hE hΓ) (hh.here hE hΓ hab.typed).defeq.right
      have ⟨_, hβ'⟩ := hβ.reify hE hΓ
      have ⟨_, hf'⟩ := hf.reify hE hΓ
      have ⟨_, hp'⟩ := hp.reify hE hΓ
      exact this hh ((hβ.decode hE hΓ).reflect hE hΓ
        (.quotLift ht hr' hβ' hf' hp' hz he))
  intro b hh hb
  refine hb.expandHeads hE hΓ (Expr.quotLift η u v α r β f p) hh hab.typed ?_
  intro d e hs he _
  exact ⟨.quotLift hs, .quotLiftDF hα.typed hr.typed hβ.typed hf.typed hp.typed he⟩

theorem Valid.relType (hα : E[Γ] ⊨ α : .sort u) :
    E[Γ] ⊨ Quot.relType α : .sort (.imax u (.imax u .one)) :=
  hα.forallE hE ((hα.wk α).forallE hE (.sort .zero))

theorem Computable.quot (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α) :
    E[Γ] ⊩ .quot η u α r : .sort (.max .one u) := by
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr⟩ := hr.reify hE hΓ
  exact .universe (hd.quot ht hr)

theorem Computable.quotMk (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α) (ha : E[Γ] ⊩ a : α) :
    E[Γ] ⊩ .quotMk η u α r a : .quot η u α r := by
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr'⟩ := hr.reify hE hΓ
  have ⟨_, ha'⟩ := ha.reify hE hΓ
  have he := Defeq.quotMkDF (η := η) hα.typed hr.typed ha.typed
  exact .intro (hd.quot ht hr') ⟨he, .mk (.refl .quotMk) ht hr' ha' ha⟩

theorem Valid.eqApp {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block)
    (hd : IndFormation E ℓ ηeq)
    (hβ : E[Γ] ⊨ β : .sort v) (ha : E[Γ] ⊨ a : β) (hb : E[Γ] ⊨ b : β) :
    E[Γ] ⊨ Quot.eqApp ηeq v β a b : .prop := by
  have h := Valid.ind (Γ := Γ) (η := ηeq) (s := 0)
    (ls := ![v]) (ps := ![β, a]) (is := ![b])
    hE hd (fun
      | ⟨0, _⟩ => by simpa! [hEq, Inductive.paramType] using hβ
      | ⟨1, _⟩ => by simpa! [hEq, Inductive.paramType] using ha)
    (fun
      | ⟨0, _⟩ => by simpa! [hEq, Inductive.indexType, Ctx.proj] using hb)
  rw [hEq] at h
  simpa [Quot.eqApp] using h

theorem Valid.compatType {ηeq : Head ζ (.inductive Eq.sig)}
    (hEq : (E.get ηeq).block = Eq.block)
    (hd : IndFormation E ℓ ηeq)
    (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α)
    (hβ : E[Γ] ⊨ β : .sort v) (hf : E[Γ] ⊨ f : .forallE α β.wk) :
    E[Γ] ⊨ Quot.compatType ηeq v α r β f : .prop := by
  let Δ := (Γ.snoc α).snoc α.wk
  have hd' : E[Δ] ⊨ α.wk.wk : .sort u := (hα.wk α).wk α.wk
  have ha : E[Δ] ⊨ .var (Fin.last n).castSucc : α.wk.wk := by
    simpa [Δ] using Valid.var (E := E) (Γ := Δ) (Fin.last n).castSucc
  have hb : E[Δ] ⊨ .var (Fin.last (n + 1)) : α.wk.wk := by
    simpa [Δ] using Valid.var (E := E) (Γ := Δ) (Fin.last (n + 1))
  have hr' : E[Δ] ⊨ r.wk.wk : Quot.relType α.wk.wk := by
    simpa [Δ, Expr.wk, Quot.relType] using (hr.wk α).wk α.wk
  have hr₁ := Valid.app hE hd' ((hd'.wk _).forallE hE (.sort .zero)) hr' ha
  rw [Expr.inst, Expr.subst, ← Expr.inst, Expr.inst_wk] at hr₁
  have he := Valid.app hE hd' (.sort .zero) hr₁ hb
  have hc : E[Δ] ⊨ β.wk.wk : .sort v := (hβ.wk α).wk α.wk
  have hf' : E[Δ] ⊨ f.wk.wk : .forallE α.wk.wk β.wk.wk.wk := by
    simpa [Δ, Expr.wk] using (hf.wk α).wk α.wk
  have ht := hc.wk α.wk.wk
  have hfa := Valid.app hE hd' ht hf' ha
  have hfb := Valid.app hE hd' ht hf' hb
  rw [Expr.inst_wk] at hfa hfb
  have eq := Valid.eqApp hE hEq hd hc hfa hfb
  have h := hα.forallE hE ((hα.wk α).forallE hE (he.forallE hE (eq.wk _)))
  unfold Quot.compatType
  simpa (disch := omega) [Level.imax_zero, Expr.prop, Quot.eqApp, Expr.wk,
    Expr.appList, Expr.wkFrom, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one] using h

theorem Valid.quot (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α) :
    E[Γ] ⊨ .quot η u α r : .sort (.max .one u) := by
  refine ⟨fun w => ?_⟩
  have h := hr.subst w
  simp only [Expr.subst, Expr.wk_subst_lift] at h
  exact .quot hE w.target (hα.subst w) h

theorem Valid.quotMk (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α)
    (ha : E[Γ] ⊨ a : α) :
    E[Γ] ⊨ .quotMk η u α r a : .quot η u α r := by
  refine ⟨fun w => ?_⟩
  have er := hr.subst w
  simp only [Expr.subst, Expr.wk_subst_lift] at er
  exact .quotMk hE w.target (hα.subst w) er (ha.subst w)

theorem Valid.quotLift (hα : E[Γ] ⊨ α : .sort u) (hr : E[Γ] ⊨ r : Quot.relType α)
    (hβ : E[Γ] ⊨ β : .sort v) (hf : E[Γ] ⊨ f : .forallE α β.wk)
    (hp : E[Γ] ⊨ p : Quot.compatType (E.get η).eqHead v α r β f)
    (ha : E[Γ] ⊨ a : .quot η u α r) :
    E[Γ] ⊨ .quotLift η u v α r β f p a : β := by
  refine ⟨fun w => ?_⟩
  have ht := (hα.forallE hE (hβ.wk α)).subst w
  have er := hr.subst w
  have ef := hf.subst w
  have ep := hp.subst w
  have ea := ha.subst w
  simp only [Expr.subst, Expr.wk_subst_lift] at er ef ea ht
  refine Computable.quotLift hE w.target (hα.subst w) er (hβ.subst w) ht ef ?_ ea
  simpa [Quot.compatType, Quot.eqApp, Expr.subst, Fin.fun_vecCons, Fin.fun_vecEmpty,
    Fin.const_fin_one] using ep

end Metalean.Normalisation
