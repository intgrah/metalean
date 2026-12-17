/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Formation
import Metalean.Typing.Quot
import Metalean.Injectivity.Inversion

public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {η : Head ζ .quot} {u v : Level ℓ} {α r β f p a b : Expr ζ ℓ n}
  {α' r' : Form E ℓ n .normal}

variable (hE : EnvWF E)
include hE

theorem Computable.quotLiftMk {α₁ r₁ : Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero)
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
  exact h.expand (.quotIota hu) (hl.trans hi)

omit hE in
private theorem Reducible.quot (hu : u ≠ .zero) (hd : Reducible E Γ u α (Computable E Γ α))
    (ht : E[Γ] ⊢ α ⇓ α' : .sort u) (hr : E[Γ] ⊢ r ⇓ r' : Quot.relType α) :
    Reducible E Γ u (.quot η u α r)
      (Terms E Γ (.quot η u α r) (QuotTerms E Γ η u α' r' (Computable E Γ α))) :=
  .intro (.refl .quot (.quotDF ht.typed hr.typed)) (.quot ht hr) (.quot hu hd)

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
  by_cases hu : u = .zero
  · subst u
    have ht := Quot.rep_typed hα.typed hr.typed ha.typed
    have hc := Computable.app hE hΓ hπ (by simpa using hβ) hf (.of_proof hE hΓ hα ht)
    rw [Expr.inst_wk] at hc
    exact hc.expand .quotLiftProp (Quot.liftProp hα.typed hr.typed hβ.typed hf.typed hp.typed ha.typed)
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr'⟩ := hr.reify hE hΓ
  have hab := ha
  rw [(hd.quot hu ht hr').eq_computable hE hΓ] at hab
  suffices ∀ {b}, E[Γ] ⊢ a ↠ b → E[Γ] ⊩ .quotLift η u v α r β f p b : β →
      E[Γ] ⊩ .quotLift η u v α r β f p a : β by
    cases hab.rel with
    | mk hh hd he _ hb =>
      have hc := Computable.app hE hΓ hπ (by simpa using hβ) hf hb
      rw [Expr.inst_wk] at hc
      exact this hh (hc.quotLiftMk hE hΓ hu ht hr' hβ.typed hf.typed hp.typed hd he hb.typed)
    | neutral hne =>
      have .intro hh hz := hne
      have he := Defeq.uniqTy hE hΓ (hz.typed hE hΓ) (hh.here hE hΓ hab.typed).defeq.right
      have ⟨_, hβ'⟩ := hβ.reify hE hΓ
      have ⟨_, hf'⟩ := hf.reify hE hΓ
      have ⟨_, hp'⟩ := hp.reify hE hΓ
      exact this hh ((hβ.decode hE hΓ).reflect hE hΓ
        (.quotLift hu ht hr' hβ' hf' hp' hz he))
  intro b hh hb
  refine hb.expandHeads hE hΓ (Expr.quotLift η u v α r β f p) hh hab.typed ?_
  intro d e hs he _
  exact ⟨.quotLift hu hs, .quotLiftDF hα.typed hr.typed hβ.typed hf.typed hp.typed he⟩

theorem Valid.relType (hα : E[Γ] ⊨ α : .sort u) :
    E[Γ] ⊨ Quot.relType α : .sort (.imax u (.imax u .one)) :=
  hα.forallE hE ((hα.wk α).forallE hE (.sort .zero))

theorem Computable.quot (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α) :
    E[Γ] ⊩ .quot η u α r : .sort u := by
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr⟩ := hr.reify hE hΓ
  by_cases hu : u = .zero
  · subst u
    exact .universe (.intro (.refl .quot (.quotDF ht.typed hr.typed)) (.quot ht hr) .proof)
  exact .universe (hd.quot hu ht hr)

theorem Computable.quotMk (hΓ : E[Γ] ⊢ ok)
    (hα : E[Γ] ⊩ α : .sort u) (hr : E[Γ] ⊩ r : Quot.relType α) (ha : E[Γ] ⊩ a : α) :
    E[Γ] ⊩ .quotMk η u α r a : .quot η u α r := by
  by_cases hu : u = .zero
  · subst u
    exact .of_proof hE hΓ (.quot hE hΓ hα hr) (.quotMkDF hα.typed hr.typed ha.typed)
  have hd := hα.decode hE hΓ
  have ⟨_, ht⟩ := hd.typeNorm
  have ⟨_, hr'⟩ := hr.reify hE hΓ
  have ⟨_, ha'⟩ := ha.reify hE hΓ
  have he := Defeq.quotMkDF (η := η) hα.typed hr.typed ha.typed
  exact .intro (hd.quot hu ht hr') ⟨he, .mk (.refl .quotMk) ht hr' ha' ha⟩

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
    E[Γ] ⊨ .quot η u α r : .sort u := by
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
