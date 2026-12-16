/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Reflection
public import Metalean.Normalisation.Join
import Metalean.Meta.Judgement
import Metalean.Typing.Inversion
import Metalean.Injectivity.Inversion

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {a b A B C : Expr ζ ℓ n} {u v : Level ℓ} {P : Candidates ζ ℓ n}
  {σ : Subst ζ ℓ n m}

section
set_option hygiene false
scoped notation:65 E "[" Γ "]" " ⊩ " a:66 " : " A:lead => Computable E Γ A a
scoped notation:65 E "[" Γ "]" " ⊨ " a:66 " : " A:lead => Valid E Γ a A
scoped notation:65 E "[" Γ "]" " ⊨ " "ok" => ValidCtx E Γ
end

judgement Computable (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A a : Expr ζ ℓ n) : Prop where

  Reducible E Γ u A P
  P a
  ──────────────────── intro {u : Level ℓ} {P : Candidates ζ ℓ n}
  E[Γ] ⊩ a : A

theorem Layer.eq_computable {k : Nat} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hr : Layer E k (Normalisation.below E k) Γ u A P) : Computable E Γ A = P := by
  ext a
  refine ⟨fun ha => ?_, .intro hr.reducible⟩
  have .intro ht ha := ha
  rw [hr.transport hE hΓ ht]
  exact ha

namespace Computable

theorem reify (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ a : A) :
    ∃ x : Form E ℓ n .normal, E[Γ] ⊢ a ⇓ x : A := by
  have .intro ht ha := h
  exact ht.reify hE hΓ ha

theorem typed (h : E[Γ] ⊩ a : A) : E[Γ] ⊢ a : A := by
  have .intro hr ha := h
  exact hr.typed ha

theorem map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊩ a : A) :
    E[Δ] ⊩ a.subst σ : A.subst σ := by
  have .intro hr ha := h
  have ⟨_, ht, hm⟩ := Reducible.map hσ hr
  exact .intro ht (hm ha)

theorem «universe» (hr : Reducible E Γ u A P) :
    E[Γ] ⊩ A : .sort u := by
  have ⟨_, ht⟩ := hr.typeNorm
  exact .intro (Reducible.sort E Γ u) ⟨ht.typed, P, hr⟩

variable (hE : EnvWF E)
include hE

theorem sort_inv (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ A : .sort u) :
    ∃ P, Reducible E Γ u A P := by
  rw [(Reducible.sort E Γ u).eq_computable hE hΓ] at h
  exact h.rel

theorem decode (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ A : .sort u) :
    Reducible E Γ u A (Computable E Γ A) := by
  have ⟨_, hr⟩ := h.sort_inv hE hΓ
  rw [hr.eq_computable hE hΓ]
  exact hr

theorem conv (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ a : A)
    (hb : E[Γ] ⊩ B : .sort v) (he : E[Γ] ⊢ a : B) : E[Γ] ⊩ a : B := by
  have ht := Defeq.uniqTy hE hΓ h.typed he
  have .intro hr ha := h
  rw [(hr.mono (le_max_left _ _)).unique hE hΓ ht ((hb.decode hE hΓ).mono (le_max_right _ _))] at ha
  exact ha

theorem last (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ A : .sort u) :
    E[Γ.snoc A] ⊩ .var (Fin.last n) : A.wk := by
  let hw := Embedding.wk hΓ ⟨u, ht.typed⟩
  have hd := (ht.map hw).decode hE hw.target
  rw [Expr.subst_wk] at hd
  exact hd.reflect hE hw.target (z := .var (Fin.last n))
    (by simpa using Neutral.var (hw.target.get (Fin.last n)))

end Computable

structure ComputableSubst (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) : Prop where
  target : E[Δ] ⊢ ok
  var : ∀ i, E[Δ] ⊩ σ i : (Γ.get i).subst σ

namespace ComputableSubst

theorem typed (h : ComputableSubst E Γ Δ σ) : E[Δ] ⊢ σ ⊣ Γ :=
  fun i => (h.var i).typed

theorem map {ρ : Subst ζ ℓ m p} (hρ : Embedding E Δ Θ ρ)
    (h : ComputableSubst E Γ Δ σ) : ComputableSubst E Γ Θ (σ.comp ρ) := by
  refine ⟨hρ.target, fun i => ?_⟩
  simpa using (h.var i).map hρ

theorem snoc {a : Expr ζ ℓ m} (h : ComputableSubst E Γ Δ σ)
    (ha : E[Δ] ⊩ a : A.subst σ) : ComputableSubst E (Γ.snoc A) Δ (σ.extend a) := by
  refine ⟨h.target, fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend] using ha
  | cast i => simpa [Expr.wk_subst_extend] using h.var i

theorem lift (hE : EnvWF E) (w : ComputableSubst E Γ Δ σ) (ha : E[Δ] ⊩ A.subst σ : .sort u) :
    ComputableSubst E (Γ.snoc A) (Δ.snoc (A.subst σ)) σ.lift := by
  let hw := Embedding.wk w.target ⟨u, ha.typed⟩
  have hl := Computable.last hE w.target ha
  rw [← Expr.subst_wk, Expr.subst_subst] at hl
  simpa using (w.map hw).snoc (A := A) hl

theorem of_snoc {a : Expr ζ ℓ m}
    (w : ComputableSubst E (Γ.snoc A) Δ (σ.extend a)) :
    ComputableSubst E Γ Δ σ ∧ E[Δ] ⊩ a : A.subst σ :=
  ⟨⟨w.target, fun i => by simpa [Expr.wk_subst_extend] using w.var i.castSucc⟩,
    by simpa [Expr.wk_subst_extend] using w.var (Fin.last n)⟩

end ComputableSubst

structure Valid (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Prop where
  subst : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, ComputableSubst E Γ Δ σ →
    E[Δ] ⊩ a.subst σ : A.subst σ

namespace Valid

theorem const {kind k} {η : Head ζ (.const kind k)} {ls : Fin k → Level ℓ}
    (hE : EnvWF E) (h : kind ≠ .def) (ht : E[Γ] ⊨ (E.get η).constType{ls}.wkClosed : .sort u) :
    E[Γ] ⊨ .const η ls : (E.get η).constType{ls}.wkClosed := by
  refine ⟨fun w => ?_⟩
  have ht := (ht.subst w).decode hE w.target
  simp only [Expr.wkClosed_subst] at ht ⊢
  have ⟨_, hn⟩ := ht.typeNorm
  exact ht.reflect hE w.target (.const h ⟨_, hn.typed⟩)

theorem var (i : Var n) : E[Γ] ⊨ .var i : Γ.get i :=
  ⟨fun h => h.var i⟩

theorem wk (h : E[Γ] ⊨ a : A) (C : Expr ζ ℓ n) :
    E[Γ.snoc C] ⊨ a.wk : A.wk := by
  constructor
  intro m Δ σ w
  rw [← Subst.extend_wk_comp σ] at w ⊢
  simpa [Expr.wk_subst] using h.subst w.of_snoc.1

theorem sort (u : Level ℓ) : E[Γ] ⊨ .sort u : .sort (.succ u) :=
  ⟨fun _ => .universe (Reducible.sort E _ u)⟩

theorem conv (hE : EnvWF E) (h : E[Γ] ⊨ a : A) (ht : E[Γ] ⊨ B : .sort u) (he : E[Γ] ⊢ a : B) :
    E[Γ] ⊨ a : B :=
  ⟨fun w => (h.subst w).conv hE w.target (ht.subst w) (he.substitution w.typed)⟩

end Valid

judgement ValidCtx (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → Prop where

  ──────────────────── nil
  E[.nil] ⊨ ok

  E[Γ] ⊨ ok
  E[Γ] ⊨ A : .sort u
  ──────────────────── snoc {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {u : Level ℓ}
  E[Γ.snoc A] ⊨ ok

theorem ValidCtx.identity (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) : ComputableSubst E Γ Γ Subst.id := by
  induction hΓ with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | snoc _ ha ih => simpa using ih.lift hE (ha.subst ih)

theorem Valid.typed (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ a : A) : E[Γ] ⊢ a : A := by
  simpa using (h.subst (hΓ.identity hE)).typed

theorem ValidCtx.relatedOfTypes (hΓ : E[Γ] ⊨ ok) (hΔ : E[Δ] ⊢ ok)
    (h : ∀ i {u}, E[Δ] ⊩ (Γ.get i).subst σ : .sort u → E[Δ] ⊩ σ i : (Γ.get i).subst σ) :
    ComputableSubst E Γ Δ σ := by
  induction hΓ with
  | nil => exact ⟨hΔ, fun i => i.elim0⟩
  | @snoc n Γ A u _ ht ih =>
    have w := ih (σ := Subst.wk.comp σ) fun i {_} hi => by
      simpa [Expr.wk_subst] using h i.castSucc (by simpa [Expr.wk_subst] using hi)
    have ha := h (Fin.last n) (by simpa [Expr.wk_subst] using ht.subst w)
    rw [Ctx.get_last, Expr.wk_subst] at ha
    simpa using w.snoc (A := A) ha

variable (hE : EnvWF E)
include hE

theorem Computable.forallE {B : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (hd : E[Γ] ⊩ A : .sort u)
    (hc : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ a, E[Δ] ⊩ a : A.subst σ → E[Δ] ⊩ B.subst (σ.extend a) : .sort v) :
    E[Γ] ⊩ .forallE A B : .sort (.imax u v) := by
  let hw := Embedding.wk hΓ ⟨_, hd.typed⟩
  have hb := hc hw _ (by simpa [Expr.subst_wk] using Computable.last hE hΓ hd)
  simp only [Subst.extend_wk, Expr.subst_id] at hb
  have ⟨_, ht⟩ := hd.reify hE hΓ
  have ⟨_, hb⟩ := hb.reify hE hw.target
  have hπ := normal_forallE ht hb
  by_cases hz : v = .zero
  · rw [(Level.imax_eq_zero_iff u v).mpr hz] at hπ ⊢
    exact .universe (Reducible.proof hπ)
  exact .universe (Reducible.pi
    (P := fun {_ Δ σ} _ => Computable E Δ (A.subst σ))
    (Q := fun {_ Δ σ} _ a => Computable E Δ (B.subst (σ.extend a))) hz hπ
    (fun hσ => (hd.map hσ).decode hE hσ.target)
    (fun hσ a ha => (hc hσ a ha).decode hE hσ.target))

theorem Valid.forallE {B : Expr ζ ℓ (n + 1)}
    (hd : E[Γ] ⊨ A : .sort u) (hc : E[Γ.snoc A] ⊨ B : .sort v) :
    E[Γ] ⊨ .forallE A B : .sort (.imax u v) := by
  refine ⟨fun w => .forallE hE w.target (hd.subst w) ?_⟩
  intro l Θ ρ hρ a ha
  rw [Expr.subst_subst] at ha
  simpa using hc.subst ((w.map hρ).snoc ha)

theorem Computable.of_proof (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ A : .prop)
    (he : E[Γ] ⊢ a : A) : E[Γ] ⊩ a : A := by
  have ⟨_, hp⟩ := (ht.decode hE hΓ).typeNorm
  exact .intro (Reducible.proof hp) ⟨he, trivial⟩

judgement DataType (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) : Prop where

  u ≠ .zero
  E[Γ] ⊩ A : .sort u
  ──────────────────── intro {u : Level ℓ}
  DataType E Γ A

omit hE in
theorem Computable.dataType (h : E[Γ] ⊩ a : A)
    (hu : ∀ {x u}, E[Γ] ⊢ A ⇓ x : .sort u → u ≠ .zero) : DataType E Γ A := by
  have .intro hr _ := h
  have ⟨_, ht⟩ := hr.typeNorm
  exact .intro (hu ht) (.universe hr)

omit hE in
theorem DataType.map (hσ : Embedding E Γ Δ σ) (h : DataType E Γ A) :
    DataType E Δ (A.subst σ) := by
  have .intro hu ht := h
  exact .intro hu (ht.map hσ)

theorem DataType.pi_inv {B : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (h : DataType E Γ (.forallE A B)) :
    (∃ u, E[Γ] ⊩ A : .sort u) ∧
    (∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ a, E[Δ] ⊩ a : A.subst σ → DataType E Δ (B.subst (σ.extend a))) ∧
    Computable E Γ (.forallE A B) = Terms E Γ (.forallE A B)
      (FunctionTerms (E := E) (Γ := Γ) (fun {_ Δ σ} _ => Computable E Δ (A.subst σ))
        (fun {_ Δ σ} _ a => Computable E Δ (B.subst (σ.extend a)))) := by
  have .intro hu ht := h
  have hr := ht.decode hE hΓ
  generalize Computable E Γ (.forallE A B) = R at hr ⊢
  have .intro ht hs := hr
  obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv ht
  cases hs with
  | proof => exact (hu rfl).elim
  | pi hw hπ hd hc =>
    obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (Heads.unique (.refl .pi) hπ)
    refine ⟨⟨_, by simpa using Computable.universe (hd (.id hΓ)).reducible⟩, ?_, ?_⟩
    · intro m Δ σ hσ a ha
      rw [(hd hσ).eq_computable hE hσ.target] at ha
      exact .intro hw (.universe (hc hσ a ha).reducible)
    exact congrArg (Terms E Γ (.forallE A B)) (FunctionTerms.congr
      (fun hσ => ((hd hσ).eq_computable hE hσ.target).symm)
      (fun hσ a ha => ((hc hσ a ha).eq_computable hE hσ.target).symm))

theorem DataType.app {B : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (h : DataType E Γ (.forallE A B))
    (ha : E[Γ] ⊩ a : A) :
    DataType E Γ (B.inst a) ∧
    ∀ {f}, E[Γ] ⊩ f : .forallE A B → E[Γ] ⊩ .app f a : B.inst a := by
  have ⟨_, hc, he⟩ := h.pi_inv hE hΓ
  have ha' : E[Γ] ⊩ a : A.subst Subst.id := by simpa
  rw [he]
  exact ⟨hc (.id hΓ) a ha', fun hf => by simpa [Expr.inst] using hf.rel.app (.id hΓ) ha'⟩

theorem Computable.app {f : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (hπ : E[Γ] ⊩ .forallE A B : .sort (.imax u v))
    (hc : E[Γ] ⊩ B.inst a : .sort v)
    (hf : E[Γ] ⊩ f : .forallE A B) (ha : E[Γ] ⊩ a : A) :
    E[Γ] ⊩ .app f a : B.inst a := by
  by_cases hz : v = .zero
  · subst v
    exact .of_proof hE hΓ hc (hf.typed.app ha.typed)
  have ht := DataType.intro ((Level.imax_eq_zero_iff u v).not.mpr hz) hπ
  exact (ht.app hE hΓ ha).2 hf

theorem Valid.app {f : Expr ζ ℓ n} {B : Expr ζ ℓ (n + 1)}
    (hd : E[Γ] ⊨ A : .sort u) (hc : E[Γ.snoc A] ⊨ B : .sort v)
    (hf : E[Γ] ⊨ f : .forallE A B) (ha : E[Γ] ⊨ a : A) :
    E[Γ] ⊨ .app f a : B.inst a := by
  constructor
  intro m Δ σ w
  have ht := hc.subst (w.snoc (ha.subst w))
  rw [← Expr.inst_subst_lift σ B] at ht
  rw [Expr.subst, Expr.inst_subst]
  exact .app hE w.target ((hd.forallE hE hc).subst w) ht (hf.subst w) (ha.subst w)

structure Validity (E : Env ζ) (ℓ : Nat) : Prop where
  valid : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A}, E[Γ] ⊢ ok → E[Γ] ⊢ a : A → E[Γ] ⊨ a : A

theorem Validity.identity (h : Validity E ℓ)
    (hΓ : E[Γ] ⊢ ok) : ComputableSubst E Γ Γ Subst.id := by
  apply ValidCtx.identity hE
  induction hΓ with
  | nil => exact .nil
  | snoc hΓ ht ih =>
    have ⟨_, ha⟩ := ht
    exact .snoc ih (h.valid hΓ ha)

theorem Validity.fundamental (h : Validity E ℓ) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊩ a : A := by
  simpa using (h.valid hΓ ha).subst (h.identity hE hΓ)

theorem Validity.total (h : Validity E ℓ) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    ∃ x, E[Γ] ⊢ a ⇓ x : A :=
  (h.fundamental hE hΓ ha).reify hE hΓ

end Metalean.Normalisation
