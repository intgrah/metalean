/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Readback

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

section Validity

variable {ζ : Sigs} {E : Env ζ} {ℓ n m p : Nat} {Γ : Ctx ζ ℓ 0 n}
  {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {a b A B C : Expr ζ ℓ n} {u v : Level ℓ} {P : Expr ζ ℓ n → Prop}
  {σ : Subst ζ ℓ n m}

section
set_option hygiene false
scoped notation:65 E "[" Γ "]" " ⊩ " a:66 " : " A:lead => Computable E Γ A a
scoped notation:65 E "[" Γ "]" " ⊨ " a:66 " : " A:lead => Valid E Γ a A
scoped notation:65 E "[" Γ "]" " ⊨ " "ok" => ValidCtx E Γ
end

/-- `E[Γ] ⊩ a : A` means that `a` belongs to some reducibility candidate for `A`. -/
judgement Computable (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (A a : Expr ζ ℓ n) : Prop where

  Reducible E Γ u A P
  P a
  ──────────────────── intro {u : Level ℓ} {P : Expr ζ ℓ n → Prop}
  E[Γ] ⊩ a : A

theorem Layer.eq_computable {k : Nat} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (hr : Layer E k (Normalisation.below E k) Γ u A P) : Computable E Γ A = P := by
  ext a
  refine ⟨fun ⟨ht, ha⟩ => ?_, .intro hr.reducible⟩
  have ⟨_, hn⟩ := hr.typeNorm
  rw [hr.transport hE hΓ (.ofDefEq hn.typed) ht]
  exact ha

namespace Computable

theorem reify (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) : E[Γ] ⊩ a : A →
    ∃ x : Nf E ℓ n, E[Γ] ⊢ a ⇓ x : A
  | ⟨ht, ha⟩ => ht.reify hE hΓ ha

theorem typed : E[Γ] ⊩ a : A → E[Γ] ⊢ a : A
  | ⟨hr, ha⟩ => hr.typed ha

theorem map (hσ : Embedding E Γ Δ σ) : E[Γ] ⊩ a : A → E[Δ] ⊩ a.subst σ : A.subst σ
  | ⟨hr, ha⟩ =>
    have ⟨_, ht, hm⟩ := Reducible.map hσ hr
    ⟨ht, hm ha⟩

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
  rw [hr.transport hE hΓ ht (hb.decode hE hΓ)] at ha
  exact ha

theorem last (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ A : .sort u) :
    E[Γ.snoc A] ⊩ .var (Fin.last n) : A.wk := by
  let hw := Embedding.wk hΓ ⟨u, ht.typed⟩
  have hd := (ht.map hw).decode hE hw.target
  rw [Expr.subst_wk] at hd
  exact hd.reflect hE hw.target (z := .var (Fin.last n))
    (by simpa using Neutral.var (hw.target.get (Fin.last n)))

end Computable

/--
`Δ` is well formed and `σ` assigns each variable of `Γ` a computable term in `Δ`
at its substituted type.
-/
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

/--
`E[Γ] ⊨ a : A` means that every computable substitution `σ` makes `a[σ]` computable
at `A[σ]`.
-/
structure Valid (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Prop where
  subst : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, ComputableSubst E Γ Δ σ →
    E[Δ] ⊩ a.subst σ : A.subst σ

namespace Valid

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

/-- `E[Γ] ⊨ ok` means that each declaration has a valid type in the preceding context. -/
def ValidCtx (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Γ.Forall fun Θ A => ∃ u, E[Θ] ⊨ A : .sort u

theorem ValidCtx.identity (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) : ComputableSubst E Γ Γ Subst.id := by
  induction hΓ with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | snoc _ ha ih =>
    have ⟨_, ha⟩ := ha
    simpa using ih.lift hE (ha.subst ih)

theorem Valid.typed (hE : EnvWF E) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ a : A) : E[Γ] ⊢ a : A := by
  simpa using (h.subst (hΓ.identity hE)).typed

theorem ValidCtx.relatedOfTypes (hΓ : E[Γ] ⊨ ok) (hΔ : E[Δ] ⊢ ok)
    (h : ∀ i {u}, E[Δ] ⊩ (Γ.get i).subst σ : .sort u → E[Δ] ⊩ σ i : (Γ.get i).subst σ) :
    ComputableSubst E Γ Δ σ := by
  induction hΓ with
  | nil => exact ⟨hΔ, fun i => i.elim0⟩
  | @snoc n Γ A _ ht ih =>
    have ⟨_, ht⟩ := ht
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

/-- `A` is computable at a sort of nonzero level. -/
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
  have .intro et ct hs := hr
  obtain rfl := et.unique (.refl .pi et.defeq.left)
  obtain ⟨_, _, _, _, _, _, rfl⟩ := forallE_inv (et.normal_type ct)
  cases hs with
  | proof => exact (hu rfl).elim
  | pi hw hd hc =>
    refine ⟨⟨_, by simpa using Computable.universe (hd (.id hΓ)).reducible⟩, ?_, ?_⟩
    · intro m Δ σ hσ a ha
      rw [(hd hσ).eq_computable hE hσ.target] at ha
      exact .intro hw (.universe (hc hσ a ha).reducible)
    exact congrArg (Terms E Γ (.forallE A B)) (FunctionTerms.congr
      (fun hσ => ((hd hσ).eq_computable hE hσ.target).symm)
      (fun hσ a ha _ => ((hc hσ a ha).eq_computable hE hσ.target).symm))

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

/-- Every typing judgement in a well-formed context is valid in the normalisation model. -/
structure Validity (E : Env ζ) (ℓ : Nat) : Prop where
  valid : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A}, E[Γ] ⊢ ok → E[Γ] ⊢ a : A → E[Γ] ⊨ a : A

theorem Validity.identity (h : Validity E ℓ)
    (hΓ : E[Γ] ⊢ ok) : ComputableSubst E Γ Γ Subst.id :=
  ValidCtx.identity hE (Tele.Forall.mono (fun hΓ ⟨u, ha⟩ => ⟨u, h.valid hΓ ha⟩) hΓ)

theorem Validity.fundamental (h : Validity E ℓ) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊩ a : A := by
  simpa using (h.valid hΓ ha).subst (h.identity hE hΓ)

theorem Validity.total (h : Validity E ℓ) (hΓ : E[Γ] ⊢ ok) (ha : E[Γ] ⊢ a : A) :
    ∃ x, E[Γ] ⊢ a ⇓ x : A :=
  (h.fundamental hE hΓ ha).reify hE hΓ

end Validity

section Expansion

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a a' b A A' B : Expr ζ ℓ n} {u v : Level ℓ}

theorem Computable.expand (hs : E[Γ] ⊢ a ↝ a')
    (he : E[Γ] ⊢ a ≡ a' : A) (h : E[Γ] ⊩ a' : A) :
    E[Γ] ⊩ a : A := by
  have .intro ht ha := h
  exact .intro ht (Layer.expand ht hs he ha)

theorem Computable.expandHeads {T : Expr ζ ℓ n}
    (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (f : Expr ζ ℓ n → Expr ζ ℓ n)
    (hs : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : T)
    (hc : ∀ {d e}, E[Γ] ⊢ d ↝ e → E[Γ] ⊢ d ≡ e : T → E[Γ] ⊢ e ≡ b : T →
      E[Γ] ⊢ f d ↝ f e ∧ E[Γ] ⊢ f d ≡ f e : A)
    (h : E[Γ] ⊩ f b : A) : E[Γ] ⊩ f a : A := by
  induction hs with
  | refl => exact h
  | step hs he hr ih =>
    have he := he.retype hE hΓ ha
    have ⟨hs, hd⟩ := hc hs he (hr.here hE hΓ he.right).defeq
    exact (ih he.right hc h).expand hs hd

variable (hE : EnvWF E)
include hE

theorem Computable.lam {B e : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (hd : E[Γ] ⊩ A : .sort u)
    (he : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ a, E[Δ] ⊩ a : A.subst σ →
      E[Δ] ⊩ B.subst (σ.extend a) : .sort v ∧
      E[Δ] ⊩ e.subst (σ.extend a) : B.subst (σ.extend a)) :
    E[Γ] ⊩ .forallE A B : .sort (.imax u v) ∧
    E[Γ] ⊩ .lam A e : .forallE A B := by
  have ht := Computable.forallE (B := B) hE hΓ hd fun hσ a ha => (he hσ a ha).1
  refine ⟨ht, ?_⟩
  let hw := Embedding.wk hΓ ⟨_, hd.typed⟩
  have ⟨hc, hb⟩ := he hw (.var (Fin.last n)) (by simpa [Expr.subst_wk] using Computable.last hE hΓ hd)
  simp only [Subst.extend_wk, Expr.subst_id] at hc hb
  have hl := Defeq.lamDF hd.typed hc.typed hc.typed hb.typed hb.typed
  by_cases hz : v = .zero
  · rw [(Level.imax_eq_zero_iff u v).mpr hz] at ht
    exact .of_proof hE hΓ ht hl
  have hπ := DataType.intro ((Level.imax_eq_zero_iff u v).not.mpr hz) ht
  rw [(hπ.pi_inv hE hΓ).2.2]
  refine ⟨hl, ⟨_, .refl .lam⟩, ?_⟩
  intro m Δ σ hσ a ha
  have hβ := (hb.typed.substitution (hσ.typed.lift ⟨_, hd.typed⟩)).beta_inst ha.typed
  rw [← Expr.inst_subst_lift]
  exact Computable.expand .beta hβ (by simpa using (he hσ a ha).2)

theorem Valid.of_proof (he : E[Γ] ⊢ a : A) (ht : E[Γ] ⊨ A : .prop) : E[Γ] ⊨ a : A :=
  ⟨fun w => .of_proof hE w.target (ht.subst w) (he.substitution w.typed)⟩

theorem Valid.lam {e C : Expr ζ ℓ (n + 1)}
    (hd : E[Γ] ⊨ A : .sort u) (hc : E[Γ.snoc A] ⊨ C : .sort v)
    (he : E[Γ.snoc A] ⊨ e : C) :
    E[Γ] ⊨ .lam A e : .forallE A C := by
  refine ⟨fun w => (Computable.lam (v := v) hE w.target (hd.subst w) ?_).2⟩
  intro l Θ ρ hρ a ha
  rw [Expr.subst_subst] at ha
  have wa := (w.map hρ).snoc ha
  simpa using And.intro (hc.subst wa) (he.subst wa)

omit hE

theorem Valid.expand (he : E[Γ] ⊢ a ≡ a' : A)
    (hs : ∀ {m} (Δ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ n m), E[Δ] ⊢ a.subst σ ↝ a'.subst σ)
    (h : E[Γ] ⊨ a' : A) : E[Γ] ⊨ a : A :=
  ⟨fun w => (h.subst w).expand (hs _ _) (he.substitution w.typed)⟩

theorem Valid.delta {η : Head ζ (.const .def k)} {ls : Fin k → Level ℓ}
    (ht : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u)
    (he : E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed)
    (h : E[Γ] ⊨ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed) :
    E[Γ] ⊨ .const η ls : (E.get η).constType{ls}.wkClosed := by
  apply h.expand (.delta ht he)
  intro m Δ σ
  rw [Expr.wkClosed_subst]
  exact .delta

theorem Valid.wkClosed {a A : Expr ζ ℓ 0} (h : E[.nil] ⊨ a : A) :
    E[Γ] ⊨ a.wkClosed : A.wkClosed := by
  induction Γ with
  | nil => exact h
  | snoc _ C ih => exact ih.wk C

end Expansion

section Telescope

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)} {Θ : Ctx ζ ℓ 0 m}
  {u : Level ℓ} {σ : Subst ζ ℓ n m} {a A : Expr ζ ℓ n}

theorem Valid.wkN (h : E[Γ] ⊨ a : A) :
    E[Γ ++ Δ] ⊨ a.wkN k : A.wkN k := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ C ih => exact ih.wk C

section
variable (hE : EnvWF E)
include hE

theorem Valid.piTeleLevel {Δ : Ctx ζ ℓ n m} {C : Expr ζ ℓ m}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u) :
    ∃ v, (v = Level.zero ↔ u = .zero) ∧ E[Γ] ⊨ Δ.pi C : .sort v := by
  induction Δ generalizing u with
  | nil => exact ⟨u, Iff.rfl, hc⟩
  | snoc Δ A ih =>
    have .snoc hΔ ⟨_, ha⟩ := hΔ
    have ⟨_, hv, ht⟩ := ih hΔ (ha.forallE hE hc)
    exact ⟨_, hv.trans (Level.imax_eq_zero_iff _ _), ht⟩

theorem Valid.piTele {Δ : Ctx ζ ℓ n m} {C : Expr ζ ℓ m}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u) :
    ∃ v, E[Γ] ⊨ Δ.pi C : .sort v := by
  have ⟨_, _, ht⟩ := hc.piTeleLevel hE hΔ
  exact ⟨_, ht⟩

theorem DataType.apps {p : Nat} {Δ : Ctx ζ ℓ m (m + p)}
    {σ : Subst ζ ℓ m n} {xs : Fin p → Expr ζ ℓ n} {B : Expr ζ ℓ (m + p)}
    (hΓ : E[Γ] ⊢ ok) (hr : DataType E Γ ((Δ.pi B).subst σ))
    (hxs : ∀ i, E[Γ] ⊩ xs i :
      (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))) :
    DataType E Γ (B.subst (Fin.append σ xs)) ∧
    ∀ {f}, E[Γ] ⊩ f : (Δ.pi B).subst σ →
      E[Γ] ⊩ f.apps xs : B.subst (Fin.append σ xs) := by
  induction Δ using Tele.addInduction with
  | nil => simp [Ctx.pi] at hr ⊢; exact hr
  | snoc p Δ A ih =>
    have ⟨hπ, hf⟩ := ih (B := .forallE A B) (xs := fun i => xs i.castSucc)
      hr (fun i => by simpa using hxs i.castSucc)
    have hlast := hxs (Fin.last p)
    simp at hlast
    rw [Expr.subst] at hπ
    have ⟨ht, ha⟩ := hπ.app hE hΓ hlast
    refine ⟨?_, fun h => ?_⟩
    · simpa! [Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using ht
    rw [Expr.apps_last]
    simpa! [Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using ha (hf h)

theorem Computable.apps {xs : Fin k → Expr ζ ℓ m} {f : Expr ζ ℓ m} {C : Expr ζ ℓ (n + k)}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs))
    (hf : E[Θ] ⊩ f : (Δ.pi C).subst σ) :
    E[Θ] ⊩ f.apps xs : C.subst (Fin.append σ xs) := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => simpa [Ctx.pi] using hf
  | snoc k Δ A ih =>
    have .snoc hΔ ⟨_, ha⟩ := hΔ
    have hπ := ha.forallE hE hc
    cases xs using Fin.snocCases
    rw [Fin.append_snoc, ← Subst.extend] at w ⊢
    have ⟨w₀, hx⟩ := w.of_snoc
    have ht := hc.subst w
    rw [← Expr.inst_subst_lift _ C] at ht ⊢
    simpa! [Expr.apps_last] using Computable.app hE w.target (hπ.subst w₀) ht (ih hΔ hπ w₀ hf) hx

end

theorem ComputableSubst.liftN (hE : EnvWF E) (w : ComputableSubst E Γ Θ σ)
    (h : E[Γ ++ Δ] ⊨ ok) :
    ComputableSubst E (Γ ++ Δ) (Θ ++ Δ.substN σ k) (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact w
  | snoc k Δ A ih =>
    have .snoc h ⟨_, ha⟩ := h
    exact (ih h).lift hE (ha.subst (ih h))

theorem ComputableSubst.extendFamily {xs : Fin k → Expr ζ ℓ m}
    (w : ComputableSubst E Γ Θ σ)
    (hx : ∀ i, E[Θ] ⊩ xs i :
      (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))) :
    ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs) := by
  refine ⟨w.target, fun i => ?_⟩
  cases i using Fin.addCases with
  | left i => simpa using w.var i
  | right i => simpa [Ctx.get_subst_append_right] using hx i

theorem ComputableSubst.of_append {xs : Fin k → Expr ζ ℓ m}
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs)) :
    ComputableSubst E Γ Θ σ :=
  ⟨w.target, fun i => by simpa using w.var (i.castAdd k)⟩

theorem ComputableSubst.entry {xs : Fin k → Expr ζ ℓ m}
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs)) (i : Fin k) :
    E[Θ] ⊩ xs i :
      (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le)) := by
  simpa [Ctx.get_subst_append_right] using w.var (i.natAdd n)

theorem ComputableSubst.snocFamily {l : Nat} {Ω : Ctx ζ ℓ 0 l} {τ : Subst ζ ℓ m l}
    {xs : Fin k → Expr ζ ℓ m} {A : Expr ζ ℓ (n + k)} {a : Expr ζ ℓ l}
    (w : ComputableSubst E (Γ ++ Δ) Θ (Fin.append σ xs))
    (hτ : Embedding E Θ Ω τ) (ha : E[Ω] ⊩ a : (A.subst (Fin.append σ xs)).subst τ) :
    let ρ := Fin.append (σ.comp τ) (Fin.snoc (fun i => (xs i).subst τ) a)
    ComputableSubst E (Γ ++ Δ.snoc A) Ω ρ := by
  dsimp only
  rw [Expr.subst_subst] at ha
  have wa := (w.map hτ).snoc (A := A) ha
  rw [Subst.append_comp] at wa
  simpa [Fin.append_snoc, Subst.extend] using wa

theorem Computable.of_appsData {p : Nat} {f : Expr ζ ℓ n} {Ξ : Ctx ζ ℓ m (m + p)}
    {ρ : Subst ζ ℓ m n} {B : Expr ζ ℓ (m + p)}
    (hE : EnvWF E) (wf : ComputableSubst E Θ Γ ρ) (hr : DataType E Γ ((Ξ.pi B).subst ρ))
    (hf : E[Γ] ⊢ f : (Ξ.pi B).subst ρ)
    (hn : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ {q} {Ξ' : Ctx ζ ℓ m (m + q)}, Tele.Initial Ξ' Ξ →
      ∀ xs, ComputableSubst E (Θ ++ Ξ') Δ (Fin.append (ρ.comp σ) xs) →
      ∃ t, E[Δ] ⊢ (f.subst σ).apps xs ↠ t)
    (he : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ xs, ComputableSubst E (Θ ++ Ξ) Δ (Fin.append (ρ.comp σ) xs) →
      let C := B.subst (Fin.append (ρ.comp σ) xs)
      let g := (f.subst σ).apps xs
      DataType E Δ C → E[Δ] ⊢ g : C → E[Δ] ⊩ g : C) :
    E[Γ] ⊩ f : (Ξ.pi B).subst ρ := by
  induction Ξ using Tele.addInduction with
  | nil =>
    have h := he (.id wf.target) Fin.elim0 (by simpa using wf)
    simp at h
    exact h hr hf
  | snoc p Ξ A ih =>
    refine ih (B := .forallE A B) hr hf (fun {_ _ _} hσ {_ _} h => hn hσ (.snoc h)) ?_
    intro j Δ σ hσ xs w C g hπ hg
    simp only [C, Expr.subst] at hg hπ ⊢
    have ⟨_, hb, heq⟩ := hπ.pi_inv hE hσ.target
    rw [heq]
    refine ⟨hg, hn hσ (.snoc .refl) xs w, ?_⟩
    intro l Ω τ hτ a ha
    let ys := Subst.comp xs τ
    have ht := hb hτ a ha
    have happ := (hg.substitution hτ.typed).app ha.typed
    have h := he (hσ.comp hτ) (Fin.snoc ys a) (by
      rw [← Subst.comp_assoc]
      exact w.snocFamily hτ ha)
    simp only [Expr.subst_subst, Subst.lift_comp_extend, Subst.append_comp] at ht ⊢
    simp [g, ys, Expr.apps_last, Fin.append_snoc, Subst.extend, Subst.comp_assoc]
      at h ht happ ⊢
    exact h ht happ

theorem Computable.lamTele {B e : Expr ζ ℓ (m + k)}
    (hE : EnvWF E) (hΔ : E[Γ ++ Δ] ⊨ ok) (w : ComputableSubst E Γ Θ σ)
    (he : ∀ {l} {Ω : Ctx ζ ℓ 0 l} {τ : Subst ζ ℓ m l}, Embedding E Θ Ω τ →
      ∀ xs, ComputableSubst E (Γ ++ Δ) Ω (Fin.append (σ.comp τ) xs) →
      E[Ω] ⊩ B.subst (Fin.append τ xs) : .sort u ∧
      E[Ω] ⊩ e.subst (Fin.append τ xs) : B.subst (Fin.append τ xs)) :
    E[Θ] ⊩ (Δ.substN σ k).lam e : (Δ.substN σ k).pi B := by
  induction Δ using Tele.addInduction generalizing u with
  | nil => simpa using (he (.id w.target) Fin.elim0 (by simpa using w)).2
  | snoc k Δ A ih =>
    have .snoc hΔ ⟨v, hd⟩ := hΔ
    refine ih (B := .forallE (A.subst (σ.liftN k)) B) (e := .lam (A.subst (σ.liftN k)) e)
      (u := .imax v u) hΔ ?_
    intro l Ω τ hτ xs wx
    simp only [Expr.subst, Expr.subst_subst, Subst.liftN_comp_append]
    refine Computable.lam hE hτ.target (hd.subst wx) ?_
    intro j Ξ ρ hρ a ha
    have hb := he (hτ.comp hρ) (Fin.snoc (fun i => (xs i).subst ρ) a) (by
      rw [← Subst.comp_assoc]
      exact wx.snocFamily hρ ha)
    simp only [Expr.subst_subst, Subst.lift_comp_extend, Subst.append_comp]
    simpa! [Subst.extend, ← Fin.append_snoc] using hb

theorem Valid.applyBound {C : Expr ζ ℓ (n + k)} (hE : EnvWF E)
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (hf : E[Γ] ⊨ a : Δ.pi C) :
    E[Γ ++ Δ] ⊨ a.applyBound k : C := by
  constructor
  intro m Θ σ w
  rw [← Fin.append_castAdd_natAdd (f := σ)] at w ⊢
  simpa [Expr.applyBound_eq_apps] using Computable.apps hE hΔ hc w (hf.subst w.of_append)

theorem ValidCtx.ofTypes {ts : Fin k → Expr ζ ℓ n} (hΓ : E[Γ] ⊨ ok)
    (ht : ∀ i, ∃ u, E[Γ] ⊨ ts i : .sort u) :
    E[Γ ++ Ctx.ofTypes ts] ⊨ ok := by
  induction k with
  | zero => exact hΓ
  | succ k ih =>
    have ⟨u, ha⟩ := ht (Fin.last k)
    refine .snoc (ih (ts := fun i => ts i.castSucc) fun i => ht i.castSucc) ⟨u, ?_⟩
    have h := ha.wkN (Δ := Ctx.ofTypes fun i : Fin k => ts i.castSucc)
    rw [Expr.wkN_sort] at h
    exact h

/--
Composing `σ` with any computable substitution into `Θ` gives a computable substitution
into `Γ`.
-/
structure ValidSubst (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Θ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) : Prop where
  comp : ∀ {p} {Ξ : Ctx ζ ℓ 0 p} {ρ : Subst ζ ℓ m p}, ComputableSubst E Θ Ξ ρ →
    ComputableSubst E Γ Ξ (σ.comp ρ)

theorem Valid.substitution (hw : ValidSubst E Γ Θ σ) (h : E[Γ] ⊨ a : A) :
    E[Θ] ⊨ a.subst σ : A.subst σ := by
  refine ⟨fun w => ?_⟩
  simpa using h.subst (hw.comp w)

namespace ValidSubst

theorem of_valid
    (h : ∀ i, E[Θ] ⊨ σ i : (Γ.get i).subst σ) :
    ValidSubst E Γ Θ σ := by
  refine ⟨fun w => ⟨w.target, fun i => ?_⟩⟩
  simpa using (h i).subst w

theorem lift (h : ValidSubst E Γ Θ σ) (A : Expr ζ ℓ n) :
    ValidSubst E (Γ.snoc A) (Θ.snoc (A.subst σ)) σ.lift := by
  constructor
  intro p Ξ ρ w
  rw [← Subst.extend_wk_comp ρ] at w ⊢
  have ⟨w₀, ha⟩ := w.of_snoc
  rw [Expr.subst_subst] at ha
  rw [Subst.lift_comp_extend]
  exact (h.comp w₀).snoc ha

theorem liftN (h : ValidSubst E Γ Θ σ) (Δ : Ctx ζ ℓ n (n + k)) :
    ValidSubst E (Γ ++ Δ) (Θ ++ Δ.substN σ k) (σ.liftN k) := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ A ih => exact ih.lift A

end ValidSubst

theorem ValidCtx.substN (hΔ : E[Γ ++ Δ] ⊨ ok) (hΘ : E[Θ] ⊨ ok)
    (hσ : ValidSubst E Γ Θ σ) : E[Θ ++ Δ.substN σ k] ⊨ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact hΘ
  | snoc k Δ A ih =>
    have .snoc hΔ ⟨u, ha⟩ := hΔ
    exact .snoc (ih hΔ) ⟨u, ha.substitution (hσ.liftN Δ)⟩

end Telescope

end Metalean.Normalisation
