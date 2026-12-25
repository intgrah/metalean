/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Model.Block
public import Metalean.Normalisation.Readback

import Metalean.Meta.Judgement

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n}

section Validity

variable {p : Nat} {Δ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p}
  {a b A B C : Expr ζ ℓ n} {u v : Level ℓ} {P : Expr ζ ℓ n → Prop}
  {σ : Subst ζ ℓ n m}

theorem ReducibleAt.eq_computable {k : Nat} (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok)
    (hr : ReducibleAt E k (Normalisation.lowerUniverses E k) Γ u A P) : Computable E Γ A = P := by
  ext a
  refine ⟨fun ⟨ht, ha⟩ => ?_, fun ha => ⟨hr.reducible, ha⟩⟩
  have ⟨_, hn⟩ := hr.normalises
  rw [hr.transport hE hΓ (.ofDefEq hn.typed) ht]
  exact ha

namespace Computable

theorem reify (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) : E[Γ] ⊩ a : A →
    ∃ x : Nf E ℓ n, E[Γ] ⊢ a ⇓ x : A
  | ⟨ht, ha⟩ => ht.reify hE hΓ ha

theorem typed : E[Γ] ⊩ a : A → E[Γ] ⊢ a : A
  | ⟨hr, ha⟩ => hr.typed ha

theorem map (hσ : Embedding E Γ Δ σ) : E[Γ] ⊩ a : A → E[Δ] ⊩ a.subst σ : A.subst σ
  | ⟨hr, ha⟩ =>
    have ⟨_, ht, hm⟩ := Reducible.map hσ hr
    ⟨ht, hm ha⟩

theorem «universe» (hr : E[Γ] ⊩ A : .sort u ∣ P) :
    E[Γ] ⊩ A : .sort u := by
  have ⟨_, ht⟩ := hr.normalises
  exact ⟨Reducible.sort E Γ u, ht.typed, P, hr⟩

variable (hE : E ⊢ ok)
include hE

theorem sort_inv (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ A : .sort u) :
    ∃ P, E[Γ] ⊩ A : .sort u ∣ P := by
  rw [(Reducible.sort E Γ u).eq_computable hE hΓ] at h
  exact h.rel

theorem reducible (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ A : .sort u) :
    E[Γ] ⊩ A : .sort u ∣ Computable E Γ A := by
  have ⟨_, hr⟩ := h.sort_inv hE hΓ
  rw [hr.eq_computable hE hΓ]
  exact hr

theorem conv (hΓ : E[Γ] ⊢ ok) (h : E[Γ] ⊩ a : A)
    (hb : E[Γ] ⊩ B : .sort v) (he : E[Γ] ⊢ a : B) : E[Γ] ⊩ a : B := by
  have ht := Defeq.uniqTy hE hΓ h.typed he
  have ⟨hr, ha⟩ := h
  rw [hr.transport hE hΓ ht (hb.reducible hE hΓ)] at ha
  exact ha

theorem last (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ A : .sort u) :
    E[Γ.snoc A] ⊩ .var (Fin.last n) : A.wk := by
  let hw := Embedding.wk hΓ ⟨u, ht.typed⟩
  have hd := (ht.map hw).reducible hE hw.target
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

@[inherit_doc] scoped notation:65 E "[" Δ "]" " ⊩ " σ:66 " ⊣ " Γ:51 => ComputableSubst E Γ Δ σ

namespace ComputableSubst

theorem typed (h : E[Δ] ⊩ σ ⊣ Γ) : E[Δ] ⊢ σ ⊣ Γ :=
  fun i => (h.var i).typed

theorem map {ρ : Subst ζ ℓ m p} (hρ : Embedding E Δ Θ ρ)
    (h : E[Δ] ⊩ σ ⊣ Γ) : E[Θ] ⊩ σ.comp ρ ⊣ Γ := by
  refine ⟨hρ.target, fun i => ?_⟩
  simpa using (h.var i).map hρ

theorem snoc {a : Expr ζ ℓ m} (h : E[Δ] ⊩ σ ⊣ Γ)
    (ha : E[Δ] ⊩ a : A.subst σ) : E[Δ] ⊩ σ.extend a ⊣ Γ.snoc A := by
  refine ⟨h.target, fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => simpa [Expr.wk_subst_extend] using ha
  | cast i => simpa [Expr.wk_subst_extend] using h.var i

theorem lift (hE : E ⊢ ok) (w : E[Δ] ⊩ σ ⊣ Γ) (ha : E[Δ] ⊩ A.subst σ : .sort u) :
    E[Δ.snoc (A.subst σ)] ⊩ σ.lift ⊣ Γ.snoc A := by
  let hw := Embedding.wk w.target ⟨u, ha.typed⟩
  have hl := Computable.last hE w.target ha
  rw [← Expr.subst_wk, Expr.subst_subst] at hl
  simpa using (w.map hw).snoc (A := A) hl

theorem of_snoc {a : Expr ζ ℓ m}
    (w : E[Δ] ⊩ σ.extend a ⊣ Γ.snoc A) :
    E[Δ] ⊩ σ ⊣ Γ ∧ E[Δ] ⊩ a : A.subst σ :=
  ⟨⟨w.target, fun i => by simpa [Expr.wk_subst_extend] using w.var i.castSucc⟩,
    by simpa [Expr.wk_subst_extend] using w.var (Fin.last n)⟩

end ComputableSubst

/--
`E[Γ] ⊨ a : A` means that every computable substitution `σ` makes `a[σ]` computable
at `A[σ]`.
-/
structure Valid (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a A : Expr ζ ℓ n) : Prop where
  subst : ∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, E[Δ] ⊩ σ ⊣ Γ →
    E[Δ] ⊩ a.subst σ : A.subst σ

@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨ " a:66 " : " A:lead => Valid E Γ a A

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

theorem conv (hE : E ⊢ ok) (h : E[Γ] ⊨ a : A) (ht : E[Γ] ⊨ B : .sort u) (he : E[Γ] ⊢ a : B) :
    E[Γ] ⊨ a : B :=
  ⟨fun w => (h.subst w).conv hE w.target (ht.subst w) (he.substitution w.typed)⟩

end Valid

@[inherit_doc] scoped notation:65 E "[" Γ "]" " ⊨ " "ok" => Interpretation.Context (Valid E) Γ

theorem ValidCtx.identity (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok) : E[Γ] ⊩ Subst.id ⊣ Γ := by
  induction hΓ with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | snoc _ ha ih =>
    have ⟨_, ha⟩ := ha
    simpa using ih.lift hE (ha.subst ih)

theorem Valid.typed (hE : E ⊢ ok) (hΓ : E[Γ] ⊨ ok) (h : E[Γ] ⊨ a : A) : E[Γ] ⊢ a : A := by
  simpa using (h.subst (ValidCtx.identity hE hΓ)).typed

theorem ValidCtx.relatedOfTypes (hΓ : E[Γ] ⊨ ok) (hΔ : E[Δ] ⊢ ok)
    (h : ∀ i {u}, E[Δ] ⊩ (Γ.get i).subst σ : .sort u → E[Δ] ⊩ σ i : (Γ.get i).subst σ) :
    E[Δ] ⊩ σ ⊣ Γ := by
  induction hΓ with
  | nil => exact ⟨hΔ, fun i => i.elim0⟩
  | @snoc n Γ A _ ht ih =>
    have ⟨_, ht⟩ := ht
    have w := ih (σ := Subst.wk.comp σ) fun i {_} hi => by
      simpa [Expr.wk_subst] using h i.castSucc (by simpa [Expr.wk_subst] using hi)
    have ha := h (Fin.last n) (by simpa [Expr.wk_subst] using ht.subst w)
    rw [Ctx.get_last, Expr.wk_subst] at ha
    simpa using w.snoc (A := A) ha

variable (hE : E ⊢ ok)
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
    (fun hσ => (hd.map hσ).reducible hE hσ.target)
    (fun hσ a ha => (hc hσ a ha).reducible hE hσ.target))

theorem Valid.forallE {B : Expr ζ ℓ (n + 1)}
    (hd : E[Γ] ⊨ A : .sort u) (hc : E[Γ.snoc A] ⊨ B : .sort v) :
    E[Γ] ⊨ .forallE A B : .sort (.imax u v) := by
  refine ⟨fun w => .forallE hE w.target (hd.subst w) ?_⟩
  intro l Θ ρ hρ a ha
  rw [Expr.subst_subst] at ha
  simpa using hc.subst ((w.map hρ).snoc ha)

theorem Computable.of_proof (hΓ : E[Γ] ⊢ ok) (ht : E[Γ] ⊩ A : .prop)
    (he : E[Γ] ⊢ a : A) : E[Γ] ⊩ a : A := by
  have ⟨_, hp⟩ := (ht.reducible hE hΓ).normalises
  exact ⟨Reducible.proof hp, he, trivial⟩

theorem Computable.pi_inv {B : Expr ζ ℓ (n + 1)} (hΓ : E[Γ] ⊢ ok)
    (hu : u ≠ .zero) (ht : E[Γ] ⊩ .forallE A B : .sort u) :
    (∃ u, E[Γ] ⊩ A : .sort u) ∧
    (∀ {m} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}, Embedding E Γ Δ σ →
      ∀ a, E[Δ] ⊩ a : A.subst σ → ∃ v, v ≠ .zero ∧ E[Δ] ⊩ B.subst (σ.extend a) : .sort v) ∧
    Computable E Γ (.forallE A B) = TypedTerms E Γ (.forallE A B)
      (FunctionTerms (E := E) (Γ := Γ) (fun {_ Δ σ} _ => Computable E Δ (A.subst σ))
        (fun {_ Δ σ} _ a => Computable E Δ (B.subst (σ.extend a)))) := by
  have hr := ht.reducible hE hΓ
  generalize Computable E Γ (.forallE A B) = R at hr ⊢
  cases hr with
  | proof => exact (hu rfl).elim
  | neutral et ct =>
    obtain ⟨_, _, _, _, _, _, he⟩ := forallE_inv (et.normal_type ct)
    cases he
  | sort _ et | quot et | ind et => cases et.unique (.refl .pi et.defeq.left)
  | pi et _ hw hd hc =>
    cases et.unique (.refl .pi et.defeq.left)
    refine ⟨⟨_, by simpa using Computable.universe (hd (.id hΓ)).reducible⟩, ?_, ?_⟩
    · intro m Δ σ hσ a ha
      rw [(hd hσ).eq_computable hE hσ.target] at ha
      exact ⟨_, hw, .universe (hc hσ a ha).reducible⟩
    exact congrArg (TypedTerms E Γ (.forallE A B)) (FunctionTerms.congr
      (fun hσ => ((hd hσ).eq_computable hE hσ.target).symm)
      (fun hσ a ha _ => ((hc hσ a ha).eq_computable hE hσ.target).symm))

theorem Computable.app_nonzero {B : Expr ζ ℓ (n + 1)}
    (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero) (ht : E[Γ] ⊩ .forallE A B : .sort u)
    (ha : E[Γ] ⊩ a : A) :
    (∃ v, v ≠ .zero ∧ E[Γ] ⊩ B.inst a : .sort v) ∧
    ∀ {f}, E[Γ] ⊩ f : .forallE A B → E[Γ] ⊩ .app f a : B.inst a := by
  have ⟨_, hc, he⟩ := ht.pi_inv hE hΓ hu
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
  exact (hπ.app_nonzero hE hΓ ((Level.imax_eq_zero_iff u v).not.mpr hz) ha).2 hf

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

end Validity

section Expansion

variable {k : Nat} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a a' b A A' B : Expr ζ ℓ n} {u v : Level ℓ}

theorem Computable.expand (hs : E[Γ] ⊢ a ↝ a')
    (he : E[Γ] ⊢ a ≡ a' : A) :
    E[Γ] ⊩ a' : A → E[Γ] ⊩ a : A
  | ⟨ht, ha⟩ => ⟨ht, ReducibleAt.expand ht hs he ha⟩

theorem Computable.expandHeads {T : Expr ζ ℓ n}
    (hE : E ⊢ ok) (hΓ : E[Γ] ⊢ ok) (f : Expr ζ ℓ n → Expr ζ ℓ n)
    (hs : E[Γ] ⊢ a ↠ b) (ha : E[Γ] ⊢ a : T)
    (hc : ∀ {d e}, E[Γ] ⊢ d ↝ e → E[Γ] ⊢ d ≡ e : T → E[Γ] ⊢ e ≡ b : T →
      E[Γ] ⊢ f d ↝ f e ∧ E[Γ] ⊢ f d ≡ f e : A)
    (h : E[Γ] ⊩ f b : A) : E[Γ] ⊩ f a : A := by
  induction hs with
  | refl => exact h
  | step hs he hr ih =>
    have he := he.retype hE hΓ ha
    have ⟨hs, hd⟩ := hc hs he (hr.typed hE hΓ he.right).defeq
    exact (ih he.right hc h).expand hs hd

variable (hE : E ⊢ ok)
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
  have ⟨hc, hb⟩ := he hw (.var (Fin.last n))
    (by simpa [Expr.subst_wk] using Computable.last hE hΓ hd)
  simp only [Subst.extend_wk, Expr.subst_id] at hc hb
  have hl := Defeq.lamDF hd.typed hc.typed hc.typed hb.typed hb.typed
  by_cases hz : v = .zero
  · rw [(Level.imax_eq_zero_iff u v).mpr hz] at ht
    exact .of_proof hE hΓ ht hl
  rw [(ht.pi_inv hE hΓ ((Level.imax_eq_zero_iff u v).not.mpr hz)).2.2]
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
  simpa using show _ ∧ _ from ⟨hc.subst wa, he.subst wa⟩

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

variable {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {Θ : Ctx ζ ℓ 0 m}
  {u : Level ℓ} {σ : Subst ζ ℓ n m} {a A : Expr ζ ℓ n}

theorem Valid.wkN (h : E[Γ] ⊨ a : A) :
    E[Γ ++ Δ] ⊨ a.wkN k : A.wkN k := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ C ih => exact ih.wk C

section
variable (hE : E ⊢ ok)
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

theorem Computable.apps_nonzero {p : Nat} {Δ : Ctx ζ ℓ m (m + p)}
    {σ : Subst ζ ℓ m n} {xs : Fin p → Expr ζ ℓ n} {B : Expr ζ ℓ (m + p)}
    (hΓ : E[Γ] ⊢ ok) (hu : u ≠ .zero) (hr : E[Γ] ⊩ (Δ.pi B).subst σ : .sort u)
    (hxs : ∀ i, E[Γ] ⊩ xs i :
      (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))) :
    (∃ v, v ≠ .zero ∧ E[Γ] ⊩ B.subst (Fin.append σ xs) : .sort v) ∧
    ∀ {f}, E[Γ] ⊩ f : (Δ.pi B).subst σ →
      E[Γ] ⊩ f.apps xs : B.subst (Fin.append σ xs) := by
  induction Δ using Tele.addInduction with
  | nil => simp only [Ctx.pi, Nat.add_zero, Tele.foldr_nil, ne_eq, Fin.append_zero_right,
      Expr.apps_zero, imp_self, implies_true, and_true] at hr ⊢; exact ⟨_, hu, hr⟩
  | snoc p Δ A ih =>
    have ⟨⟨_, hv, hπ⟩, hf⟩ := ih (B := .forallE A B) (xs := fun i => xs i.castSucc)
      hr (fun i => by simpa using hxs i.castSucc)
    have hlast := hxs (Fin.last p)
    simp only [Fin.val_last, Ctx.proj_last] at hlast
    rw [Expr.subst] at hπ
    have ⟨ht, ha⟩ := hπ.app_nonzero hE hΓ hv hlast
    refine ⟨?_, fun h => ?_⟩
    · simpa! [Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using ht
    rw [Expr.apps_last]
    simpa! [Subst.extend, ← Fin.append_snoc, ← Fin.init_def] using ha (hf h)

theorem Computable.apps {xs : Fin k → Expr ζ ℓ m} {f : Expr ζ ℓ m} {C : Expr ζ ℓ (n + k)}
    (hΔ : E[Γ ++ Δ] ⊨ ok) (hc : E[Γ ++ Δ] ⊨ C : .sort u)
    (w : E[Θ] ⊩ Fin.append σ xs ⊣ (Γ ++ Δ))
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

theorem ComputableSubst.liftN (hE : E ⊢ ok) (w : E[Θ] ⊩ σ ⊣ Γ)
    (h : E[Γ ++ Δ] ⊨ ok) :
    E[Θ ++ Δ.substN σ k] ⊩ σ.liftN k ⊣ (Γ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact w
  | snoc k Δ A ih =>
    have .snoc h ⟨_, ha⟩ := h
    exact (ih h).lift hE (ha.subst (ih h))

theorem ComputableSubst.extendFamily {xs : Fin k → Expr ζ ℓ m}
    (w : E[Θ] ⊩ σ ⊣ Γ)
    (hx : ∀ i, E[Θ] ⊩ xs i :
      (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le))) :
    E[Θ] ⊩ Fin.append σ xs ⊣ (Γ ++ Δ) := by
  refine ⟨w.target, fun i => ?_⟩
  cases i using Fin.addCases with
  | left i => simpa using w.var i
  | right i => simpa [Ctx.get_subst_append_right] using hx i

theorem ComputableSubst.of_append {xs : Fin k → Expr ζ ℓ m}
    (w : E[Θ] ⊩ Fin.append σ xs ⊣ (Γ ++ Δ)) :
    E[Θ] ⊩ σ ⊣ Γ :=
  ⟨w.target, fun i => by simpa using w.var (i.castAdd k)⟩

theorem ComputableSubst.entry {xs : Fin k → Expr ζ ℓ m}
    (w : E[Θ] ⊩ Fin.append σ xs ⊣ (Γ ++ Δ)) (i : Fin k) :
    E[Θ] ⊩ xs i :
      (Δ.proj i).subst (Fin.append σ fun j => xs (j.castLE i.isLt.le)) := by
  simpa [Ctx.get_subst_append_right] using w.var (i.natAdd n)

theorem ComputableSubst.snocFamily {l : Nat} {Ω : Ctx ζ ℓ 0 l} {τ : Subst ζ ℓ m l}
    {xs : Fin k → Expr ζ ℓ m} {A : Expr ζ ℓ (n + k)} {a : Expr ζ ℓ l}
    (w : E[Θ] ⊩ Fin.append σ xs ⊣ (Γ ++ Δ))
    (hτ : Embedding E Θ Ω τ) (ha : E[Ω] ⊩ a : (A.subst (Fin.append σ xs)).subst τ) :
    let ρ := Fin.append (σ.comp τ) (Fin.snoc (fun i => (xs i).subst τ) a)
    E[Ω] ⊩ ρ ⊣ (Γ ++ Δ.snoc A) := by
  dsimp only
  rw [Expr.subst_subst] at ha
  have wa := (w.map hτ).snoc (A := A) ha
  rw [Subst.append_comp] at wa
  simpa [Fin.append_snoc, Subst.extend] using wa

theorem Computable.of_appsData {p : Nat} {f : Expr ζ ℓ n} {Ξ : Ctx ζ ℓ m (m + p)}
    {ρ : Subst ζ ℓ m n} {B : Expr ζ ℓ (m + p)}
    (hE : E ⊢ ok) (wf : E[Γ] ⊩ ρ ⊣ Θ) (hu : u ≠ .zero)
    (hr : E[Γ] ⊩ (Ξ.pi B).subst ρ : .sort u)
    (hf : E[Γ] ⊢ f : (Ξ.pi B).subst ρ)
    (hn : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ {q} {Ξ' : Ctx ζ ℓ m (m + q)}, Tele.Initial Ξ' Ξ →
      ∀ xs, E[Δ] ⊩ Fin.append (ρ.comp σ) xs ⊣ (Θ ++ Ξ') →
      ∃ t, E[Δ] ⊢ (f.subst σ).apps xs ↠ t)
    (he : ∀ {j} {Δ : Ctx ζ ℓ 0 j} {σ : Subst ζ ℓ n j}, Embedding E Γ Δ σ →
      ∀ xs, E[Δ] ⊩ Fin.append (ρ.comp σ) xs ⊣ (Θ ++ Ξ) →
      let C := B.subst (Fin.append (ρ.comp σ) xs)
      let g := (f.subst σ).apps xs
      ∀ {v}, v ≠ .zero → E[Δ] ⊩ C : .sort v → E[Δ] ⊢ g : C → E[Δ] ⊩ g : C) :
    E[Γ] ⊩ f : (Ξ.pi B).subst ρ := by
  induction Ξ using Tele.addInduction with
  | nil =>
    have h := he (.id wf.target) Fin.elim0 (by simpa using wf) hu
    simp only [Nat.add_zero, Subst.comp_id, Fin.append_zero_right, Expr.subst_id,
      Expr.apps_zero] at h
    exact h hr hf
  | snoc p Ξ A ih =>
    refine ih (B := .forallE A B) hr hf (fun {_ _ _} hσ {_ _} h => hn hσ (.snoc h)) ?_
    intro j Δ σ hσ xs w C g v hv hπ hg
    simp only [C, Expr.subst] at hg hπ ⊢
    have ⟨_, hb, heq⟩ := hπ.pi_inv hE hσ.target hv
    rw [heq]
    refine ⟨hg, hn hσ (.snoc .refl) xs w, ?_⟩
    intro l Ω τ hτ a ha
    let ys := Subst.comp xs τ
    have ⟨_, hz, ht⟩ := hb hτ a ha
    have happ := (hg.substitution hτ.typed).app ha.typed
    have h := he (hσ.comp hτ) (Fin.snoc ys a) (by
      rw [← Subst.comp_assoc]
      exact w.snocFamily hτ ha) hz
    simp only [Expr.subst_subst, Subst.lift_comp_extend, Subst.append_comp] at ht ⊢
    simp only [Fin.append_snoc, Nat.add_eq, Expr.apps_last, Fin.snoc_castSucc, Subst.comp,
      Fin.snoc_last, Subst.extend, Subst.comp_assoc, Expr.subst_apps, Expr.subst_subst,
      Subst.lift_comp, Subst.append_comp, Expr.inst_subst_lift, ys, g] at h ht happ ⊢
    exact h ht happ

theorem Computable.lamTele {B e : Expr ζ ℓ (m + k)}
    (hE : E ⊢ ok) (hΔ : E[Γ ++ Δ] ⊨ ok) (w : E[Θ] ⊩ σ ⊣ Γ)
    (he : ∀ {l} {Ω : Ctx ζ ℓ 0 l} {τ : Subst ζ ℓ m l}, Embedding E Θ Ω τ →
      ∀ xs, E[Ω] ⊩ Fin.append (σ.comp τ) xs ⊣ (Γ ++ Δ) →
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

theorem Valid.applyBound {C : Expr ζ ℓ (n + k)} (hE : E ⊢ ok)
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
  comp : ∀ {p} {Ξ : Ctx ζ ℓ 0 p} {ρ : Subst ζ ℓ m p}, E[Ξ] ⊩ ρ ⊣ Θ →
    E[Ξ] ⊩ σ.comp ρ ⊣ Γ

@[inherit_doc] scoped notation:65 E "[" Δ "]" " ⊨ " σ:66 " ⊣ " Γ:51 => ValidSubst E Γ Δ σ

theorem Valid.substitution (hw : E[Θ] ⊨ σ ⊣ Γ) (h : E[Γ] ⊨ a : A) :
    E[Θ] ⊨ a.subst σ : A.subst σ := by
  refine ⟨fun w => ?_⟩
  simpa using h.subst (hw.comp w)

namespace ValidSubst

theorem of_valid
    (h : ∀ i, E[Θ] ⊨ σ i : (Γ.get i).subst σ) :
    E[Θ] ⊨ σ ⊣ Γ := by
  refine ⟨fun w => ⟨w.target, fun i => ?_⟩⟩
  simpa using (h i).subst w

theorem lift (h : E[Θ] ⊨ σ ⊣ Γ) (A : Expr ζ ℓ n) :
    E[Θ.snoc (A.subst σ)] ⊨ σ.lift ⊣ Γ.snoc A := by
  constructor
  intro p Ξ ρ w
  rw [← Subst.extend_wk_comp ρ] at w ⊢
  have ⟨w₀, ha⟩ := w.of_snoc
  rw [Expr.subst_subst] at ha
  rw [Subst.lift_comp_extend]
  exact (h.comp w₀).snoc ha

theorem liftN (h : E[Θ] ⊨ σ ⊣ Γ) (Δ : Ctx ζ ℓ n (n + k)) :
    E[Θ ++ Δ.substN σ k] ⊨ σ.liftN k ⊣ (Γ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact h
  | snoc k Δ A ih => exact ih.lift A

end ValidSubst

theorem ValidCtx.substN (hΔ : E[Γ ++ Δ] ⊨ ok) (hΘ : E[Θ] ⊨ ok)
    (hσ : E[Θ] ⊨ σ ⊣ Γ) : E[Θ ++ Δ.substN σ k] ⊨ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact hΘ
  | snoc k Δ A ih =>
    have .snoc hΔ ⟨u, ha⟩ := hΔ
    exact .snoc (ih hΔ) ⟨u, ha.substitution (hσ.liftN Δ)⟩

end Telescope

end Metalean.Normalisation
