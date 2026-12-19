/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Choice
public import Metalean.SubjectReduction
public import Metalean.Typing.Inversion
public import Metalean.Typing.Env
public import Metalean.Injectivity.Inversion

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

def SubstRel (E : Env ζ) {n m : Nat} (Δ : Ctx ζ ℓ 0 m) (σ₁ σ₂ : Subst ζ ℓ n m) : Prop :=
  ∀ v, σ₁ v = σ₂ v ∨ ∃ T, E[Δ] ⊢ σ₁ v ≡ σ₂ v : T

theorem SubstRel.lift {n m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ n m}
    (A : Expr ζ ℓ m) :
    SubstRel E Δ σ₁ σ₂ →
    SubstRel E (Δ.snoc A) σ₁.lift σ₂.lift := by
  intro h v
  by_cases hv : v.val < n
  · obtain ⟨w, rfl⟩ : ∃ w : Var n, v = w.castSucc := ⟨⟨v.val, hv⟩, rfl⟩
    rw [Subst.lift_castSucc, Subst.lift_castSucc]
    rcases h w with heq | ⟨T, hT⟩
    · exact .inl (by rw [heq])
    · exact .inr ⟨_, hT.wk A⟩
  · obtain rfl : v = Fin.last n := Fin.ext (by simp; omega)
    exact .inl (by rw [Subst.lift_last, Subst.lift_last])

theorem SubstRel.extend {n m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ n m}
    {v₁ v₂ T : Expr ζ ℓ m} :
    SubstRel E Δ σ₁ σ₂ →
    E[Δ] ⊢ v₁ ≡ v₂ : T →
    SubstRel E Δ (σ₁.extend v₁) (σ₂.extend v₂) := by
  intro h hv v
  by_cases hlt : v.val < n
  · obtain ⟨w, rfl⟩ : ∃ w : Var n, v = w.castSucc := ⟨⟨v.val, hlt⟩, rfl⟩
    rw [Subst.extend_castSucc, Subst.extend_castSucc]
    exact h w
  · obtain rfl : v = Fin.last n := Fin.ext (by simp; omega)
    rw [Subst.extend_last, Subst.extend_last]
    exact .inr ⟨_, hv⟩

section

variable {n : Nat} {Γ : Ctx ζ ℓ 0 n}

def EqWhenTyped (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a b : Expr ζ ℓ n) : Prop :=
  ∀ ⦃t₁ t₂⦄, E[Γ] ⊢ a : t₁ → E[Γ] ⊢ b : t₂ → E[Γ] ⊢ a ≡ b : t₁

namespace EqWhenTyped

theorem extend {a₁ a₂ b₁ b₂ t₁ t₂ : Expr ζ ℓ n} :
    EqWhenTyped E Γ a₂ b₂ →
    E[Γ] ⊢ a₁ ≡ a₂ : t₁ →
    E[Γ] ⊢ b₁ ≡ b₂ : t₂ →
    E[Γ] ⊢ a₁ ≡ b₂ : t₁ :=
  fun h ha hb => ha.trans (h ha.right hb.right)

variable (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
include hE hΓ

theorem app {f₁ f₂ a₁ a₂ : Expr ζ ℓ n} :
    EqWhenTyped E Γ f₁ f₂ →
    EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.app f₁ a₁) (.app f₂ a₂) := by
  intro hf ha _ _ he₁ he₂
  have ⟨_, _, hf₁, ha₁, hty⟩ := he₁.app_inv
  have ⟨_, _, hf₂, ha₂, _⟩ := he₂.app_inv
  have hfg := hf hf₁ hf₂
  have ⟨hdom, _⟩ := TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hfg.right hf₂)
  exact hty.symm.conv (hfg.app (ha ha₁ (hdom.symm.conv ha₂)))

section

variable {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
  {as₁ as₂ : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem ind :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ i, E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢ ok →
      EqWhenTyped E (Γ ++ (E.get η).block.inputTele ls ps₁ i) (as₁ i) (as₂ i)) →
    (∀ i, EqWhenTyped E Γ (is₁ i) (is₂ i)) →
    EqWhenTyped E Γ (.ind η s ls ps₁ as₁ is₁) (.ind η s ls ps₂ as₂ is₂) := by
  intro hp ha hi _ _ h₁ h₂
  let a₁ : IndArgs ζ ℓ n ι := ⟨η, ls, ps₁, as₁⟩
  let a₂ : IndArgs ζ ℓ n ι := ⟨η, ls, ps₂, as₂⟩
  have ⟨hp₁, ha₁, hi₁⟩ := Defeq.ind_typed (a := a₁) hE hΓ h₁
  have ⟨hp₂, ha₂, hi₂⟩ := Defeq.ind_typed (a := a₂) hE hΓ h₂
  have hp' p := hp p (hp₁ p) (hp₂ p)
  have hB := (hE.entryWF η).block
  have hσ i := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp')
  have ha' i := ha i ((hB.inputTele i hp₁).appendCtxWF hΓ) (ha₁ i)
    (by simpa using (ha₂ i).substitution (hσ i).1)
  exact Defeq.retype hE hΓ (Defeq.indDF (a₁ := a₁) (a₂ := a₂) rfl rfl hp' ha'
    fun i => hi i (hi₁ i) (hi₂ i)) h₁

theorem ctor {c : Fin (ι.nctors s)}
    {fs₁ fs₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {rs₁ rs₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ i, E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢ ok →
      EqWhenTyped E (Γ ++ (E.get η).block.inputTele ls ps₁ i) (as₁ i) (as₂ i)) →
    (∀ f ⦃t⦄, E[Γ] ⊢ fs₁ f : t → E[Γ] ⊢ fs₂ f : t → E[Γ] ⊢ fs₁ f ≡ fs₂ f : t) →
    (∀ j ⦃t⦄, E[Γ] ⊢ rs₁ j : t → E[Γ] ⊢ rs₂ j : t → E[Γ] ⊢ rs₁ j ≡ rs₂ j : t) →
    EqWhenTyped E Γ (.ctor η s c ls ps₁ as₁ fs₁ rs₁) (.ctor η s c ls ps₂ as₂ fs₂ rs₂) := by
  intro hp ha hf hr _ _ h₁ h₂
  let a₁ : IndArgs ζ ℓ n ι := ⟨η, ls, ps₁, as₁⟩
  let a₂ : IndArgs ζ ℓ n ι := ⟨η, ls, ps₂, as₂⟩
  have ⟨hp₁, ha₁, hf₁, hr₁⟩ := Defeq.ctor_typed (a := a₁) hE hΓ h₁
  have ⟨hp₂, ha₂, hf₂, hr₂⟩ := Defeq.ctor_typed (a := a₂) hE hΓ h₂
  have hp' p := hp p (hp₁ p) (hp₂ p)
  have hB := (hE.entryWF η).block
  have hσ i := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp')
  have ha' i := ha i ((hB.inputTele i hp₁).appendCtxWF hΓ) (ha₁ i)
    (by simpa using (ha₂ i).substitution (hσ i).1)
  have hf' (f : Fin (ι.ctors s c).nfields) :
      E[Γ] ⊢ fs₁ f ≡ fs₂ f : ((E.get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fs₁ f := by
    induction f using Fin.strong_induction_on with
    | h f ih =>
      have ht := (hB.ctors s c).ordinaryFieldExpr_congr hB.params f hp' ih
      exact hf f (hf₁ f) (.defeqDF ht.symm (hf₂ f))
  have hr' (j : Fin (ι.ctors s c).nrecFields) :
      E[Γ] ⊢ rs₁ j ≡ rs₂ j : ((E.get η).block.ctors s c).recursiveFieldExpr a₁ fs₁ j := by
    have ht := (hB.ctors s c).recursiveFieldExpr_congr (a₁ := a₁) (a₂ := a₂) hE (.id hΓ) j
      rfl rfl hp' ha' hf'
    exact hr j (hr₁ j) (.defeqDF ht.symm (hr₂ j))
  exact Defeq.retype hE hΓ (Defeq.ctor_congr (a₁ := a₁) (a₂ := a₂)
    hE (.id hΓ) rfl rfl hp' ha' hf' hr') h₁

theorem recr {l : Level ℓ} {vs : Fin ι.nnestables → Level ℓ}
    {preds₁ preds₂ secs₁ secs₂ : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i + 1)}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
    {qs₁ qs₂ : (t : Fin ι.nsorts) → (c : Fin (ι.nctors t)) → (j : Fin (ι.ctors t c).nrecFields) →
      FieldElim ζ ℓ (n + (ι.ctors t c).nfields) (ι.fields t c j)}
    {maj₁ maj₂ : Expr ζ ℓ n} {m k : Nat} {q : FChoices}
    {xs₁ xs₂ : Fin m → Expr ζ ℓ n} {ys₁ ys₂ : Fin k → Expr ζ ℓ n}
    (hq₁ : FChoices.Denotes l (Array.ofFn xs₁) (Array.ofFn ys₁) q ms₁ mins₁ qs₁)
    (hq₂ : FChoices.Denotes l (Array.ofFn xs₂) (Array.ofFn ys₂) q ms₂ mins₂ qs₂) :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ i, E[Γ ++ (E.get η).block.inputTele ls ps₁ i] ⊢ ok →
      EqWhenTyped E (Γ ++ (E.get η).block.inputTele ls ps₁ i) (as₁ i) (as₂ i)) →
    (∀ i, E[(Γ ++ (E.get η).block.inputTele ls ps₁ i).snoc (as₁ i)] ⊢ ok →
      EqWhenTyped E ((Γ ++ (E.get η).block.inputTele ls ps₁ i).snoc (as₁ i)) (preds₁ i) (preds₂ i)) →
    (∀ i, E[(Γ ++ (E.get η).block.inputTele ls ps₁ i).snoc (as₁ i)] ⊢ ok →
      EqWhenTyped E ((Γ ++ (E.get η).block.inputTele ls ps₁ i).snoc (as₁ i)) (secs₁ i) (secs₂ i)) →
    (∀ i, EqWhenTyped E Γ (xs₁ i) (xs₂ i)) →
    (∀ i, EqWhenTyped E Γ (ys₁ i) (ys₂ i)) →
    (∀ i, EqWhenTyped E Γ (is₁ i) (is₂ i)) →
    EqWhenTyped E Γ maj₁ maj₂ →
    EqWhenTyped E Γ (.recr η s ls ps₁ as₁ vs preds₁ secs₁ ⟨l, ms₁, mins₁, qs₁⟩ is₁ maj₁)
      (.recr η s ls ps₂ as₂ vs preds₂ secs₂ ⟨l, ms₂, mins₂, qs₂⟩ is₂ maj₂) := by
  intro hp ha hP hh hx hy hi hmaj _ _ h₁ h₂
  let F₁ : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps₁, as₁⟩, vs, preds₁, secs₁, l, ms₁, mins₁, qs₁⟩
  let F₂ : Eliminator ζ ℓ n ι := ⟨⟨η, ls, ps₂, as₂⟩, vs, preds₂, secs₂, l, ms₂, mins₂, qs₂⟩
  have ⟨hp₁, ha₁, hP₁, hh₁, hr, hm₁, hc₁, hq₁', hi₁, hj₁⟩ := Defeq.recr_typed (F := F₁) hE hΓ h₁
  have ⟨hp₂, ha₂, hP₂, hh₂, _, hm₂, hc₂, hq₂', hi₂, hj₂⟩ := Defeq.recr_typed (F := F₂) hE hΓ h₂
  have hp' p := hp p (hp₁ p) (hp₂ p)
  have hB := (hE.entryWF η).block
  have hσ i := hB.inputTele_congr i (.id hΓ) (Inductive.paramSubstEq hp')
  have hΔ i := (hB.inputTele i hp₁).appendCtxWF hΓ
  have ha' i := ha i (hΔ i) (ha₁ i) (by simpa using (ha₂ i).substitution (hσ i).1)
  have hτ i := ((hσ i).1.snoc_congr_id (hσ i).2 (ha' i)).1
  have hΞ i := (hΔ i).snoc ⟨_, ha₁ i⟩
  have hP' i := hP i (hΞ i) (hP₁ i) (by simpa using (hP₂ i).substitution (hτ i))
  have hh' i := hh i (hΞ i) (hh₁ i) (by simpa using (hh₂ i).substitution (hτ i))
  have hq := FChoices.Denotes.congr (F₁ := F₁) (F₂ := F₂)
    hE hΓ rfl rfl hq₁ hq₂ hx hy hp₁ hp₂ hq₁' hq₂'
  have .intro hms₁ hmins₁ _ _ := hq₁
  have .intro hms₂ hmins₂ _ _ := hq₂
  have hm t := eq_of_lookup (hms₁ t) (hms₂ t) hx (hm₁ t) (hm₂ t)
  have hc t c := eq_of_lookup (hmins₁ t c) (hmins₂ t c) hy (hc₁ t c) (hc₂ t c)
  exact Defeq.retype hE hΓ (Defeq.recr (F₁ := F₁) (F₂ := F₂)
    rfl rfl hp' ha' rfl hP' hh' rfl hr hm hc hq (fun i => hi i (hi₁ i) (hi₂ i)) (hmaj hj₁ hj₂)) h₁

end

variable {η : Head ζ .quot} {l l₁ l₂ : Level ℓ}
  {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ ℓ n}

theorem quot :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ →
    EqWhenTyped E Γ (.quot η l α₁ r₁) (.quot η l α₂ r₂) := by
  intro hα hr _ _ he₁ he₂
  have ⟨hα₁, hr₁⟩ := he₁.quot_formation_inv
  have ⟨hα₂, hr₂⟩ := he₂.quot_formation_inv
  exact Defeq.retype hE hΓ (.quotDF (hα hα₁ hα₂) (hr hr₁ hr₂)) he₁

theorem quotMk :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ → EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.quotMk η l α₁ r₁ a₁) (.quotMk η l α₂ r₂ a₂) := by
  intro hα hr ha _ _ he₁ he₂
  have .quotMk _ hα₁ hr₁ ha₁ := he₁.generation
  have .quotMk _ hα₂ hr₂ ha₂ := he₂.generation
  have h := Defeq.quotMkDF (η := η) hα₁ hr₁ ha₁
  exact Defeq.retype hE hΓ (h.symm.trans (.quotMkDF (hα.extend hα₁ hα₂)
    (hr.extend hr₁ hr₂) (ha.extend ha₁ ha₂))) he₁

theorem quotLift :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ → EqWhenTyped E Γ β₁ β₂ →
    EqWhenTyped E Γ f₁ f₂ → EqWhenTyped E Γ h₁ h₂ → EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁)
      (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) := by
  intro hα hr hβ hf hh ha _ _ he₁ he₂
  have .quotLift _ hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁ := he₁.generation
  have .quotLift _ hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ := he₂.generation
  have h := Defeq.quotLiftDF (η := η) hα₁ hr₁ hβ₁ hf₁ hh₁ ha₁
  exact Defeq.retype hE hΓ (h.symm.trans (.quotLiftDF (hα.extend hα₁ hα₂)
    (hr.extend hr₁ hr₂) (hβ.extend hβ₁ hβ₂) (hf.extend hf₁ hf₂)
    (hh.extend hh₁ hh₂) (ha.extend ha₁ ha₂))) he₁

theorem quotInd :
    EqWhenTyped E Γ α₁ α₂ → EqWhenTyped E Γ r₁ r₂ → EqWhenTyped E Γ β₁ β₂ →
    EqWhenTyped E Γ f₁ f₂ → EqWhenTyped E Γ a₁ a₂ →
    EqWhenTyped E Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.quotInd η l α₂ r₂ β₂ f₂ a₂) := by
  intro hα hr hβ hf ha _ _ he₁ he₂
  have .quotInd _ hα₁ hr₁ hβ₁ hf₁ ha₁ hres := he₁.generation
  have .quotInd _ hα₂ hr₂ hβ₂ hf₂ ha₂ _ := he₂.generation
  have h := Defeq.quotIndDF (η := η) hα₁ hr₁ hβ₁ hf₁ ha₁ hres
  have hb := hβ.extend hβ₁ hβ₂
  have hx := ha.extend ha₁ ha₂
  have ⟨_, hmotive⟩ := hb.regular
  have ⟨⟨_, hquot⟩, ⟨_, hprop⟩⟩ := hmotive.forallE_inv
  exact Defeq.retype hE hΓ (h.symm.trans (.quotIndDF (hα.extend hα₁ hα₂)
    (hr.extend hr₁ hr₂) hb (hf.extend hf₁ hf₂) hx
    (.appDF hquot hprop hb hx (hprop.inst_congr hx)))) he₁

end EqWhenTyped

end

theorem FExpr.Denotes.coherent {k n : Nat} {fe : FExpr}
    {e₁ e₂ : Expr ζ ℓ n} :
    EnvWF E →
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    ∀ {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ n m} {t₁ t₂ : Expr ζ ℓ m},
    E[Δ] ⊢ ok →
    SubstRel E Δ σ₁ σ₂ →
    E[Δ] ⊢ e₁.subst σ₁ : t₁ →
    E[Δ] ⊢ e₂.subst σ₂ : t₂ →
    E[Δ] ⊢ e₁.subst σ₁ ≡ e₂.subst σ₂ : t₁ := by
  intro hE h₁ h₂ m Δ σ₁ σ₂ t₁ t₂ hΔ hσ he₁ he₂
  have hlift {n m r : Nat} {Δ : Ctx ζ ℓ 0 m} {σ₁ σ₂ : Subst ζ ℓ n m}
      (Θ : Ctx ζ ℓ m (m + r)) (hσ : SubstRel E Δ σ₁ σ₂) :
      SubstRel E (Δ ++ Θ) (σ₁.liftN r) (σ₂.liftN r) := by
    induction Θ using Tele.addInduction with
    | nil => exact hσ
    | snoc _ _ A ih => exact ih.lift A
  induction h₁ generalizing m Δ t₁ t₂ with
  | @bvar n k i j hi hj =>
    have @FExpr.Denotes.bvar _ _ _ _ _ i₂ _ hi₂ hj₂ := h₂
    obtain rfl : i = i₂ := by omega
    simp only [Expr.subst] at he₁ ⊢
    rcases hσ ⟨i, by omega⟩ with heq | ⟨_, hT⟩
    · rw [← heq]
      exact he₁
    · exact Defeq.retype hE hΔ hT he₁
  | @fvar n k i hi =>
    have .fvar hi₂ := h₂
    simp only [Expr.subst] at he₁ ⊢
    rcases hσ ⟨i, by omega⟩ with heq | ⟨_, hT⟩
    · rw [← heq]
      exact he₁
    · exact Defeq.retype hE hΔ hT he₁
  | @proj _ _ _ _ _ ι t c f a _ maj₁ hstruct hη hs hf _ ih =>
    cases h₂ with
    | @proj _ _ _ _ _ ι₂ t₂ c₂ f₂ a₂ _ maj₂ hstruct₂ hη₂ hs₂ hf₂ hm₂ =>
      have hι := Sig.inductive.inj (congrArg Sigma.fst (Option.some.inj (hη₂.symm.trans hη)))
      subst ι₂
      obtain rfl := Fin.ext (hs.trans hs₂.symm)
      simp only [Inductive.IsStructure.projTerm_subst] at he₁ he₂ ⊢
      exact Inductive.IsStructure.projTerm_congr_defeq (a₂ := a₂.subst σ₂)
        hstruct hstruct₂ (Sigs.lookup_head_eq hη hη₂)
        f f₂ (hf.trans hf₂.symm)
        hE hΔ he₁ he₂ fun ht₁ ht₂ => ih hm₂ hΔ hσ ht₁ ht₂
    | @projRecursive _ _ _ _ _ ι₂ t₂ c₂ j a₂ _ _ hstruct₂ hη₂ hs₂ hj₂ hm₂ =>
      have hι := Sig.inductive.inj (congrArg Sigma.fst (Option.some.inj (hη₂.symm.trans hη)))
      subst ι₂
      obtain rfl := Fin.ext (hs.trans hs₂.symm)
      obtain rfl := hstruct.ctor_unique c₂
      have hf' := f.isLt
      omega
  | @projRecursive _ _ _ _ _ ι t c j a _ maj₁ hstruct hη hs hj _ ih =>
    cases h₂ with
    | @proj _ _ _ _ _ ι₂ t₂ c₂ f a₂ _ _ hstruct₂ hη₂ hs₂ hf₂ hm₂ =>
      have hι := Sig.inductive.inj (congrArg Sigma.fst (Option.some.inj (hη₂.symm.trans hη)))
      subst ι₂
      obtain rfl := Fin.ext (hs.trans hs₂.symm)
      obtain rfl := hstruct.ctor_unique c₂
      have hf := f.isLt
      omega
    | @projRecursive _ _ _ _ _ ι₂ t₂ c₂ j₂ a₂ _ maj₂ hstruct₂ hη₂ hs₂ hj₂ hm₂ =>
      have hι := Sig.inductive.inj (congrArg Sigma.fst (Option.some.inj (hη₂.symm.trans hη)))
      subst ι₂
      obtain rfl := Fin.ext (hs.trans hs₂.symm)
      obtain rfl := hstruct.ctor_unique c₂
      have hj' : j.val = j₂.val := by omega
      simp only [Inductive.IsStructure.projRecursive_subst] at he₁ he₂ ⊢
      exact Inductive.IsStructure.projRecursive_congr_defeq (a₂ := a₂.subst σ₂)
        hstruct hstruct₂ (Sigs.lookup_head_eq hη hη₂)
        j j₂ hj'
        hE hΔ he₁ he₂ fun ht₁ ht₂ => ih hm₂ hΔ hσ ht₁ ht₂
  | ind _ _ _ _ hη hs hl _ _ _ _ ihps ihas ihis =>
    cases h₂ with
    | ind _ _ _ _ hη₂ hs₂ hl₂ hp₂ _ ha₂ hi₂ =>
      align_denotations
      apply EqWhenTyped.ind hE hΔ ?_ ?_ ?_ he₁ he₂
      · exact fun p _ _ ht₁ ht₂ => ihps p (hp₂ p) hΔ hσ ht₁ ht₂
      · exact fun i hw _ _ ht₁ ht₂ => ihas i (ha₂ i) hw (hlift _ hσ) ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ihis i (hi₂ i) hΔ hσ ht₁ ht₂
  | ctor _ _ _ _ _ hη hs hc hl _ _ _ _ _ ihps ihas ihfs ihrs =>
    cases h₂ with
    | ctor _ _ _ _ _ hη₂ hs₂ hc₂ hl₂ hp₂ _ ha₂ hf₂ hr₂ =>
      align_denotations
      apply EqWhenTyped.ctor hE hΔ ?_ ?_ ?_ ?_ he₁ he₂
      · exact fun p _ _ ht₁ ht₂ => ihps p (hp₂ p) hΔ hσ ht₁ ht₂
      · exact fun i hw _ _ ht₁ ht₂ => ihas i (ha₂ i) hw (hlift _ hσ) ht₁ ht₂
      · exact fun f _ ht₁ ht₂ => ihfs f (hf₂ f) hΔ hσ ht₁ ht₂
      · exact fun j _ ht₁ ht₂ => ihrs j (hr₂ j) hΔ hσ ht₁ ht₂
  | recr _ _ _ _ _ _ _ hη hs hl hu _ _ _ hv _ _ _ _ _ _ hq₁ _ _
      ihps ihas ihpreds ihsecs ihms ihmins ihis ihmaj =>
    cases h₂ with
    | recr _ _ _ _ _ _ _ hη₂ hs₂ hl₂ hu₂ hp₂ _ ha₂ hv₂ _ hpred₂ _ hsec₂ hx₂ hy₂ hq₂ hi₂ hm₂ =>
      align_denotations
      have hq₁' := hq₁.subst σ₁
      have hq₂' := hq₂.subst σ₂
      simp only [Array.map_ofFn, Function.comp_def] at hq₁' hq₂'
      apply EqWhenTyped.recr hE hΔ hq₁' hq₂' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he₁ he₂
      · exact fun p _ _ ht₁ ht₂ => ihps p (hp₂ p) hΔ hσ ht₁ ht₂
      · exact fun i hw _ _ ht₁ ht₂ => ihas i (ha₂ i) hw (hlift _ hσ) ht₁ ht₂
      · exact fun i hw _ _ ht₁ ht₂ => ihpreds i (hpred₂ i) hw ((hlift _ hσ).lift _) ht₁ ht₂
      · exact fun i hw _ _ ht₁ ht₂ => ihsecs i (hsec₂ i) hw ((hlift _ hσ).lift _) ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ihms i (hx₂ i) hΔ hσ ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ihmins i (hy₂ i) hΔ hσ ht₁ ht₂
      · exact fun i _ _ ht₁ ht₂ => ihis i (hi₂ i) hΔ hσ ht₁ ht₂
      · exact fun _ _ ht₁ ht₂ => ihmaj hm₂ hΔ hσ ht₁ ht₂
  | lam _ _ iht ihb =>
    have .lam ht₂d hb₂d := h₂
    have ⟨_, ht₁@⟨_, ht₁'⟩, hb₁', hchain₁⟩ := he₁.lam_inv
    have ⟨_, ⟨_, ht₂'⟩, hb₂', _⟩ := he₂.lam_inv
    have hd : E[Δ] ⊢ _ ≡ _ typ := .ofDefEq (iht ht₂d hΔ hσ ht₁' ht₂')
    have hb₂'' := Defeq.snocConvTy hd.symm hb₂'
    have hb := ihb hb₂d (hΔ.snoc ht₁) (hσ.lift _) hb₁' hb₂''
    exact hchain₁.symm.conv (hd.lam_congr hb)
  | forallE _ _ iht ihb =>
    have .forallE ht₂d hb₂d := h₂
    have hinv₁ := he₁.forallE_inv
    have hinv₂ := he₂.forallE_inv
    have ⟨_, ht₁'⟩ := hinv₁.1
    have ⟨_, ht₂'⟩ := hinv₂.1
    have hd : E[Δ] ⊢ _ ≡ _ typ := .ofDefEq (iht ht₂d hΔ hσ ht₁' ht₂')
    have ⟨_, hc₁⟩ := hinv₁.2
    have ⟨_, hc₂⟩ := hinv₂.2
    have hc₂' := Defeq.snocConvTy hd.symm hc₂
    have hcod : E[Δ.snoc _] ⊢ _ ≡ _ typ :=
      .ofDefEq (ihb hb₂d (hΔ.snoc hinv₁.1) (hσ.lift _) hc₁ hc₂')
    have ⟨_, hpi⟩ := (hd.forallE_congr hcod).sort_uniq hE hΔ
    exact Defeq.retype hE hΔ hpi he₁
  | letE _ _ _ iht ihv ihb =>
    have .letE ht₂d hv₂d hb₂d := h₂
    have ⟨_, ⟨_, hts₁⟩, hv₁, hbody₁, _⟩ := he₁.letE_inv
    have ⟨_, ⟨_, hts₂⟩, hv₂, hbody₂, _⟩ := he₂.letE_inv
    have hv := ihv hv₂d hΔ hσ hv₁ hv₂
    rw [Expr.inst_subst_lift] at hbody₁ hbody₂
    have hb := ihb hb₂d hΔ (hσ.extend hv) hbody₁ hbody₂
    have ⟨_, hr₁⟩ := hbody₁.regular
    have ⟨_, hr₂⟩ := hbody₂.regular
    have hz₁ := Defeq.zeta hts₁ hv₁ hr₁ (Expr.inst_subst_lift _ _ _ ▸ hbody₁)
    have hz₂ := Defeq.zeta hts₂ hv₂ hr₂ (Expr.inst_subst_lift _ _ _ ▸ hbody₂)
    rw [Expr.inst_subst_lift] at hz₁ hz₂
    have hchain := hz₁.trans (hb.trans (Defeq.retype hE hΔ hz₂.symm hb.right))
    exact Defeq.retype hE hΔ hchain he₁
  | sort | const | natLit | strLit =>
    cases h₂
    align_denotations
    simpa using he₁
  | _ =>
    cases h₂
    align_denotations
    refine (show EqWhenTyped E Δ _ _ from ?_) he₁ he₂
    simp only [Expr.subst]
    apply_assumption only [EqWhenTyped.app hE hΔ, EqWhenTyped.quot hE hΔ, EqWhenTyped.quotMk hE hΔ,
      EqWhenTyped.quotLift hE hΔ, EqWhenTyped.quotInd hE hΔ] <;>
      unfold EqWhenTyped <;> intros <;> apply_assumption only [*] <;> solve_by_elim

theorem FExpr.Denotes.defeq {k n : Nat} {fe : FExpr}
    {e₁ e₂ t₁ t₂ : Expr ζ ℓ n} {Γ : Ctx ζ ℓ 0 n} :
    EnvWF E →
    E[Γ] ⊢ ok →
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    E[Γ] ⊢ e₁ : t₁ →
    E[Γ] ⊢ e₂ : t₂ →
    E[Γ] ⊢ e₁ ≡ e₂ : t₁ := by
  intro hE hΓ h₁ h₂ he₁ he₂
  have h := h₁.coherent hE h₂ (σ₁ := Subst.id) (σ₂ := Subst.id) hΓ (fun _ => .inl rfl)
    (by simpa using he₁) (by simpa using he₂)
  simpa using h

end Metalean.Checker.Fast
