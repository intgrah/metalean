/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Choice
public import Metalean.SubjectReduction

@[expose] public section

namespace Metalean.Checker.Fast

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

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
    | ind f ih =>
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
    (hq₁ : FChoices.Denotes l xs₁ ys₁ q ms₁ mins₁ qs₁)
    (hq₂ : FChoices.Denotes l xs₂ ys₂ q ms₂ mins₂ qs₂) :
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
  have .intro hb₁ hms₁ hmins₁ _ := hq₁
  have .intro _ hms₂ hmins₂ _ := hq₂
  have hm (t : Fin ι.nsorts) := by
    have ht₁ : E[Γ] ⊢ ms₁ t : F₁.motiveType t E := hm₁ t
    have ht₂ : E[Γ] ⊢ ms₂ t : F₂.motiveType t E := hm₂ t
    rw [← hms₁ t] at ht₁
    rw [← hms₂ t] at ht₂
    have he := hx (hb₁.motive t) ht₁ ht₂
    rw [hms₁ t, hms₂ t] at he
    exact he
  have hc (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) := by
    have ht₁ : E[Γ] ⊢ mins₁ t c : F₁.caseFnType E t c := hc₁ t c
    have ht₂ : E[Γ] ⊢ mins₂ t c : F₂.caseFnType E t c := hc₂ t c
    rw [← hmins₁ t c] at ht₁
    rw [← hmins₂ t c] at ht₂
    have he := hy (hb₁.minor t c) ht₁ ht₂
    rw [hmins₁ t c, hmins₂ t c] at he
    exact he
  exact Defeq.retype hE hΓ (Defeq.recr (F₁ := F₁) (F₂ := F₂)
    rfl rfl hp' ha' rfl hP' hh' rfl hr hm hc hq (fun i => hi i (hi₁ i) (hi₂ i)) (hmaj hj₁ hj₂)) h₁

end

variable {η : Head ζ .init_quot} {l l₁ l₂ : Level ℓ}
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

end Metalean.Checker.Fast
