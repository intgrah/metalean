/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.Fast.Instantiate
public import Metalean.SubjectReduction
public import Metalean.Unique
public import Metalean.Typing.Inversion
public import Metalean.Typing.Env
public import Metalean.Injectivity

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
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem ind :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ i, EqWhenTyped E Γ (is₁ i) (is₂ i)) →
    EqWhenTyped E Γ (.ind η s ls ps₁ is₁) (.ind η s ls ps₂ is₂) := by
  intro hp hi _ _ he₁ he₂
  have .ind _ hp₁ hi₁ := he₁.generation
  have .ind _ hp₂ hi₂ := he₂.generation
  have h := Defeq.indDF (fun p => (hp p).extend (hp₁ p) (hp₂ p))
    (fun i => (hi i).extend (hi₁ i) (hi₂ i))
  exact Defeq.retype hE hΓ ((Defeq.indDF hp₁ hi₁).symm.trans h) he₁

theorem ctor {c : Fin (ι.nctors s)}
    {fs₁ fs₂ : Fin (ι.ctors s c).nfields → Expr ζ ℓ n}
    {rs₁ rs₂ : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n} :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ f, EqWhenTyped E Γ (fs₁ f) (fs₂ f)) →
    (∀ r, EqWhenTyped E Γ (rs₁ r) (rs₂ r)) →
    EqWhenTyped E Γ (.ctor η s c ls ps₁ fs₁ rs₁) (.ctor η s c ls ps₂ fs₂ rs₂) := by
  intro hp hf hr _ _ he₁ he₂
  have hB := (hE.entryWF η).block
  have .ctor _ hp₁ hf₁ hr₁ _ := he₁.generation
  have .ctor _ hp₂ hf₂ hr₂ _ := he₂.generation
  have h := Defeq.ctor_congr hB (fun p => (hp p).extend (hp₁ p) (hp₂ p))
    (fun f => (hf f).extend (hf₁ f) (hf₂ f)) (fun r => (hr r).extend (hr₁ r) (hr₂ r))
  exact Defeq.retype hE hΓ ((Defeq.ctor_congr hB hp₁ hf₁ hr₁).symm.trans h) he₁

theorem recr {l : Level ℓ} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ ℓ n}
    {mins₁ mins₂ : (t : Fin ι.nsorts) → Fin (ι.nctors t) → Expr ζ ℓ n}
    {maj₁ maj₂ : Expr ζ ℓ n} :
    (∀ p, EqWhenTyped E Γ (ps₁ p) (ps₂ p)) →
    (∀ t, EqWhenTyped E Γ (ms₁ t) (ms₂ t)) →
    (∀ t c, EqWhenTyped E Γ (mins₁ t c) (mins₂ t c)) →
    (∀ i, EqWhenTyped E Γ (is₁ i) (is₂ i)) →
    EqWhenTyped E Γ maj₁ maj₂ →
    EqWhenTyped E Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) := by
  intro hp hm hc hi ha _ _ he₁ he₂
  have .recr _ hallowed hp₁ hm₁ hc₁ hi₁ ha₁ hres := he₁.generation
  have .recr _ _ hp₂ hm₂ hc₂ hi₂ ha₂ _ := he₂.generation
  have hleft := Defeq.recrDF hallowed hp₁ hm₁ hc₁ hi₁ ha₁ hres
  have hright := Defeq.recr hallowed (fun p => (hp p).extend (hp₁ p) (hp₂ p))
    (fun t => (hm t).extend (hm₁ t) (hm₂ t))
    (fun t c => (hc t c).extend (hc₁ t c) (hc₂ t c))
    (fun i => (hi i).extend (hi₁ i) (hi₂ i)) (ha.extend ha₁ ha₂)
  exact Defeq.retype hE hΓ (hleft.symm.trans hright) he₁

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

theorem FExpr.Denotes.coherent {E : Σ ζ, Env ζ} {k n : Nat} {fe : FExpr}
    {e₁ e₂ : Expr E.1 ℓ n} :
    EnvWF E.2 →
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    ∀ {m : Nat} {Δ : Ctx E.1 ℓ 0 m} {σ₁ σ₂ : Subst E.1 ℓ n m} {t₁ t₂ : Expr E.1 ℓ m},
    E.2[Δ] ⊢ ok →
    SubstRel E.2 Δ σ₁ σ₂ →
    E.2[Δ] ⊢ e₁.subst σ₁ : t₁ →
    E.2[Δ] ⊢ e₂.subst σ₂ : t₂ →
    E.2[Δ] ⊢ e₁.subst σ₁ ≡ e₂.subst σ₂ : t₁ := by
  intro hE h₁ h₂ m Δ σ₁ σ₂ t₁ t₂ hΔ hσ he₁ he₂
  induction h₁ generalizing m Δ t₁ t₂ with
  | @bvar n k i j hi hj =>
    have @FExpr.Denotes.bvar _ _ _ _ i₂ _ hi₂ hj₂ := h₂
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
  | sort hl =>
    have .sort hl₂ := h₂
    obtain rfl := hl.unique hl₂
    exact he₁
  | const hls hη hls' =>
    have .const _ hη₂ hls'₂ := h₂
    cases hη.symm.trans hη₂
    obtain rfl : _ = _ := funext fun i => (hls' i).unique (hls'₂ i)
    exact he₁
  | proj hstruct hη hs hidx _ ihe =>
    have .proj hstruct₂ hη₂ hs₂ hidx₂ he₂d := h₂
    cases hη.symm.trans hη₂
    obtain rfl := Fin.ext (hs.trans hs₂.symm)
    simp only [Inductive.IsStructure.projTerm_subst] at he₁ he₂ ⊢
    exact Inductive.IsStructure.projTerm_congr_defeq hstruct hstruct₂ _ _
      (hidx.trans hidx₂.symm) hE hΔ he₁ he₂ fun ht₁ ht₂ => ihe he₂d hΔ hσ ht₁ ht₂
  | app _ _ ihf iha =>
    have .app hf₂ ha₂ := h₂
    exact EqWhenTyped.app hE hΔ (fun {_ _} => ihf hf₂ hΔ hσ)
      (fun {_ _} => iha ha₂ hΔ hσ) he₁ he₂
  | lam _ _ iht ihb =>
    have .lam ht₂d hb₂d := h₂
    have ⟨_, ht₁@⟨_, ht₁'⟩, hb₁', hchain₁⟩ := he₁.lam_inv
    have ⟨_, ⟨_, ht₂'⟩, hb₂', _⟩ := he₂.lam_inv
    have hd : E.2[Δ] ⊢ _ ≡ _ typ := .ofDefEq (iht ht₂d hΔ hσ ht₁' ht₂')
    have hb₂'' := Defeq.snocConvTy hd.symm hb₂'
    have hb := ihb hb₂d (hΔ.snoc ht₁) (hσ.lift _) hb₁' hb₂''
    exact hchain₁.symm.conv (hd.lam_congr hb)
  | forallE _ _ iht ihb =>
    have .forallE ht₂d hb₂d := h₂
    have hinv₁ := he₁.forallE_inv
    have hinv₂ := he₂.forallE_inv
    have ⟨_, ht₁'⟩ := hinv₁.1
    have ⟨_, ht₂'⟩ := hinv₂.1
    have hd : E.2[Δ] ⊢ _ ≡ _ typ := .ofDefEq (iht ht₂d hΔ hσ ht₁' ht₂')
    have ⟨_, hc₁⟩ := hinv₁.2
    have ⟨_, hc₂⟩ := hinv₂.2
    have hc₂' := Defeq.snocConvTy hd.symm hc₂
    have hcod : E.2[Δ.snoc _] ⊢ _ ≡ _ typ :=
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
  | natLit hNat =>
    have .natLit hNat₂ := h₂
    cases hNat.symm.trans hNat₂
    simp only [Expr.natLit_subst] at he₁ ⊢
    exact he₁
  | strLit hNat hList hChar hOfNat hString =>
    have .strLit hNat₂ hList₂ hChar₂ hOfNat₂ hString₂ := h₂
    cases hNat.symm.trans hNat₂
    cases hList.symm.trans hList₂
    cases hChar.symm.trans hChar₂
    cases hOfNat.symm.trans hOfNat₂
    cases hString.symm.trans hString₂
    simpa using he₁
  | ind hls hps his hη hs hls' _ _ ihps ihis =>
    have .ind _ _ _ hη₂ hs₂ hls'₂ hps₂d his₂d := h₂
    cases hη.symm.trans hη₂
    obtain rfl := Fin.ext (hs.trans hs₂.symm)
    obtain rfl : _ = _ := funext fun i => (hls' i).unique (hls'₂ i)
    exact EqWhenTyped.ind hE hΔ (fun p {_ _} => ihps p (hps₂d p) hΔ hσ)
      (fun i {_ _} => ihis i (his₂d i) hΔ hσ) he₁ he₂
  | ctor hls hps hfds hrecFds hη hs hc hls' _ _ _ ihps ihfds ihrecFds =>
    have .ctor _ _ _ _ hη₂ hs₂ hc₂ hls'₂ hps₂d hfds₂d hrecFds₂d := h₂
    cases hη.symm.trans hη₂
    obtain rfl := Fin.ext (hs.trans hs₂.symm)
    obtain rfl := Fin.ext (hc.trans hc₂.symm)
    obtain rfl : _ = _ := funext fun i => (hls' i).unique (hls'₂ i)
    exact EqWhenTyped.ctor hE hΔ (fun p {_ _} => ihps p (hps₂d p) hΔ hσ)
      (fun f {_ _} => ihfds f (hfds₂d f) hΔ hσ)
      (fun r {_ _} => ihrecFds r (hrecFds₂d r) hΔ hσ) he₁ he₂
  | recr hls hps hms hmins his hη hs hls' hl _ _ _ _ _ ihps ihms ihmins ihis ihmaj =>
    have .recr _ _ _ _ _ hη₂ hs₂ hls'₂ hl₂ hps₂d hms₂d hmins₂d his₂d hmaj₂d := h₂
    cases hη.symm.trans hη₂
    obtain rfl := Fin.ext (hs.trans hs₂.symm)
    obtain rfl : _ = _ := funext fun i => (hls' i).unique (hls'₂ i)
    obtain rfl := hl.unique hl₂
    exact EqWhenTyped.recr hE hΔ (fun p {_ _} => ihps p (hps₂d p) hΔ hσ)
      (fun t {_ _} => ihms t (hms₂d t) hΔ hσ)
      (fun t c {_ _} => ihmins t c (hmins₂d t c) hΔ hσ)
      (fun i {_ _} => ihis i (his₂d i) hΔ hσ)
      (fun {_ _} => ihmaj hmaj₂d hΔ hσ) he₁ he₂
  | quot hη hl _ _ ihα ihr =>
    have .quot hη₂ hl₂ hα₂ hr₂ := h₂
    cases hη.symm.trans hη₂
    obtain rfl := hl.unique hl₂
    exact EqWhenTyped.quot hE hΔ
      (fun {_ _} => ihα hα₂ hΔ hσ) (fun {_ _} => ihr hr₂ hΔ hσ) he₁ he₂
  | quotMk hη hl _ _ _ ihα ihr iha =>
    have .quotMk hη₂ hl₂ hα₂ hr₂ ha₂ := h₂
    cases hη.symm.trans hη₂
    obtain rfl := hl.unique hl₂
    exact EqWhenTyped.quotMk hE hΔ
      (fun {_ _} => ihα hα₂ hΔ hσ) (fun {_ _} => ihr hr₂ hΔ hσ)
      (fun {_ _} => iha ha₂ hΔ hσ) he₁ he₂
  | quotLift hη hl₁ hl₂ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha =>
    have .quotLift hη₂ hl₁' hl₂' hα₂ hr₂ hβ₂ hf₂ hh₂ ha₂ := h₂
    cases hη.symm.trans hη₂
    obtain rfl := hl₁.unique hl₁'
    obtain rfl := hl₂.unique hl₂'
    exact EqWhenTyped.quotLift hE hΔ
      (fun {_ _} => ihα hα₂ hΔ hσ) (fun {_ _} => ihr hr₂ hΔ hσ)
      (fun {_ _} => ihβ hβ₂ hΔ hσ) (fun {_ _} => ihf hf₂ hΔ hσ)
      (fun {_ _} => ihh hh₂ hΔ hσ) (fun {_ _} => iha ha₂ hΔ hσ) he₁ he₂
  | quotInd hη hl _ _ _ _ _ ihα ihr ihβ ihf iha =>
    have .quotInd hη₂ hl₂ hα₂ hr₂ hβ₂ hf₂ ha₂ := h₂
    cases hη.symm.trans hη₂
    obtain rfl := hl.unique hl₂
    exact EqWhenTyped.quotInd hE hΔ
      (fun {_ _} => ihα hα₂ hΔ hσ) (fun {_ _} => ihr hr₂ hΔ hσ)
      (fun {_ _} => ihβ hβ₂ hΔ hσ) (fun {_ _} => ihf hf₂ hΔ hσ)
      (fun {_ _} => iha ha₂ hΔ hσ) he₁ he₂

theorem FExpr.Denotes.defeq {E : Σ ζ, Env ζ} {k n : Nat} {fe : FExpr}
    {e₁ e₂ t₁ t₂ : Expr E.1 ℓ n} {Γ : Ctx E.1 ℓ 0 n} :
    EnvWF E.2 →
    E.2[Γ] ⊢ ok →
    FExpr.Denotes E k fe e₁ →
    FExpr.Denotes E k fe e₂ →
    E.2[Γ] ⊢ e₁ : t₁ →
    E.2[Γ] ⊢ e₂ : t₂ →
    E.2[Γ] ⊢ e₁ ≡ e₂ : t₁ := by
  intro hE hΓ h₁ h₂ he₁ he₂
  have h := h₁.coherent hE h₂ (σ₁ := Subst.id) (σ₂ := Subst.id) hΓ (fun _ => .inl rfl)
    (by simpa using he₁) (by simpa using he₂)
  simpa using h

end Metalean.Checker.Fast
