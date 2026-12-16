/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Read
public import Metalean.Normalisation.Uniqueness
import Metalean.Syntax.Structure.Projection
import Metalean.Typing.Structure

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
  {a b A B : Expr ζ ℓ n}

section

variable (h : Fundamental E ℓ)
include h

private theorem Fundamental.sortHead {u : Level ℓ} (hΓ : E[Γ] ⊢ ok)
    (ht : E[Γ] ⊢ A ≡ .sort u typ) : E[Γ] ⊢ A ↠ .sort u : .sort (.succ u) := by
  have ⟨_, _, hA⟩ := h.types hΓ ht
  have hs := normal_sort E Γ u
  obtain rfl := hA.right.level_unique hs
  obtain rfl := hA.right.unique hs
  have ⟨_, he, hc⟩ := hA.left.type_inv
  cases hc
  exact he

private theorem Fundamental.neutralApp {f F : Expr ζ ℓ n} {D : Expr ζ ℓ (n + 1)}
    {z : Form E ℓ n .neutral} {x : Form E ℓ n .normal} (hΓ : E[Γ] ⊢ ok)
    (hf : E[Γ] ⊢ f ⇓ₙₑ z : F) (he : E[Γ] ⊢ F ≡ .forallE A D typ)
    (ha : E[Γ] ⊢ a ⇓ x : A) :
    ∃ T, (E[Γ] ⊢ .app f a ⇓ₙₑ .app z x : T) ∧ E[Γ] ⊢ T ≡ D.inst a typ := by
  have ⟨_, _, ht⟩ := h.types hΓ he
  have ⟨_, _, _, _, hd, hc, he⟩ := forallE_inv ht.right
  obtain rfl := he
  have ⟨_, hr, hn⟩ := ht.left.type_inv
  cases hn with
  | pi hd' hc' =>
    have ⟨ht, hb⟩ := h.compareFamilies hΓ hd' hd hc' hc
    have ha' := h.convert hΓ ht.symm ha
    have hb := hb.inst_congr₂ ha'.typed
    exact ⟨_, .app hf hr ha' hb.left, hb⟩

end

variable {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
  {x : Form E ℓ n .normal} {z : Form E ℓ n .neutral}

private structure Mapping (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ 0 m)
    (σ : Subst ζ ℓ n m) extends Extension E Γ Δ σ where
  valid : Nonempty (Embedding E Γ Δ σ) ∨ Fundamental E ℓ

private def Mapping.snoc (hσ : Mapping E Γ Δ σ) (ht : E[Γ] ⊢ A typ) :
    Mapping E (Γ.snoc A) (Δ.snoc (A.subst σ)) σ.lift :=
  ⟨hσ.toExtension.snoc ht (ht.substitution hσ.typed).typeEq,
    hσ.valid.imp_left fun ⟨e⟩ => ⟨e.snoc ht⟩⟩

local macro "ren% " r:term:max env:term:max : term => `($r
  (E := $env)
  (motive_1 := fun Γ a b _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ}, Mapping $env Γ Δ σ →
    Step $env Δ (a.subst σ) (b.subst σ))
  (motive_2 := fun Γ a _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ}, Mapping $env Γ Δ σ →
    WHNF $env Δ (a.subst σ))
  (motive_3 := fun Γ a _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ}, Mapping $env Γ Δ σ →
    WHNE $env Δ (a.subst σ))
  (motive_4 := fun Γ a b T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ}, Mapping $env Γ Δ σ →
    HeadReduces $env Δ (a.subst σ) (b.subst σ) (T.subst σ))
  (motive_5 := fun Γ a x T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} (hσ : Mapping $env Γ Δ σ),
    Normalises $env Δ (a.subst σ) (x.rename hσ.index) (T.subst σ))
  (motive_6 := fun Γ a z T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} (hσ : Mapping $env Γ Δ σ),
    ∃ D, Neutral $env Δ (a.subst σ) (z.rename hσ.index) D ∧ TypeEq $env Δ D (T.subst σ) ∧
      (Embedding $env Γ Δ σ → D = T.subst σ))
  (motive_7 := fun Γ a x T _ => ∀ {m} {Δ : Ctx _ _ 0 m} {σ} (hσ : Mapping $env Γ Δ σ),
    Canonical $env Δ (a.subst σ) (x.rename hσ.index) (T.subst σ)))

private theorem mapStep {h : E[Γ] ⊢ a ↝ b} (ih : (ren% Step.below E) h)
    (hσ : Mapping E Γ Δ σ) : E[Δ] ⊢ a.subst σ ↝ b.subst σ := by
  cases ih with
  | beta =>
    rw [Expr.inst_subst]
    exact .beta
  | zeta =>
    rw [Expr.inst_subst]
    exact .zeta
  | delta =>
    rw [Expr.wkClosed_subst]
    exact .delta
  | app _ _ ih => exact .app (ih hσ)
  | quotLift _ _ ih => exact .quotLift (ih hσ)
  | quotIota => exact .quotIota
  | recr hz _ _ ih => exact .recr hz (ih hσ)
  | iota hz =>
    rw [Inductive.iotaRhs_subst]
    exact .iota hz
  | eta hs hz _ hn _ ih =>
    rw [Inductive.iotaRhs_subst]
    simp only [Inductive.IsStructure.projTerm_subst]
    rw [hs.recursive_eq (fun i => (hs.recursive i : Expr ζ ℓ _).subst σ)]
    refine .eta hs hz (ih hσ) ?_
    intro f he
    apply hn f
    apply hσ.subst_injective
    simpa using he
  | proofStruct hs hz =>
    rw [Inductive.iotaRhs_subst]
    simp only [Inductive.IsStructure.projTerm_subst]
    rw [hs.recursive_eq (fun i => (hs.recursive i : Expr ζ ℓ _).subst σ)]
    exact .proofStruct hs hz
  | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ is' hz hc _ _ he _ ih₁ _ ih₂ =>
    subst_vars
    rw [Inductive.iotaRhs_subst]
    refine .transport (is' := fun i => (is' i).rename hσ.index) hz hc
      (fun i => ?_) (fun i => ?_) rfl
    · simpa using ih₁ i hσ
    · simpa using ih₂ i hσ

private theorem mapWHNF {h : E[Γ] ⊢ a whnf} (ih : (ren% WHNF.below E) h)
    (hσ : Mapping E Γ Δ σ) : E[Δ] ⊢ a.subst σ whnf := by
  cases ih with
  | sort => exact .sort
  | pi => exact .pi
  | lam => exact .lam
  | ind => exact .ind
  | ctor => exact .ctor
  | quot => exact .quot
  | quotMk => exact .quotMk
  | ne _ _ ih => exact .ne (ih hσ)

private theorem mapWHNE {h : E[Γ] ⊢ a whne} (ih : (ren% WHNE.below E) h)
    (hσ : Mapping E Γ Δ σ) : E[Δ] ⊢ a.subst σ whne := by
  cases ih with
  | var =>
    rw [Expr.subst, hσ.var]
    exact .var
  | const hn => exact .const hn
  | app _ _ ih => exact .app (ih hσ)
  | quotLift _ _ ih => exact .quotLift (ih hσ)
  | recr hz _ hn _ ih =>
    refine .recr hz (ih hσ) ?_
    intro c hs
    have ⟨f, he⟩ := hn c hs
    exact ⟨f, by simpa using congrArg (Expr.subst σ) he⟩
  | empty hz he => exact .empty hz he
  | mismatch hz hc _ _ he hn _ ih₁ _ ih₂ =>
    subst_vars
    have hi := fun i => ih₁ i hσ
    have hj := fun i => ih₂ i hσ
    simp only [Inductive.indexType_subst, Ctor.targetIndex_subst] at hi hj
    refine .mismatch hz hc hi hj rfl ?_
    exact fun h => hn (funext fun i => Form.rename_injective hσ.inj (congrFun h i))

private theorem mapHead {h : E[Γ] ⊢ a ↠ b : A} (ih : (ren% HeadReduces.below E) h)
    (hσ : Mapping E Γ Δ σ) : E[Δ] ⊢ a.subst σ ↠ b.subst σ : A.subst σ := by
  cases ih with
  | refl _ ht _ ih => exact .refl (ih hσ) (ht.substitution hσ.typed)
  | step _ he _ _ ih₁ _ ih₂ => exact .step (ih₁ hσ) (he.substitution hσ.typed) (ih₂ hσ)

private theorem mapNormal {h : E[Γ] ⊢ a ⇓ x : A} (ih : (ren% Normalises.below E) h)
    (hσ : Mapping E Γ Δ σ) : E[Δ] ⊢ a.subst σ ⇓ x.rename hσ.index : A.subst σ := by
  cases ih with
  | proof ht _ _ _ ih₁ _ ih₂ => exact .proof (ht.substitution hσ.typed) (ih₁ hσ) (ih₂ hσ)
  | term hu _ _ _ _ _ iht _ ihc _ iha _ ihn => exact .term hu (iht hσ) (ihc hσ) (iha hσ) (ihn hσ)

private theorem mapNeutral {h : E[Γ] ⊢ a ⇓ₙₑ z : A} (ih : (ren% Neutral.below E) h)
    (hσ : Mapping E Γ Δ σ) :
    ∃ D, (E[Δ] ⊢ a.subst σ ⇓ₙₑ z.rename hσ.index : D) ∧ (E[Δ] ⊢ D ≡ A.subst σ typ) ∧
      (Embedding E Γ Δ σ → D = A.subst σ) := by
  cases ih with
  | @var _ _ i =>
    have he := hσ.typed i
    rw [hσ.var] at he
    rw [Expr.subst, hσ.var]
    refine ⟨_, .var (hσ.target.get _), he.var_inv.symm, fun e => ?_⟩
    rw [Subsingleton.elim hσ.toExtension e.toExtension, e.get]
  | const hn ht =>
    have ht := ht.substitution hσ.typed
    rw [Expr.wkClosed_subst] at ht ⊢
    exact ⟨_, .const hn ht, ht.typeEq, fun _ => rfl⟩
  | app _ _ _ ht _ ihf _ iht _ iha =>
    have ⟨_, hf, he, eq⟩ := ihf hσ
    rw [Expr.inst_subst]
    by_cases hd : Nonempty (Embedding E Γ Δ σ)
    · have ⟨e⟩ := hd
      rw [eq e] at hf
      have ht := ht.substitution hσ.typed
      rw [Expr.inst_subst] at ht
      exact ⟨_, .app hf (iht hσ) (iha hσ) ht, ht.typeEq, fun _ => rfl⟩
    · have h := hσ.valid.resolve_left hd
      have ⟨_, hn, ht⟩ := h.neutralApp hσ.target hf (he.trans (.ofDefEq (iht hσ).defeq)) (iha hσ)
      exact ⟨_, hn, ht, fun e => (hd ⟨e⟩).elim⟩
  | quotLift _ _ _ _ _ _ ht _ ihα _ ihr _ ihβ _ ihf _ ihp _ iha =>
    have ⟨_, ha, he, _⟩ := iha hσ
    refine ⟨_, .quotLift (ihα hσ) ?_ (ihβ hσ) ?_ ?_ ha (he.trans (ht.substitution hσ.typed)),
      .ofDefEq (ihβ hσ).typed, fun _ => rfl⟩
    · simpa [Expr.subst] using ihr hσ
    · simpa [Expr.subst] using ihf hσ
    · simpa [Quot.compatType, Quot.eqApp, Expr.subst, Fin.fun_vecCons, Fin.fun_vecEmpty,
        Fin.const_fin_one] using ihp hσ
  | proj hs hz _ _ ht hd he _ ihp _ iha =>
    have ⟨_, ha, he', _⟩ := iha hσ
    have hd := hd.substitution hσ.typed
    simp only [Inductive.IsStructure.projType_subst] at hd ⊢
    have ht := ht.substitution hσ.typed
    rw [Expr.subst, hs.indices_eq (fun i => (hs.indices i : Expr ζ ℓ _).subst σ)] at ht
    refine ⟨_, .proj hs hz (fun p => ?_) ha (he'.trans ht) hd ?_, hd.typeEq, fun _ => rfl⟩
    · simpa using ihp p hσ
    · simpa using congrArg (Expr.subst σ) he
  | recr _ hl hu hs _ _ _ _ _ ht _ ihw _ ihp _ ihm _ ihc _ ihi _ iha =>
    have ht := ht.substitution hσ.typed
    rw [Inductive.motiveResult_subst] at ht ⊢
    refine ⟨_, .recr (ihw hσ) hl hu hs (fun p => ?_) (fun t => ?_) (fun t j => ?_)
      (fun i => ?_) (iha hσ) ht, ht.typeEq, fun _ => rfl⟩
    · simpa using ihp p hσ
    · simpa using ihm t hσ
    · simpa using ihc t j hσ
    · simpa using ihi i hσ

private theorem mapCanonical {h : E[Γ] ⊢ a ⇓ᵥ x : A} (ih : (ren% Canonical.below E) h)
    (hσ : Mapping E Γ Δ σ) : E[Δ] ⊢ a.subst σ ⇓ᵥ x.rename hσ.index : A.subst σ := by
  cases ih with
  | sort => exact .sort
  | pi hd _ _ ihd _ ihc =>
    exact .pi (ihd hσ) (ihc (hσ.snoc ⟨_, hd.typed⟩))
  | lam he _ hd _ _ ihw _ ihd _ ihb =>
    refine .lam (he.substitution hσ.typed) (ihw hσ) (ihd hσ) ?_
    simpa [Expr.subst, Mapping.snoc, Extension.snoc] using ihb (hσ.snoc ⟨_, hd.typed⟩)
  | quot _ _ _ ihα _ ihr =>
    exact .quot (ihα hσ) (by simpa [Expr.subst] using ihr hσ)
  | quotMk _ _ _ he _ ihα _ ihr _ iha =>
    exact .quotMk (ihα hσ) (by simpa [Expr.subst] using ihr hσ) (iha hσ) (he.substitution hσ.typed)
  | ind _ _ _ ihp _ ihi =>
    exact .ind (fun p => by simpa using ihp p hσ) (fun i => by simpa using ihi i hσ)
  | ctor hz hs he _ _ _ _ ihp _ ihf _ ihr =>
    exact .ctor hz hs (he.substitution hσ.typed) (fun p => by simpa using ihp p hσ)
      (fun f => by simpa using ihf f hσ) (fun r => by simpa using ihr r hσ)
  | eta hs hz he _ _ _ _ ihw _ ihp _ ihf =>
    rw [Form.rename,
      hs.recursive_eq (fun i => (hs.no_recursive.elim i : Form E ℓ _ .normal).rename hσ.index)]
    refine .eta hs hz (he.substitution hσ.typed) (ihw hσ) (fun p => ?_) (fun f => ?_)
    · simpa using ihp p hσ
    · simpa using ihf f hσ
  | @ne _ _ A _ _ _ _ hp hs _ _ ht _ _ ihw _ ihn _ iha _ ihl =>
    have ⟨_, ha, he, eq⟩ := iha hσ
    have ht := he.trans (ht.substitution hσ.typed)
    refine .ne (ihw hσ) ?_ ?_ (ihn hσ) ha ht ?_
    · intro D C e
      cases A <;> simp [Expr.subst, hσ.var] at e
      exact hp _ _ rfl
    · intro ι η s ls ps is c e h
      cases A <;> simp only [Expr.subst, hσ.var] at e <;> cases e
      exact hs _ _ _ _ _ _ rfl h
    · intro u e
      rcases hσ.valid with he | h
      · have ⟨h⟩ := he
        rw [eq h]
        exact ihl u (hσ.subst_injective (a₂ := .sort u) e) hσ
      · rw [e] at ht
        exact h.sortHead hσ.target ht

local macro "renaming% " r:term:max env:term:max h:term:max : term =>
  `((ren% $r $env) $h
    (fun {_} _ _ _ _ ih {_ _ _} hσ => mapStep ih hσ)
    (fun {_} _ _ _ ih {_ _ _} hσ => mapWHNF ih hσ)
    (fun {_} _ _ _ ih {_ _ _} hσ => mapWHNE ih hσ)
    (fun {_} _ _ _ _ _ ih {_ _ _} hσ => mapHead ih hσ)
    (fun {_} _ _ _ _ _ ih {_ _ _} hσ => mapNormal ih hσ)
    (fun {_} _ _ _ _ _ ih {_ _ _} hσ => mapNeutral ih hσ)
    (fun {_} _ _ _ _ _ ih {_ _ _} hσ => mapCanonical ih hσ))

theorem Step.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ↝ b) :
    E[Δ] ⊢ a.subst σ ↝ b.subst σ :=
  (renaming% Step.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩

theorem WHNF.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a whnf) :
    E[Δ] ⊢ a.subst σ whnf :=
  (renaming% WHNF.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩

theorem WHNE.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a whne) :
    E[Δ] ⊢ a.subst σ whne :=
  (renaming% WHNE.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩

theorem HeadReduces.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ↠ b : A) :
    E[Δ] ⊢ a.subst σ ↠ b.subst σ : A.subst σ :=
  (renaming% HeadReduces.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩

theorem Normalises.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ⇓ x : A) :
    E[Δ] ⊢ a.subst σ ⇓ x.rename hσ.index : A.subst σ :=
  (renaming% Normalises.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩

theorem Neutral.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Δ] ⊢ a.subst σ ⇓ₙₑ z.rename hσ.index : A.subst σ := by
  have ⟨_, hn, _, eq⟩ := (renaming% Neutral.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩
  exact eq hσ ▸ hn

theorem Canonical.map (hσ : Embedding E Γ Δ σ) (h : E[Γ] ⊢ a ⇓ᵥ x : A) :
    E[Δ] ⊢ a.subst σ ⇓ᵥ x.rename hσ.index : A.subst σ :=
  (renaming% Canonical.brecOn E h) ⟨hσ.toExtension, .inl ⟨hσ⟩⟩

namespace Fundamental

variable (h : Fundamental E ℓ)
include h

theorem map (hσ : Extension E Γ Δ σ) (ha : E[Γ] ⊢ a ⇓ x : A) :
    E[Δ] ⊢ a.subst σ ⇓ x.rename hσ.index : A.subst σ :=
  (renaming% Normalises.brecOn E ha) ⟨hσ, .inr h⟩

theorem binder {u : Level ℓ} {a T : Expr ζ ℓ (n + 1)} {x : Form E ℓ (n + 1) .normal}
    (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ A ≡ B : .sort u) :
    E[Γ.snoc A] ⊢ a ⇓ x : T →
    E[Γ.snoc B] ⊢ a ⇓ x : T := by
  intro ha
  simpa using h.map (.snocConv hΓ (.ofDefEq he)) ha

theorem atExtension (ha : E[Γ] ⊢ a ⇓ x : A) (hσ : Extension E Γ Δ σ) :
    (E[Δ] ⊢ a.subst σ ⇓ x.rename hσ.index : A.subst σ) ∧
    Represents Δ (a.subst σ) (A.subst σ) (x.rename hσ.index) ∧
    E[Δ] ⊢ x.rename hσ.index nf := by
  have he := h.map hσ ha
  exact ⟨he, h.sound hσ.target he⟩

theorem read (ha : E[Γ] ⊢ a ⇓ x : A) : Read Γ a A x :=
  ⟨fun hσ => (h.atExtension ha hσ).2.symm⟩

end Fundamental

end Metalean.Normalisation
