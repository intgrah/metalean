/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.NormalForm.Evaluation

import Metalean.Level.Quot.Relevance

@[expose] public section

namespace Metalean.Normalisation

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ 0 m}
  {σ : Subst ζ ℓ n m} {a b A B : Expr ζ ℓ n} {u v : Level ℓ}
  {x y : Form E ℓ n .normal}

theorem HeadReduces.induction
    {motive : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a b A}, (E[Γ] ⊢ a ↠ b : A) → Prop}
    (h : E[Γ] ⊢ a ↠ b : A)
    (refl : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a A} (hn : E[Γ] ⊢ a whnf) (ha : E[Γ] ⊢ a : A),
      motive (.refl hn ha))
    (step : ∀ {n} {Γ : Ctx ζ ℓ 0 n} {a₁ a₂ a₃ A} (hs : E[Γ] ⊢ a₁ ↝ a₂)
      (he : E[Γ] ⊢ a₁ ≡ a₂ : A) (hr : E[Γ] ⊢ a₂ ↠ a₃ : A),
      motive hr → motive (.step hs he hr)) :
    motive h := by
  apply HeadReduces.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ h => motive h)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun {_} _ {_} _ {_} _ _ _ _ => True) (t := h)
  case refl => exact fun hn ha _ => refl hn ha
  case step => exact fun hs he hr _ ih => step hs he hr ih
  all_goals intros; trivial

theorem HeadReduces.defeq (h : E[Γ] ⊢ a ↠ b : A) : E[Γ] ⊢ a ≡ b : A := by
  induction h using HeadReduces.induction with
  | refl _ ha => exact ha
  | step _ he _ ih => exact he.trans ih

theorem Normalises.typed (h : E[Γ] ⊢ a ⇓ x : A) : E[Γ] ⊢ a : A := by
  cases h with
  | proof ha => exact ha
  | term _ ht _ ha => exact .defeqDF ht.defeq.symm ha.defeq.left

theorem WHNE.proj {ι : IndSig} {a₀ : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)}
    (h : (E.get a₀.head).block.IsStructure E s c) (hz : (E.get a₀.head).block.level{a₀.levels} ≠ .zero)
    (f : Fin (ι.ctors s c).nfields) (ha : E[Γ] ⊢ a whne) :
    E[Γ] ⊢ h.projTerm a₀ f a whne := by
  rw [h.projTerm_eq_recr]
  refine .recr hz ha fun j hj => ?_
  obtain rfl := h.ctor_unique j
  exact .inl ⟨f, (h.projTerm_eq_recr ..).symm⟩

theorem WHNE.projRecursive {ι : IndSig} {a₀ : IndArgs ζ ℓ n ι} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)}
    (h : (E.get a₀.head).block.IsStructure E s c) (hz : (E.get a₀.head).block.level{a₀.levels} ≠ .zero)
    (j : Fin (ι.ctors s c).nrecFields) (ha : E[Γ] ⊢ a whne) :
    E[Γ] ⊢ h.projRecursive a₀ j a whne := by
  unfold Inductive.IsStructure.projRecursive
  refine .recr hz ha fun c' hc => ?_
  obtain rfl := h.ctor_unique c'
  exact .inr ⟨j, rfl⟩

theorem Neutral.whne {z : Form E ℓ n .neutral} (h : E[Γ] ⊢ a ⇓ₙₑ z : A) :
    E[Γ] ⊢ a whne := by
  apply Neutral.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun Γ a _ _ _ => E[Γ] ⊢ a whne)
    (motive_7 := fun _ _ _ _ _ => True)
    (motive_8 := fun {_} _ {_} _ {_} _ _ _ _ => True)
    (t := h)
  all_goals intros
  all_goals try exact True.intro
  case var => exact .var
  case const hn _ => exact .const hn
  case app ih _ _ => exact .app ih
  case quotLift ih => exact .quotLift ih
  case proj hs hz _ _ _ _ _ he _ _ ih =>
    rw [he]
    exact ih.proj hs hz _
  case projRecursive hs hz _ _ _ _ _ he _ _ ih =>
    rw [he]
    exact ih.projRecursive hs hz _
  case recr => assumption

private theorem lam_injective {p : Nat} (Δ : Ctx ζ ℓ p n) :
    Function.Injective (fun a => Δ.lam a) := by
  induction Δ with
  | nil => exact fun _ _ h => h
  | snoc _ _ ih => exact fun _ _ h => (Expr.lam.inj (ih h)).2

private theorem projection_body_unique {ι : IndSig} {a₀ : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get a₀.head).block.IsStructure E s c)
    {u₁ u₂ : Level ℓ} {T₁ T₂ : Expr ζ ℓ (n + 1)}
    {x₁ x₂ : Expr ζ ℓ (n + (ι.ctors s c).nfields + 2 * (ι.ctors s c).nrecFields)}
    (he : (h.projection a₀ u₁ T₁ x₁).apply s h.indices a =
      (h.projection a₀ u₂ T₂ x₂).apply s h.indices a) : x₁ = x₂ := by
  simp only [Eliminator.apply, Eliminator.blockElim, Expr.recr.injEq, BlockElim.mk.injEq, heq_eq_eq] at he
  have hm : h.projectionCases a₀ x₁ = h.projectionCases a₀ x₂ := by
    tauto
  let C := (E.get a₀.head).block.ctors s c
  let Δ := C.ordinaryFieldTele a₀.levels a₀.params
  let Θ := Lifting.tele fun j => (a₀.recField E s c j).skip E (a₀.subst (Subst.wkN _))
  exact lam_injective (Δ ++ Θ) (congrFun (congrFun hm s) c)

theorem proj_injective {ι : IndSig} {a₀ : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get a₀.head).block.IsStructure E s c)
    (a : Expr ζ ℓ n) :
    Function.Injective (fun f => h.projTerm a₀ f a) := by
  intro f g he
  simp only [h.projTerm_eq_recr] at he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Expr.var.inj (projection_body_unique h he))))

theorem projRecursive_injective {ι : IndSig} {a₀ : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get a₀.head).block.IsStructure E s c)
    (a : Expr ζ ℓ n) :
    Function.Injective (fun j => h.projRecursive a₀ j a) := by
  intro i j he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide)
    (Nat.add_left_cancel (congrArg Fin.val (Expr.var.inj (projection_body_unique h he)))))

theorem proj_ne_projRecursive {ι : IndSig} {a₀ : IndArgs ζ ℓ n ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get a₀.head).block.IsStructure E s c)
    (f : Fin (ι.ctors s c).nfields) (j : Fin (ι.ctors s c).nrecFields) :
    h.projTerm a₀ f a ≠ h.projRecursive a₀ j a := by
  intro he
  rw [h.projTerm_eq_recr] at he
  have hv := congrArg Fin.val (Expr.var.inj (projection_body_unique h he))
  simp at hv
  omega

private theorem HeadReduces.sort_inv (h : E[Γ] ⊢ .sort u ↠ a : A) : a = .sort u := by
  cases h with
  | refl => rfl
  | step hs => cases hs

private theorem Canonical.sort_inv (h : E[Γ] ⊢ .sort u ⇓ᵥ x : .sort v) :
    v = .succ u := by
  cases h with
  | sort => rfl
  | ne _ _ _ hn => cases hn

theorem Normalises.type_inv (h : E[Γ] ⊢ a ⇓ x : .sort u) :
    ∃ a₀, (E[Γ] ⊢ a ↠ a₀ : .sort u) ∧ E[Γ] ⊢ a₀ ⇓ᵥ x : .sort u := by
  cases h with
  | proof _ ht hc =>
    obtain rfl := ht.sort_inv
    exact (Level.succ_ne_zero u hc.sort_inv.symm).elim
  | term _ ht _ ha hc =>
    obtain rfl := ht.sort_inv
    exact ⟨_, ha, hc⟩

theorem HeadReduces.normal_type (hr : E[Γ] ⊢ a ↠ b : .sort u)
    (hc : E[Γ] ⊢ b ⇓ᵥ x : .sort u) : E[Γ] ⊢ a ⇓ x : .sort u :=
  .term (Level.succ_ne_zero u) (.refl .sort .sortDF) .sort hr hc

theorem Normalises.of_proof (ha : E[Γ] ⊢ a : A) (hp : E[Γ] ⊢ A ⇓ x : .prop) :
    E[Γ] ⊢ a ⇓ .proof x : A := by
  have ⟨_, ht, hc⟩ := hp.type_inv
  exact .proof ha ht hc

section

local macro "det% " r:term:max env:term:max : term => `($r
  (E := $env)
  (motive_1 := fun Γ a a₁ _ =>
    (∀ {a₂}, Step $env Γ a a₂ → a₁ = a₂) ∧ (WHNE $env Γ a → False))
  (motive_2 := fun Γ a _ => ∀ {a'}, Step $env Γ a a' → False)
  (motive_3 := fun Γ a _ => ∀ {a'}, Step $env Γ a a' → False)
  (motive_4 := fun Γ a a₁ _ _ => ∀ {a₂ A}, HeadReduces $env Γ a a₂ A → a₁ = a₂)
  (motive_5 := fun Γ a a₁ A _ => ∀ {a₂ B}, Normalises $env Γ a a₂ B →
    (A = B ∨ ∃ u v, A = .sort u ∧ B = .sort v) → a₁ = a₂ ∧ A = B)
  (motive_6 := fun Γ a a₁ A _ => ∀ {a₂ B}, Neutral $env Γ a a₂ B → a₁ = a₂ ∧ A = B)
  (motive_7 := fun Γ a a₁ A _ => ∀ {a₂ B}, Canonical $env Γ a a₂ B →
    (A = B ∨ ∃ u v, A = .sort u ∧ B = .sort v) → a₁ = a₂ ∧ A = B)
  (motive_8 := fun {_} Γ {_} F {_} fd q q₁ _ => ∀ {q₂}, ChoiceNormalises $env Γ F fd q q₂ → q₁ = q₂))

private theorem detStep {a₁ : Expr ζ ℓ n} {h : E[Γ] ⊢ a ↝ a₁}
    (ih : (det% Step.below E) h) :
    (∀ {a₂}, E[Γ] ⊢ a ↝ a₂ → a₁ = a₂) ∧ (E[Γ] ⊢ a whne → False) := by
  constructor
  · intro a₂ h₂
    cases ih with
    | beta => cases h₂ with | beta => rfl | app h => cases h
    | zeta | delta => cases h₂; rfl
    | app h _ ih =>
      cases h₂ with
      | beta => cases h
      | app h' => rw [ih.1 h']
    | quotIota => cases h₂ with | quotIota => rfl | quotLift h => cases h
    | quotLift h _ ih =>
      cases h₂ with
      | quotIota => cases h
      | quotLift h' => rw [ih.1 h']
    | recr hz h _ ih =>
      cases h₂ with
      | recr _ h' => rw [ih.1 h']
      | iota => cases h
      | eta _ _ hn => exact (ih.2 hn).elim
      | proofStruct _ he | transport he => exact (hz he).elim
    | iota hz =>
      cases h₂ with
      | recr _ h => cases h
      | iota => rfl
      | eta _ _ hn => cases hn
      | proofStruct _ he | transport he => exact (hz he).elim
    | eta h hz hn _ _ _ ih =>
      cases h₂ with
      | recr _ hr => exact (ih hr).elim
      | iota => cases hn
      | @eta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j =>
        obtain rfl := h.ctor_unique j
        rfl
      | proofStruct _ he | transport he => exact (hz he).elim
    | @proofStruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j h hz =>
      cases h₂ with
      | recr he | iota he | eta _ he => exact (he hz).elim
      | @proofStruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
        obtain rfl := h.ctor_unique k
        rfl
      | transport _ hc =>
        obtain rfl := hc.unique j
        exact (hc.nonstruct h).elim
    | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j fs rs _ _ hz hc =>
      cases h₂ with
      | recr he | iota he | eta _ he => exact (he hz).elim
      | @proofStruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k h =>
        obtain rfl := hc.unique k
        exact (hc.nonstruct h).elim
      | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k gs ss =>
        obtain rfl := hc.unique k
        obtain rfl : fs = gs := funext hc.fields.elim
        obtain rfl : rs = ss := funext hc.recursive.elim
        rfl
  · intro hn
    cases ih with
    | beta => cases hn with | app hf => cases hf
    | delta => cases hn with | const h => exact h rfl
    | zeta => cases hn
    | app _ _ ih => cases hn with | app hf => exact ih.2 hf
    | quotLift _ _ ih => cases hn with | quotLift ha => exact ih.2 ha
    | quotIota => cases hn with | quotLift ha => cases ha
    | recr hz _ _ ih =>
      cases hn with
      | recr _ ha => exact ih.2 ha
      | empty he | mismatch he => exact hz he
    | iota hz =>
      cases hn with
      | recr _ ha => cases ha
      | empty he | mismatch he => exact hz he
    | eta h' hz _ hp hr =>
      cases hn with
      | recr _ _ he =>
        rcases he _ h' with ⟨f, hf⟩ | ⟨j, hj⟩
        · exact hp f hf
        · exact hr j hj
      | empty he | mismatch he => exact hz he
    | @proofStruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c h' hz =>
      cases hn with
      | recr he => exact he hz
      | empty _ he => exact he.elim c
      | mismatch _ hc =>
        obtain rfl := hc.unique c
        exact hc.nonstruct h'
    | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs _ js _ hz hc _ _ he _ hi _ hj =>
      cases hn with
      | recr h => exact h hz
      | empty _ h => exact h.elim c
      | @mismatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j gs ks _ _ _ _ hi' hj' he' h =>
        obtain rfl := hc.unique j
        obtain rfl : fs = gs := funext hc.fields.elim
        obtain rfl := he.trans he'.symm
        exact h (funext fun i =>
          (hi i (hi' i) (.inl rfl)).1.symm.trans (hj i (hj' i) (.inl rfl)).1)

private theorem detWHNF {h : E[Γ] ⊢ a whnf} (ih : (det% WHNF.below E) h)
    (hs : E[Γ] ⊢ a ↝ b) : False := by
  cases ih with
  | ne _ _ ih => exact ih hs
  | _ => cases hs

private theorem detWHNE {h : E[Γ] ⊢ a whne} (ih : (det% WHNE.below E) h)
    (hs : E[Γ] ⊢ a ↝ b) : False := by
  cases ih with
  | var => cases hs
  | const hn => cases hs; exact hn rfl
  | app hf _ ih =>
    cases hs with
    | app h => exact ih h
    | beta => cases hf
  | quotLift ha _ ih =>
    cases hs with
    | quotLift h => exact ih h
    | quotIota => cases ha
  | recr hz ha hp _ ih =>
    cases hs with
    | recr _ h => exact ih h
    | iota => cases ha
    | eta h _ _ hn hr =>
      rcases hp _ h with ⟨f, hf⟩ | ⟨j, hj⟩
      · exact hn f hf
      · exact hr j hj
    | proofStruct _ h | transport h => exact hz h
  | empty hz he =>
    cases hs with
    | recr h | iota h | eta _ h => exact h hz
    | @proofStruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => exact he.elim c
    | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => exact he.elim c
  | @mismatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs js is' js' hz hc _ _ he hn _ hi _ hj =>
    cases hs with
    | recr h | iota h | eta _ h => exact h hz
    | @proofStruct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j h =>
      obtain rfl := hc.unique j
      exact hc.nonstruct h
    | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j gs _ ks _ _ _ hi' hj' he' =>
      obtain rfl := hc.unique j
      obtain rfl : fs = gs := funext hc.fields.elim
      obtain rfl := he.trans he'.symm
      exact hn (funext fun i =>
        (hi i (hi' i) (.inl rfl)).1.trans (hj i (hj' i) (.inl rfl)).1.symm)

private theorem detHead {h : E[Γ] ⊢ a ↠ b : A} (ih : (det% HeadReduces.below E) h)
    {c : Expr ζ ℓ n} (h₂ : E[Γ] ⊢ a ↠ c : B) : b = c := by
  cases ih with
  | refl _ _ _ ih =>
    cases h₂ with
    | refl => rfl
    | step hs => exact (ih hs).elim
  | step hs _ _ _ ihs _ ihr =>
    cases h₂ with
    | refl hn =>
      cases hn with
      | ne h => exact (ihs.2 h).elim
      | _ => cases hs
    | step hs' _ hr' =>
      obtain rfl := ihs.1 hs'
      exact ihr hr'

private theorem detNormal {h : E[Γ] ⊢ a ⇓ x : A} (ih : (det% Normalises.below E) h)
    (h₂ : E[Γ] ⊢ a ⇓ y : B) (ht : A = B ∨ ∃ u v, A = .sort u ∧ B = .sort v) :
    x = y ∧ A = B := by
  rcases ht with rfl | ⟨u, v, rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    cases ih with
    | proof _ _ _ _ iht _ ihc =>
      cases h₂ with
      | proof _ ht hc =>
        obtain rfl := iht ht
        rw [(ihc hc (.inl rfl)).1]
      | term hu ht hc =>
        obtain rfl := iht ht
        exact (hu (Expr.sort.inj (ihc hc (.inr ⟨_, _, rfl, rfl⟩)).2.symm)).elim
    | term _ _ _ _ _ _ iht _ ihc _ iha _ ihn =>
      cases h₂ with
      | proof _ ht hc =>
        obtain rfl := iht ht
        have he := Expr.sort.inj (ihc hc (.inr ⟨_, _, rfl, rfl⟩)).2
        contradiction
      | term _ ht _ ha hn =>
        obtain rfl := iht ht
        obtain rfl := iha ha
        exact (ihn hn (.inl rfl)).1
  · have ⟨_, ha, hc⟩ := h₂.type_inv
    cases ih with
    | proof _ ht hn =>
      obtain rfl := ht.sort_inv
      exact (Level.succ_ne_zero u hn.sort_inv.symm).elim
    | term _ ht _ _ _ _ _ _ _ _ iha _ ihn =>
      obtain rfl := ht.sort_inv
      obtain rfl := iha ha
      exact ihn hc (.inr ⟨_, _, rfl, rfl⟩)

private theorem detNeutral {a₁ a₂ : Form E ℓ n .neutral} {h : E[Γ] ⊢ a ⇓ₙₑ a₁ : A}
    (ih : (det% Neutral.below E) h) (h₂ : E[Γ] ⊢ a ⇓ₙₑ a₂ : B) :
    a₁ = a₂ ∧ A = B := by
  cases ih with
  | var | const => cases h₂; exact ⟨rfl, rfl⟩
  | app _ _ _ _ _ ihf _ iht _ iha =>
    cases h₂ with
    | app hf ht ha =>
      obtain ⟨rfl, rfl⟩ := ihf hf
      obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (iht ht)
      rw [(iha ha (.inl rfl)).1]
      exact ⟨rfl, rfl⟩
  | quotLift _ _ _ _ _ _ _ _ ihα _ ihr _ ihβ _ ihf _ ihh _ iha =>
    cases h₂ with
    | quotLift hα hr hβ hf hh ha =>
      rw [(ihα hα (.inl rfl)).1, (ihr hr (.inl rfl)).1, (ihβ hβ (.inl rfl)).1,
        (ihf hf (.inl rfl)).1, (ihh hh (.inl rfl)).1, (iha ha).1]
      exact ⟨rfl, rfl⟩
  | @proj _ _ _ η _ _ ls _ ps as _ _ _ _ _ _ _ _ a _ _ _ _ hs
      _ _ _ _ _ _ he _ ihp _ ihas _ iha =>
    cases h₂ with
    | recr _ _ _ hn => exact (hn _ hs).elim
    | @projRecursive _ _ _ _ _ c' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he' =>
      obtain rfl := hs.ctor_unique c'
      exact (proj_ne_projRecursive (a₀ := ⟨η, ls, ps, as⟩) hs _ _ (he.symm.trans he')).elim
    | @proj _ _ _ _ _ c' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp has ha _ _ he' =>
      obtain rfl := hs.ctor_unique c'
      obtain rfl := proj_injective (a₀ := ⟨η, ls, ps, as⟩) hs a (he.symm.trans he')
      rw [funext fun p => (ihp p (hp p) (.inl rfl)).1,
        funext fun i => (ihas i (has i) (.inl rfl)).1, (iha ha).1]
      exact ⟨rfl, rfl⟩
  | @projRecursive _ _ _ η _ _ ls _ ps as _ _ _ _ _ _ _ _ a _ _ _ _ hs
      _ _ _ _ _ _ he _ ihp _ ihas _ iha =>
    cases h₂ with
    | recr _ _ _ hn => exact (hn _ hs).elim
    | @proj _ _ _ _ _ c' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he' =>
      obtain rfl := hs.ctor_unique c'
      exact (proj_ne_projRecursive (a₀ := ⟨η, ls, ps, as⟩) hs _ _ (he'.symm.trans he)).elim
    | @projRecursive _ _ _ _ _ c' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp has ha _ _ he' =>
      obtain rfl := hs.ctor_unique c'
      obtain rfl := projRecursive_injective (a₀ := ⟨η, ls, ps, as⟩) hs a (he.symm.trans he')
      rw [funext fun p => (ihp p (hp p) (.inl rfl)).1,
        funext fun i => (ihas i (has i) (.inl rfl)).1, (iha ha).1]
      exact ⟨rfl, rfl⟩
  | recr _ _ _ hn =>
    rename_i _ ihp _ ihas _ ihpred _ ihsection _ ihm _ ihc _ ihq _ ihi _ iha
    cases h₂ with
    | proj hs | projRecursive hs => exact (hn _ hs).elim
    | recr _ _ _ _ hp has hpred hsection hm hc hq hi ha =>
      rw [funext fun p => (ihp p (hp p) (.inl rfl)).1,
        funext fun i => (ihas i (has i) (.inl rfl)).1,
        funext fun i => (ihpred i (hpred i) (.inl rfl)).1,
        funext fun i => (ihsection i (hsection i) (.inl rfl)).1,
        funext fun t => (ihm t (hm t) (.inl rfl)).1,
        funext₂ fun t j => (ihc t j (hc t j) (.inl rfl)).1,
        funext₃ fun t c j => ihq t c j (hq t c j),
        funext fun i => (ihi i (hi i) (.inl rfl)).1, (iha ha (.inl rfl)).1]
      exact ⟨rfl, rfl⟩

private theorem detCanonical {h : E[Γ] ⊢ a ⇓ᵥ x : A} (ih : (det% Canonical.below E) h)
    (h₂ : E[Γ] ⊢ a ⇓ᵥ y : B) (ht : A = B ∨ ∃ u v, A = .sort u ∧ B = .sort v) :
    x = y ∧ A = B := by
  cases ih with
  | sort =>
    cases h₂ with
    | sort => exact ⟨rfl, rfl⟩
    | ne _ _ _ hn => cases hn
    | _ => simp at ht
  | pi _ _ _ iha _ ihb =>
    cases h₂ with
    | pi ha hb =>
      have ⟨ea, hu⟩ := iha ha (.inr ⟨_, _, rfl, rfl⟩)
      have ⟨eb, hv⟩ := ihb hb (.inr ⟨_, _, rfl, rfl⟩)
      rw [ea, eb, Expr.sort.inj hu, Expr.sort.inj hv]
      exact ⟨rfl, rfl⟩
    | ne _ _ _ hn => cases hn
    | _ => simp at ht
  | lam _ _ _ _ _ _ _ iha _ ihb =>
    rcases ht with rfl | ⟨_, _, he, _⟩
    · cases h₂ with
      | lam _ _ ha hb =>
        rw [(iha ha (.inr ⟨_, _, rfl, rfl⟩)).1, (ihb hb (.inl rfl)).1]
        exact ⟨rfl, rfl⟩
      | ne _ hn => exact (hn _ _ rfl).elim
    · cases he
  | quot _ _ _ ihα _ ihr =>
    cases h₂ with
    | quot hα hr =>
      rw [(ihα hα (.inl rfl)).1, (ihr hr (.inl rfl)).1]
      exact ⟨rfl, rfl⟩
    | ne _ _ _ hn => cases hn
    | _ => simp at ht
  | quotMk _ _ _ _ _ ihα _ ihr _ iha =>
    rcases ht with rfl | ⟨_, _, he, _⟩
    · cases h₂ with
      | quotMk hα hr ha =>
        rw [(ihα hα (.inl rfl)).1, (ihr hr (.inl rfl)).1, (iha ha (.inl rfl)).1]
        exact ⟨rfl, rfl⟩
      | ne _ _ _ hn => cases hn
    · cases he
  | ind _ _ _ _ ihp _ ihas _ ihi =>
    cases h₂ with
    | ind hp has hi =>
      rw [funext fun p => (ihp p (hp p) (.inl rfl)).1,
        funext fun i => (ihas i (has i) (.inl rfl)).1,
        funext fun i => (ihi i (hi i) (.inl rfl)).1]
      exact ⟨rfl, rfl⟩
    | ne _ _ _ hn => cases hn
    | _ => simp at ht
  | ctor _ hn _ _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
    rcases ht with rfl | ⟨_, _, he, _⟩
    · cases h₂ with
      | ctor _ _ _ hp has hf hr =>
        rw [funext fun p => (ihp p (hp p) (.inl rfl)).1,
          funext fun i => (ihas i (has i) (.inl rfl)).1,
          funext fun f => (ihf f (hf f) (.inl rfl)).1,
          funext fun r => (ihr r (hr r) (.inl rfl)).1]
        exact ⟨rfl, rfl⟩
      | eta hs => exact (hn _ hs).elim
      | ne _ _ _ ha => cases ha
    · cases he
  | eta hs _ _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
    rcases ht with rfl | ⟨_, _, he, _⟩
    · cases h₂ with
      | ctor _ hn => exact (hn _ hs).elim
      | @eta _ _ _ _ _ j _ _ _ _ _ _ _ _ _ _ _ _ _ hp has hf hr =>
        obtain rfl := hs.ctor_unique j
        rw [funext fun p => (ihp p (hp p) (.inl rfl)).1,
          funext fun i => (ihas i (has i) (.inl rfl)).1,
          funext fun f => (ihf f (hf f) (.inl rfl)).1,
          funext fun j => (ihr j (hr j) (.inl rfl)).1]
        exact ⟨rfl, rfl⟩
      | ne _ _ hn => exact (hn _ _ _ _ _ _ _ rfl hs).elim
    · cases he
  | ne _ hp hs hn _ _ hl _ _ _ _ _ iha _ ihl =>
    cases h₂ with
    | sort | pi | quot | quotMk | ind | ctor => cases hn
    | lam =>
      rcases ht with rfl | ⟨_, _, _, he⟩
      · exact (hp _ _ rfl).elim
      · cases he
    | eta h' =>
      rcases ht with rfl | ⟨_, _, _, he⟩
      · exact (hs _ _ _ _ _ _ _ rfl h').elim
      · cases he
    | ne _ _ _ _ ha _ hl' =>
      obtain ⟨rfl, rfl⟩ := iha ha
      refine ⟨rfl, ?_⟩
      rcases ht with he | ⟨u, v, rfl, rfl⟩
      · exact he
      · exact ihl u rfl (hl' v rfl)

private theorem detChoice {ι : IndSig} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
    {q₁ q₂ : Form.Choice E ℓ n d} {h : ChoiceNormalises E Γ F fd q q₁}
    (ih : (det% ChoiceNormalises.below E) h) (h₂ : ChoiceNormalises E Γ F fd q q₂) :
    q₁ = q₂ := by
  cases ih with
  | skip | leaf | input => cases h₂; rfl
  | pi _ _ ih =>
    cases h₂ with
    | pi h₂ => rw [ih h₂]
  | nested _ _ _ _ _ _ ihm _ ihc _ ihq _ ihe =>
    cases h₂ with
    | nested _ hm hc hq he =>
      rw [funext fun s => (ihm s (hm s) (.inl rfl)).1,
        funext₂ fun s c => (ihc s c (hc s c) (.inl rfl)).1,
        funext₃ fun s c j => ihq s c j (hq s c j),
        funext fun i => ihe i (he i)]

local macro "determinism% " r:term:max env:term:max h:term:max : term =>
  `((det% $r $env) $h
    (fun _ _ _ _ ih => detStep ih)
    (fun {_} _ _ _ ih {_} hs => detWHNF ih hs)
    (fun {_} _ _ _ ih {_} hs => detWHNE ih hs)
    (fun {_} _ _ _ _ _ ih {_ _} h₂ => detHead ih h₂)
    (fun {_} _ _ _ _ _ ih {_ _} h₂ ht => detNormal ih h₂ ht)
    (fun {_} _ _ _ _ _ ih {_ _} h₂ => detNeutral ih h₂)
    (fun {_} _ _ _ _ _ ih {_ _} h₂ ht => detCanonical ih h₂ ht)
    (fun {_} _ {_} _ {_} _ _ _ _ ih {_} h₂ => detChoice ih h₂))

theorem Step.unique {c : Expr ζ ℓ n} (h₁ : E[Γ] ⊢ a ↝ b) (h₂ : E[Γ] ⊢ a ↝ c) : b = c :=
  (determinism% Step.brecOn E h₁).1 h₂

theorem WHNF.not_step (h : E[Γ] ⊢ a whnf) (hs : E[Γ] ⊢ a ↝ b) : False :=
  (determinism% WHNF.brecOn E h) hs

theorem WHNE.not_step (h : E[Γ] ⊢ a whne) (hs : E[Γ] ⊢ a ↝ b) : False :=
  (determinism% WHNE.brecOn E h) hs

theorem HeadReduces.unique {c : Expr ζ ℓ n} (h₁ : E[Γ] ⊢ a ↠ b : A) (h₂ : E[Γ] ⊢ a ↠ c : B) :
    b = c :=
  (determinism% HeadReduces.brecOn E h₁) h₂

theorem Normalises.unique (h₁ : E[Γ] ⊢ a ⇓ x : A) (h₂ : E[Γ] ⊢ a ⇓ y : A) : x = y :=
  ((determinism% Normalises.brecOn E h₁) h₂ (.inl rfl)).1

theorem Normalises.level_unique (h₁ : E[Γ] ⊢ a ⇓ x : .sort u) (h₂ : E[Γ] ⊢ a ⇓ y : .sort v) :
    u = v :=
  Expr.sort.inj ((determinism% Normalises.brecOn E h₁) h₂ (.inr ⟨u, v, rfl, rfl⟩)).2

theorem Neutral.unique {a₁ a₂ : Form E ℓ n .neutral}
    (h₁ : E[Γ] ⊢ a ⇓ₙₑ a₁ : A) (h₂ : E[Γ] ⊢ a ⇓ₙₑ a₂ : B) : a₁ = a₂ :=
  ((determinism% Neutral.brecOn E h₁) h₂).1

theorem Neutral.type_unique {a₁ a₂ : Form E ℓ n .neutral}
    (h₁ : E[Γ] ⊢ a ⇓ₙₑ a₁ : A) (h₂ : E[Γ] ⊢ a ⇓ₙₑ a₂ : B) : A = B :=
  ((determinism% Neutral.brecOn E h₁) h₂).2

theorem Canonical.unique (h₁ : E[Γ] ⊢ a ⇓ᵥ x : A) (h₂ : E[Γ] ⊢ a ⇓ᵥ y : A) : x = y :=
  ((determinism% Canonical.brecOn E h₁) h₂ (.inl rfl)).1

theorem ChoiceNormalises.unique {ι : IndSig} {F : Eliminator ζ ℓ n ι}
    {d : FieldSig ι.toIndArity} {fd : RecField ζ ℓ n d} {q : FieldElim ζ ℓ n d}
    {q₁ q₂ : Form.Choice E ℓ n d}
    (h₁ : ChoiceNormalises E Γ F fd q q₁) (h₂ : ChoiceNormalises E Γ F fd q q₂) : q₁ = q₂ :=
  (determinism% ChoiceNormalises.brecOn E h₁) h₂

end

theorem reduct_unique {c : Expr ζ ℓ n} (hr : Relation.ReflTransGen (Step E Γ) a b)
    (hn : E[Γ] ⊢ b whnf) (hs : Relation.ReflTransGen (Step E Γ) a c) (hm : E[Γ] ⊢ c whnf) :
    b = c := by
  have hu : Relator.RightUnique (Step E Γ) := fun {_ _ _} h h' => Step.unique h h'
  rcases Relation.ReflTransGen.total_of_right_unique hu hr hs with h | h
  · rcases h.cases_head with he | ⟨_, ht, _⟩
    · exact he
    · exact (hn.not_step ht).elim
  · rcases h.cases_head with he | ⟨_, ht, _⟩
    · exact he.symm
    · exact (hm.not_step ht).elim

theorem HeadReduces.reduct (h : E[Γ] ⊢ a ↠ b : A) :
    Relation.ReflTransGen (Step E Γ) a b ∧ E[Γ] ⊢ b whnf := by
  induction h using HeadReduces.induction with
  | refl hn => exact ⟨.refl, hn⟩
  | step hs _ _ ih => exact ⟨.head hs ih.1, ih.2⟩

theorem HeadReduces.conv (h : E[Γ] ⊢ a ↠ b : A) (ht : E[Γ] ⊢ A ≡ B typ) :
    E[Γ] ⊢ a ↠ b : B := by
  induction h using HeadReduces.induction with
  | refl hn ha => exact .refl hn (ht.conv ha)
  | step hs he _ ih => exact .step hs (ht.conv he) (ih ht)

theorem HeadReduces.tail {a₀ : Expr ζ ℓ n} (h : E[Γ] ⊢ a ↠ a₀ : A)
    (hs : Relation.ReflTransGen (Step E Γ) a b) : E[Γ] ⊢ b ↠ a₀ : A := by
  induction hs with
  | refl => exact h
  | tail _ hs ih =>
    cases ih with
    | refl hn => exact (hn.not_step hs).elim
    | step hs' _ hr =>
      obtain rfl := hs.unique hs'
      exact hr

theorem Normalises.tail (h : E[Γ] ⊢ a ⇓ x : A) (hs : Relation.ReflTransGen (Step E Γ) a b)
    (hb : E[Γ] ⊢ b : A) : E[Γ] ⊢ b ⇓ x : A := by
  cases h with
  | proof _ ht hc => exact .proof hb ht hc
  | term hu ht hc ha hn => exact .term hu ht hc (ha.tail hs) hn

theorem normal_type (ha : E[Γ] ⊢ a : .sort u) (hw : E[Γ] ⊢ a whnf)
    (hx : E[Γ] ⊢ a ⇓ᵥ x : .sort u) : E[Γ] ⊢ a ⇓ x : .sort u :=
  (HeadReduces.refl hw ha).normal_type hx

theorem Normalises.canonical_type (hw : E[Γ] ⊢ a whnf) (h : E[Γ] ⊢ a ⇓ x : .sort u) :
    E[Γ] ⊢ a ⇓ᵥ x : .sort u := by
  have ⟨_, hr, hc⟩ := h.type_inv
  rwa [hr.unique (.refl hw h.typed)] at hc

theorem Normalises.canonical (ht : E[Γ] ⊢ A whnf) (hw : E[Γ] ⊢ a whnf)
    (hu : ∀ {u y}, E[Γ] ⊢ A ⇓ y : .sort u → u ≠ .zero)
    (h : E[Γ] ⊢ a ⇓ x : A) : E[Γ] ⊢ a ⇓ᵥ x : A := by
  cases h with
  | proof _ hr hc => exact (hu (hr.normal_type hc) rfl).elim
  | term _ hr _ ha hc =>
    obtain rfl := hr.unique (.refl ht hr.defeq.left)
    rwa [ha.unique (.refl hw ha.defeq.left)] at hc

theorem normal_sort (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (u : Level ℓ) :
    E[Γ] ⊢ .sort u ⇓ .sort u : .sort (.succ u) :=
  normal_type .sortDF .sort .sort

theorem normal_ind {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {ps' : Fin ι.nparams → Form E ℓ n .normal}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {as' : (i : Fin ι.nnestables) → Form E ℓ (n + ι.arity i) .normal}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} {is' : Fin (ι.nindices s) → Form E ℓ n .normal}
    (hp : ∀ p, E[Γ] ⊢ ps p ⇓ ps' p : (E.get η).block.paramType ls ps p)
    (has : ∀ i, E[Γ ++ (E.get η).block.inputTele ls ps i] ⊢ as i ⇓ as' i :
      .sort ((E.get η).block.inputLevels i){ls})
    (hi : ∀ i, E[Γ] ⊢ is i ⇓ is' i : (E.get η).block.indexType ls s ps is i) :
    E[Γ] ⊢ .ind η s ls ps as is ⇓ .ind η s ls ps' as' is' : .sort (E.get η).block.level{ls} :=
  normal_type (.indDF (a₁ := ⟨η, ls, ps, as⟩) (a₂ := ⟨η, ls, ps, as⟩) rfl rfl
    (fun p => (hp p).typed) (fun i => (has i).typed) (fun i => (hi i).typed))
    .ind (.ind hp has hi)

theorem Normalises.ind_inv {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    (h : E[Γ] ⊢ .ind η s ls ps as is ⇓ x : .sort u) :
    u = (E.get η).block.level{ls} ∧ ∃ ps' as' is', x = .ind η s ls ps' as' is' := by
  cases h.canonical_type .ind with
  | ind => exact ⟨rfl, _, _, _, rfl⟩
  | ne _ _ _ hn => cases hn

theorem Normalises.ind_ne {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {as : (i : Fin ι.nnestables) → Expr ζ ℓ (n + ι.arity i)}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n}
    (hz : (E.get η).block.level{ls} ≠ .zero)
    (hs : ∀ c, ¬(E.get η).block.IsStructure E s c)
    (hw : E[Γ] ⊢ a whne) (ha : E[Γ] ⊢ a ⇓ x : .ind η s ls ps as is) :
    ∃ z, x = .ne z := by
  cases ha.canonical .ind (.ne hw) (fun h => h.ind_inv.1.symm ▸ hz) with
  | ne => exact ⟨_, rfl⟩
  | ctor => cases hw
  | eta h => exact (hs _ h).elim

theorem normal_forallE {C : Expr ζ ℓ (n + 1)}
    {A' : Form E ℓ n .normal} {C' : Form E ℓ (n + 1) .normal}
    (ha : E[Γ] ⊢ A ⇓ A' : .sort u) (hc : E[Γ.snoc A] ⊢ C ⇓ C' : .sort v) :
    E[Γ] ⊢ .forallE A C ⇓ .forallE A' C' : .sort (.imax u v) :=
  normal_type (.forallEDF ha.typed hc.typed hc.typed) .pi (.pi ha hc)

theorem forallE_inv {C : Expr ζ ℓ (n + 1)}
    (h : E[Γ] ⊢ .forallE A C ⇓ x : .sort u) :
    ∃ A' C' v w, (E[Γ] ⊢ A ⇓ A' : .sort v) ∧ (E[Γ.snoc A] ⊢ C ⇓ C' : .sort w) ∧
      x = .forallE A' C' := by
  cases h.canonical_type .pi with
  | pi hd hc => exact ⟨_, _, _, _, hd, hc, rfl⟩
  | ne _ _ _ hn => cases hn

theorem Normalises.pi_ne_zero {Δ : Ctx ζ ℓ n m} {B : Expr ζ ℓ m}
    (hb : ∀ {Γ : Ctx ζ ℓ 0 m} {x v}, E[Γ] ⊢ B ⇓ x : .sort v → v ≠ .zero)
    (h : E[Γ] ⊢ Δ.pi B ⇓ x : .sort u) : u ≠ .zero := by
  induction Δ with
  | nil => exact hb h
  | snoc Δ A ih =>
    refine ih (B := .forallE A B) ?_ h
    intro Γ x v hπ
    have ⟨_, _, _, _, hd, hc, _⟩ := forallE_inv hπ
    obtain rfl := hπ.level_unique (normal_forallE hd hc)
    exact (Level.imax_eq_zero_iff _ _).not.mpr (hb hc)

end Metalean.Normalisation
