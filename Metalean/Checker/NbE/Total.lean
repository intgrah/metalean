/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Checker.NbE.Semantics
public import Metalean.Normalisation.Reification

@[expose] public section

namespace Metalean.Checker.NbE

open Normalisation Request
open Demand (now later collect Returns)
open Shared.Redex (select_yes select_no projStep stuckRecr)
open scoped Shared.Redex

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {a b A T : Expr ζ ℓ n} {x : Nf E ℓ n} {z : Neu E ℓ n}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {u : Level ℓ} {F : Eliminator ζ ℓ n ι}

abbrev Runs {α : Type} (p : Demand (Request E ℓ) α) (a : α) := Returns Request.body p a

theorem Demand.Returns.first {α β : Type} {q : Request E ℓ (α × β)} {a : α} {b : β}
    (h : Runs (Request.body q) (a, b)) : Runs (Request.first q) (fun _ => a) :=
  .bind h.later .pure

theorem Demand.Returns.yes {α : Type} {r : Prop} [Decidable r]
    {p₁ p₂ : Demand (Request E ℓ) α} {a : α} (hr : r) (h : Runs p₁ a) :
    Runs (if r then p₁ else p₂) a := by simpa [hr]

theorem Demand.Returns.no {α : Type} {r : Prop} [Decidable r]
    {p₁ p₂ : Demand (Request E ℓ) α} {a : α} (hr : ¬r) (h : Runs p₂ a) :
    Runs (if r then p₁ else p₂) a := by simpa [hr]

private theorem notStructure (h : SingletonCase E η c) :
    ∀ j, ¬IsStructure ι s j := by
  intro j
  rw [h.unique j]
  exact h.nonstruct

private theorem dataMajor_ne (h : E[Γ] ⊢ a whne) :
    dataMajor (E := E) s F a = pure (stuckRecr E s F a) := by
  cases h <;> rfl

private theorem sortOf_ne (h : E[Γ] ⊢ a whne)
    (hn : Runs (E := E) (Request.body (.neutral Γ a)) (observe z, T))
    (ht : Runs (E := E) (Request.body (.head Γ T)) (.sort u)) :
    Runs (E := E) (sortOf Γ a) (observe (.ne z), u) := by
  cases h <;> exact .bind hn.now (.bind ht.now .pure)

private theorem data_ne (h : E[Γ] ⊢ a whne)
    (hn : Runs (E := E) (Request.body (.neutral Γ a)) (observe z, T)) :
    Runs (E := E) (data Γ a) (observe (.ne z)) := by
  cases h <;> exact .bind hn.first .pure

private theorem atType_ne (h : E[Γ] ⊢ a whne)
    (hp : ∀ D C, A ≠ Expr.forallE D C)
    (hs : ∀ {ι} (η : Head ζ (.inductive ι)) s ls ps as is c,
      A = .ind η s ls ps as is → ¬IsStructure ι s c)
    (hn : Runs (E := E) (Request.body (.neutral Γ a)) (observe z, T))
    (ht : ∀ u, A = .sort u → Runs (E := E) (Request.body (.head Γ T)) (.sort u)) :
    Runs (E := E) (atType Γ a A) (observe (.ne z)) := by
  cases A with
  | sort u => exact .bind (sortOf_ne h hn (ht u rfl)) .pure
  | forallE => exact (hp _ _ rfl).elim
  | ind => rw [atType, select_no (fun c => hs _ _ _ _ _ _ c rfl)]; exact data_ne h hn
  | _ => exact data_ne h hn

private theorem atType_sort (h : Runs (E := E) (sortOf Γ a) (observe x, u)) :
    Runs (E := E) (atType Γ a (.sort u)) (observe x) ∧
    ∀ v, Expr.sort u = (Expr.sort v : Expr ζ ℓ n) → Runs (E := E) (sortOf Γ a) (observe x, v) := by
  refine ⟨.bind h .pure, fun v he => ?_⟩
  cases he
  exact h

theorem total (h : E[Γ] ⊢ a ⇓ x : A) :
    Runs (E := E) (Request.body (.term Γ a A)) (observe x) ∧
    ∀ u, A = .sort u →
    ∃ b, (E[Γ] ⊢ a ↠ b : .sort u) ∧ Runs (E := E) (Request.body (.head Γ a)) b ∧
      Runs (E := E) (Request.body (.type Γ a)) (observe x, u) := by
  induction n, Γ, a, x, A, h using Normalises.brecOn
    (motive_1 := fun Γ a b _ => Runs (Request.step E Γ a) (some b))
    (motive_2 := fun Γ a _ => Runs (Request.step E Γ a) none)
    (motive_3 := fun Γ a _ => Runs (Request.step E Γ a) none)
    (motive_4 := fun Γ a b _ _ => Runs (E := E) (Request.body (.head Γ a)) b)
    (motive_6 := fun Γ a z A _ => Runs (E := E) (Request.body (.neutral Γ a)) (observe z, A))
    (motive_7 := fun Γ a x A _ => Runs (E := E) (atType Γ a A) (observe x) ∧
      ∀ u, A = .sort u → Runs (E := E) (sortOf Γ a) (observe x, u))
    (motive_8 := fun {_} Γ {_} F {_} fd q x _ =>
      Runs (E := E) (Request.body (.choice Γ F fd q)) (observeChoice x)) with
  | F_1 Γ a b h ih =>
    cases ih with
    | beta | zeta | quotIota => exact .pure
    | delta => rw [Request.step, Expr.subst_closed]; exact .pure
    | app _ _ ih | quotLift _ _ ih | proj _ _ ih => exact .bind ih .pure
    | projCtor hf =>
      cases hf
      refine .bind .pure ?_
      simp [projStep]
      exact .pure
    | recr hz _ _ ih => exact .no hz (.bind ih .pure)
    | iota hz =>
      refine .no hz (.bind .pure ?_)
      simp [dataMajor]
      exact .pure
    | eta hs hz hn _ ihn =>
      refine .no hz (.bind ihn ?_)
      rw [dataMajor_ne hn, stuckRecr, select_yes hs (fun c _ => hs.ctor_unique c)]
      exact .pure
    | proofStruct hs hz =>
      refine .yes hz ?_
      rw [proofMajor, select_yes hs (fun c _ => hs.ctor_unique c)]
      exact .pure
    | @transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs rs js _ hz hc _ _ he _ ihi _ ihj =>
      subst js
      obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
      obtain rfl : rs = hc.recursive.elim := funext hc.recursive.elim
      refine .yes hz ?_
      rw [proofMajor, select_no (notStructure hc), select_yes hc (fun j _ => hc.unique j)]
      refine .bind (.collect fun i => (ihi i).1) (.bind (.collect fun i => (ihj i).1) ?_)
      rw [ite_eq_left rfl]
      exact .pure
  | F_2 Γ a h ih =>
    cases ih with
    | ne _ _ ih => exact ih
    | sort | pi | lam | ind | ctor | quot | quotMk => exact .pure
  | F_3 Γ a h ih =>
    cases ih with
    | var => exact .pure
    | @const _ _ kind _ _ _ hn =>
      cases kind with
      | «def» => exact (hn rfl).elim
      | «axiom» | «opaque» => exact .pure
    | app hn _ ih | quotLift hn _ ih | proj hn _ ih =>
      exact .bind ih (by cases hn <;> exact .pure)
    | recr hz hn hs _ ih =>
      refine .no hz (.bind ih ?_)
      rw [dataMajor_ne hn, stuckRecr, select_no hs]
      exact .pure
    | empty hz he =>
      refine .yes hz ?_
      rw [proofMajor, select_no (fun i _ => he.elim i), select_no (fun i _ => he.elim i)]
      exact .pure
    | @mismatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c fs js is' js' hz hc _ _ he hn _ ihi _ ihj =>
      subst js
      obtain rfl : fs = hc.fields.elim := funext hc.fields.elim
      refine .yes hz ?_
      rw [proofMajor, select_no (notStructure hc), select_yes hc (fun j _ => hc.unique j)]
      refine .bind (.collect fun i => (ihi i).1) (.bind (.collect fun i => (ihj i).1) ?_)
      rw [ite_eq_right (show (fun i => observe (is' i)) ≠ (fun i => observe (js' i)) from
        fun he => hn (funext fun i => observe_injective (congrFun he i)))]
      exact .pure
  | F_4 Γ a b A h ih =>
    cases ih with
    | refl _ _ _ ih => exact .bind ih .pure
    | step _ _ _ _ ihs _ ihr => exact .bind ihs ihr.now
  | F_5 Γ a x A h ih =>
    cases ih with
    | proof _ ht hc _ iht _ ihc =>
      refine ⟨.bind iht.now (.bind (ihc.2 .zero rfl) ?_), fun u he => ?_⟩
      · dsimp only
        rw [ite_eq_left rfl]
        exact .pure
      · cases he
        exact (Level.succ_ne_zero u ((ht.normal_type hc).level_unique (normal_sort E Γ u)).symm).elim
    | term hu ht _ ha _ _ iht _ ihc _ iha _ ihn =>
      refine ⟨.bind iht.now (.bind (ihc.2 _ rfl) ?_), fun u he => ?_⟩
      · dsimp only
        rw [ite_eq_right hu]
        exact .bind iha.now ihn.1
      · cases he
        obtain rfl := ht.unique (.refl .sort .sortDF)
        exact ⟨_, ha, iha, .bind iha.now (ihn.2 u rfl)⟩
  | F_6 Γ a z A h ih =>
    cases ih with
    | var => exact .pure
    | @const _ _ kind _ _ _ hn _ =>
      cases kind with
      | «def» => exact (hn rfl).elim
      | «axiom» | «opaque» =>
        rw [← Expr.subst_closed _ Fin.elim0]
        exact .pure
    | app _ _ _ _ _ ihf _ iht _ iha =>
      exact .bind ihf.now (.bind iht.now (.bind iha.1.later .pure))
    | quotLift _ _ _ _ _ _ _ _ ihα _ ihr _ ihβ _ ihf _ ihh _ iha =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      have ⟨_, _, _, hβ⟩ := ihβ.2 _ rfl
      exact .bind hα.first (.bind ihr.1.later (.bind hβ.first (.bind ihf.1.later
        (.bind ihh.1.later (.bind iha.first .pure)))))
    | proj hs hf _ _ _ _ iha _ iht =>
      cases hf
      refine .bind iha.now (.bind iht.now ?_)
      simp only [select_yes hs (fun c _ => hs.ctor_unique c), CtorSig.field?_index]
      exact .pure
    | recr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihP _ ihsec _ ihm _ ihc _ ihq _ ihi _ iha =>
      exact .bind (.collect fun p => (ihp p).1) (.bind (.collect fun i => (ihas i).1)
        (.bind (.collect fun i => (ihP i).1) (.bind (.collect fun i => (ihsec i).1)
          (.bind (.bind (.collect fun t => (ihm t).1) (.bind (.mapM fun t => .collect fun c => (ihc t c).1)
            (.bind (.mapM fun t => .mapM fun c => .collect fun j => ihq t c j) .pure)))
            (.bind (.collect fun i => (ihi i).1) (.bind iha.1.later .pure))))))
  | F_7 Γ a x A h ih =>
    cases ih with
    | sort => exact atType_sort .pure
    | pi _ _ _ ihd _ ihc =>
      have ⟨_, _, _, hd⟩ := ihd.2 _ rfl
      have ⟨_, _, _, hc⟩ := ihc.2 _ rfl
      exact atType_sort (.bind hd.now (.bind hc.now .pure))
    | lam _ _ _ _ _ _ _ ihd _ ihb =>
      have ⟨_, _, _, hd⟩ := ihd.2 _ rfl
      exact ⟨.bind hd.first (.bind ihb.1.later .pure), fun _ h => nomatch h⟩
    | quot _ _ _ ihα _ ihr =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      exact atType_sort (.bind hα.first (.bind ihr.1.later .pure))
    | quotMk _ _ _ _ _ ihα _ ihr _ iha =>
      have ⟨_, _, _, hα⟩ := ihα.2 _ rfl
      exact ⟨.bind hα.first (.bind ihr.1.later (.bind iha.1.later .pure)), fun _ h => nomatch h⟩
    | ind _ _ _ _ ihp _ ihas _ ihi =>
      exact atType_sort (.bind (.collect fun p => (ihp p).1) (.bind (.collect fun i => (ihas i).1)
        (.bind (.collect fun i => (ihi i).1) .pure)))
    | ctor _ hn _ _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
      refine ⟨?_, fun _ h => nomatch h⟩
      rw [atType, select_no hn]
      exact .bind (.collect fun p => (ihp p).1) (.bind (.collect fun i => (ihas i).1)
        (.bind (.collect fun f => (ihf f).1) (.bind (.collect fun r => (ihr r).1) .pure)))
    | eta hs _ _ _ _ _ _ _ _ _ _ ihp _ ihas _ ihf _ ihr =>
      refine ⟨?_, fun _ h => nomatch h⟩
      rw [atType, select_yes hs (fun c _ => hs.ctor_unique c)]
      exact .bind (.collect fun p => (ihp p).1) (.bind (.collect fun i => (ihas i).1)
        (.bind (.collect fun f => (ihf f).1) (.bind (.collect fun r => (ihr r).1) .pure)))
    | ne _ hp hs hn _ _ _ _ _ _ _ _ iha _ ihl =>
      exact ⟨atType_ne hn hp hs iha ihl, fun u he => sortOf_ne hn iha (ihl u he)⟩
  | F_8 Γ F fd q x h ih =>
    cases ih with
    | skip | leaf | input => exact .pure
    | pi _ _ ih => exact .bind ih.later .pure
    | nested _ _ _ _ _ _ ihm _ ihc _ ihq _ ihe =>
      exact .bind (.bind (.collect fun s => (ihm s).1) (.bind (.mapM fun s => .collect fun c => (ihc s c).1)
        (.bind (.mapM fun s => .mapM fun c => .collect fun j => ihq s c j) .pure))) (.bind (.collect ihe) .pure)

def head (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    {T // (E[Γ] ⊢ t ≡ T typ) ∧ E[Γ] ⊢ T whnf} :=
  have hs (u : Level ℓ) (h : E[Γ] ⊢ t : .sort u) :=
    (total (computes hE hΓ h)).2 u rfl
  let r := Demand.run Request.body (Request.body (E := E) (.head Γ t)) (by
    have ⟨u, h⟩ := ht
    have ⟨_, _, hr, _⟩ := hs u h
    exact ⟨_, hr⟩)
  ⟨r.val, by
    have ⟨u, h⟩ := ht
    have ⟨_, he, hr, _⟩ := hs u h
    rw [r.property.unique hr]
    exact ⟨.ofDefEq he.defeq, he.reduct.2⟩⟩

def sampleType (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (t : Expr ζ ℓ n) (ht : E[Γ] ⊢ t typ) :
    {v // v = observe (reify E Γ t)} :=
  have hs (u : Level ℓ) (h : E[Γ] ⊢ t : .sort u) :=
    (total (computes hE hΓ h)).2 u rfl
  let r := Demand.run Request.body (Request.body (E := E) (.type Γ t)) (by
    have ⟨u, h⟩ := ht
    have ⟨_, _, _, hr⟩ := hs u h
    exact ⟨_, hr⟩)
  ⟨r.val.1, by
    have ⟨u, h⟩ := ht
    have ⟨_, _, _, hr⟩ := hs u h
    exact congrArg Prod.fst (r.property.unique hr)⟩

def sampleTerm (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) (a A : Expr ζ ℓ n) (ha : E[Γ] ⊢ a : A) :
    {v // v = observe (reify E Γ a)} :=
  have h := (total (computes hE hΓ ha)).1
  let r := Demand.run Request.body (Request.body (E := E) (.term Γ a A)) ⟨_, h⟩
  ⟨r.val, r.property.unique h⟩

def decideObservations {P : Prop} (h : P ↔ reify E Γ a = reify E Γ b)
    (v₁ : {v // v = observe (reify E Γ a)}) (v₂ : {v // v = observe (reify E Γ b)}) :
    Decidable P :=
  decidable_of_iff (v₁.val = v₂.val) (by rw [v₁.property, v₂.property, observe_injective.eq_iff]; exact h.symm)

end Metalean.Checker.NbE
