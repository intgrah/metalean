/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Model.AccessibleElimination
public import Metalean.Normalisation.Quotient
import Metalean.Typing.Map
import Metalean.Typing.Quot
import Metalean.Typing.Inductive
import Metalean.Typing.Telescope

public section

namespace Metalean.Normalisation

open scoped CategoryTheory

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat}
  {pre : E₀.as ⟶ E.as} {Γ : Ctx ζ₀ ℓ 0 n}
  {a b A : Expr ζ₀ ℓ n}

structure ValidEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (a b A : Expr ζ ℓ n) : Prop where
  defeq : E[Γ] ⊢ a ≡ b : A
  left : E[Γ] ⊨ a : A
  right : E[Γ] ⊨ b : A

section

variable {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} {u : Level ℓ}
  {m : Nat} {Δ : Ctx ζ ℓ 0 m} {σ τ : Subst ζ ℓ m n}

variable (hE : EnvWF E)
include hE

theorem ValidEq.of_valid (he : E[Γ] ⊢ a ≡ b : A) (ha : E[Γ] ⊨ a : A) (hb : E[Γ] ⊨ b : B) :
    ValidEq E Γ a b A := by
  refine ⟨he, ha, ⟨fun w => ?_⟩⟩
  have .intro hr _ := ha.subst w
  exact (hb.subst w).conv hE w.target (.universe hr) (he.right.substitution w.typed)

theorem ValidEq.rightAt (h : ValidEq E Γ a b A) (ht : E[Γ] ⊨ B : .sort u)
    (he : E[Γ] ⊢ A ≡ B : .sort u) : E[Γ] ⊨ b : B :=
  h.right.conv hE ht (.defeqDF he h.defeq.right)

theorem ValidEq.conv (h : ValidEq E Γ a b A) (ht : ValidEq E Γ A B (.sort u)) :
    E[Γ] ⊨ b : B :=
  h.rightAt hE ht.right ht.defeq

theorem ValidEq.rel (h : ValidEq E Γ a b (Quot.relType A)) (ht : ValidEq E Γ A B (.sort u)) :
    E[Γ] ⊨ b : Quot.relType B :=
  h.rightAt hE (ht.right.relType hE) (Quot.relType_congr ht.defeq)

theorem ValidSubst.of_eq (hΔ : E[Δ] ⊨ ok)
    (h : ∀ i, ValidEq E Γ (σ i) (τ i) ((Δ.get i).subst σ)) :
    ValidSubst E Δ Γ σ ∧ ValidSubst E Δ Γ τ := by
  have he : E[Γ] ⊢ σ ≡ τ ⊣ Δ := fun i => (h i).defeq
  refine ⟨.of_valid (fun i => (h i).left), ⟨fun w => hΔ.relatedOfTypes w.target ?_⟩⟩
  intro i u ht
  have hb := ((he.symm (hΔ.identity hE).target).left i).substitution w.typed
  rw [Expr.subst_subst] at hb
  exact ((h i).right.subst w).conv hE w.target ht hb

variable {ι : IndSig} {D : Inductive ζ ι} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
  {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n} {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}

theorem ValidEq.params (hΔ : E[D.params{ls}] ⊨ ok)
    (hp : ∀ p, ValidEq E Γ (ps₁ p) (ps₂ p) (D.paramType ls ps₁ p)) (p : Fin ι.nparams) :
    E[Γ] ⊨ ps₂ p : D.paramType ls ps₂ p := by
  have ⟨_, w⟩ := ValidSubst.of_eq (Γ := Γ) (σ := ps₁) (τ := ps₂) hE hΔ fun p => by
    rw [← Ctx.get_instL, D.paramType_eq_get_subst]
    exact hp p
  simpa [← Ctx.get_instL, D.paramType_eq_get_subst] using (Valid.var p).substitution w

theorem ValidEq.indices (hΔ : E[(D.argTele s){ls}] ⊨ ok)
    (hp : ∀ p, ValidEq E Γ (ps₁ p) (ps₂ p) (D.paramType ls ps₁ p))
    (hi : ∀ i, ValidEq E Γ (is₁ i) (is₂ i) (D.indexType ls s ps₁ is₁ i))
    (i : Fin (ι.nindices s)) :
    E[Γ] ⊨ is₂ i : D.indexType ls s ps₂ is₂ i := by
  have ⟨_, w⟩ := ValidSubst.of_eq (Γ := Γ) (σ := Fin.append ps₁ is₁)
    (τ := Fin.append ps₂ is₂) hE hΔ fun j => by
    cases j using Fin.addCases with
    | left p =>
      rw [Inductive.argTele, Ctx.instL_append, Ctx.get_append, Fin.append_left, Fin.append_left,
        Expr.wkN_subst_append, ← Ctx.get_instL, D.paramType_eq_get_subst]
      exact hp p
    | right i =>
      rw [Inductive.argTele, ← Ctx.get_instL, Fin.append_right, Fin.append_right,
        D.indexType_eq_get_subst]
      exact hi i
  have h := (Valid.var (i.natAdd ι.nparams)).substitution w
  rw [Expr.subst] at h
  rw [Inductive.argTele, ← Ctx.get_instL, Fin.append_right, D.indexType_eq_get_subst] at h
  exact h

end

theorem Earlier.validEq (hE : EnvWF E) (h₀ : EnvWF E₀) (hp : Earlier ℓ pre)
    (hΓ : E[Γ.map pre.sigs] ⊨ ok)
    (he : E₀[Γ] ⊢ a ≡ b : A) :
    ValidEq E (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs) := by
  have level {ι} (η : Head ζ₀ (.inductive ι)) :
      (E₀.get η).block.level = (E.get (η.map pre.sigs)).block.level := by
    simp [Env.get_map, Inductive.map]
  have ctor {ι} (η : Head ζ₀ (.inductive ι)) (s k) :
      ((E₀.get η).block.ctors s k).map pre.sigs =
        (E.get (η.map pre.sigs)).block.ctors s k := by
    simp [Env.get_map, Inductive.map]
  let hd := he.map pre
  induction he with
    (clear_value hd; simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map,
      ← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Entry.defValueNatTrans _).naturality_apply,
      ← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Entry.block_map, ← Env.get_map pre,
      level, ctor] at *)
  | var => exact ⟨hd, .var _, .var _⟩
  | symm _ ih => exact ⟨hd, (ih hΓ).right, (ih hΓ).left⟩
  | trans _ _ ih₁ ih₂ => exact ⟨hd, (ih₁ hΓ).left, (ih₂ hΓ).right⟩
  | sortDF => exact ⟨hd, .sort _, .sort _⟩
  | @constDF _ _ kind _ η ls _ _ ht =>
    have ht := (ht hΓ).left
    by_cases h : kind = .def
    · subst kind
      have hv := Valid.constDef hE (ht.typed hE hΓ) (hp.value h₀ η ls)
      exact ⟨hd, hv, hv⟩
    exact ⟨hd, .const hE h ht, .const hE h ht⟩
  | @indDF _ _ _ η s ls _ _ _ _ _ _ ip ii =>
    have hf := hp.formation hE h₀ η
    have hD := hp.args h₀ η ls s
    have hi := ValidEq.indices hE hD (fun p => ip p hΓ) (fun i => ii i hΓ)
    rw [Inductive.argTele, Ctx.instL_append] at hD
    exact ⟨hd, .ind hE hf (fun p => (ip p hΓ).left) (fun i => (ii i hΓ).left),
      .ind hE hf (ValidEq.params hE hD.of_append (fun p => ip p hΓ)) hi⟩
  | @ctorDF _ _ _ η s c ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ ip jf jg jt ju _ =>
    have hc := hp.formation hE h₀ η
    have hD := hp.fields h₀ η ls s c
    rw [Ctx.instL_append] at hD
    have hp₁ := fun p => (ip p hΓ).left
    have hp₂ := ValidEq.params hE hD.of_append (fun p => ip p hΓ)
    have hf₁ := fun f => (jf f hΓ).left
    have hf₂ := fun f => (jf f hΓ).conv hE (jt f hΓ)
    exact .of_valid hE hd (.ctor hE hc hp₁ hf₁ (fun r => (jg r hΓ).left)
      (hp.validTarget h₀ η ls s c hp₁ hf₁))
      (.ctor hE hc hp₂ hf₂ (fun r => (jg r hΓ).conv hE (ju r hΓ)) (hp.validTarget h₀ η ls s c hp₂ hf₂))
  | @recrDF _ _ _ η s ls u _ _ _ _ _ _ _ _ _ _ hl _ _ _ _ _ _ ip im ic ii ia _ =>
    have hl' : (E.get (η.map pre.sigs)).block.RecAllowed u := by simpa [Env.get_map] using hl
    have hf := hp.formation hE h₀ η
    have hD := hp.recrTele (ls := ls) (u := u) hE h₀ η hf s
    have ⟨w₁, w₂⟩ := ValidSubst.of_eq hE hD (Inductive.forall_recrSubst
      (motive := fun _ => ValidEq E _) (fun p => ip p hΓ) (fun t => im t hΓ)
      (fun t c => ic t c hΓ) (fun i => ii i hΓ) (ia hΓ))
    exact .of_valid hE hd (.recr hE h₀ hp η hf hl' w₁) (.recr hE h₀ hp η hf hl' w₂)
  | appDF _ _ _ _ _ id ic iff ia _ =>
    have h := (id hΓ).left
    have hc := (ic (.snoc hΓ h)).left
    exact .of_valid hE hd (.app hE h hc (iff hΓ).left (ia hΓ).left)
      (.app hE h hc (iff hΓ).right (ia hΓ).right)
  | lamDF _ _ _ _ _ id ic₁ ic₂ ie₁ ie₂ =>
    have h₁ := hΓ.snoc (id hΓ).left
    have h₂ := hΓ.snoc (id hΓ).right
    exact .of_valid hE hd (.lam hE (id hΓ).left (ic₁ h₁).left (ie₁ h₁).left)
      (.lam hE (id hΓ).right (ic₂ h₂).left (ie₂ h₂).right)
  | forallEDF _ _ _ id ic₁ ic₂ =>
    have h := id hΓ
    exact ⟨hd, .forallE hE h.left (ic₁ (hΓ.snoc h.left)).left,
      .forallE hE h.right (ic₂ (hΓ.snoc h.right)).right⟩
  | defeqDF _ _ it ia =>
    exact ⟨hd, (ia hΓ).left.conv hE (it hΓ).right hd.left, (ia hΓ).right.conv hE (it hΓ).right hd.right⟩
  | beta _ _ _ _ _ _ id ic ie ia _ ih =>
    have h := (id hΓ).left
    have hΔ := hΓ.snoc h
    have hc := (ic hΔ).left
    exact ⟨hd, .app hE h hc (.lam hE h hc (ie hΔ).left) (ia hΓ).left, (ih hΓ).left⟩
  | zeta _ _ _ _ it iv ir ih =>
    exact ⟨hd, .zeta (it hΓ).defeq (iv hΓ).defeq (ir hΓ).defeq (ih hΓ).defeq (ih hΓ).left,
      (ih hΓ).left⟩
  | eta _ _ _ _ _ id ic _ _ ih =>
    have h := (id hΓ).left
    exact ⟨hd, .eta hE h (ic (.snoc hΓ h)).left (ih hΓ).left, (ih hΓ).left⟩
  | etaStruct _ _ _ _ _ ia ib => exact ⟨hd, (ib hΓ).left, (ia hΓ).left⟩
  | proofIrrel _ _ _ _ ia ib => exact ⟨hd, (ia hΓ).left, (ib hΓ).left⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ia ib => exact ⟨hd, (ia hΓ).left, (ib hΓ).left⟩
  | quotDF _ _ iα ir =>
    have hα := iα hΓ
    have hr := ir hΓ
    exact ⟨hd, .quot hE hα.left hr.left, .quot hE hα.right (hr.rel hE hα)⟩
  | quotMkDF _ _ _ iα ir ia =>
    have hα := iα hΓ
    have hr := ir hΓ
    have ha := ia hΓ
    exact .of_valid hE hd (.quotMk hE hα.left hr.left ha.left)
      (.quotMk hE hα.right (hr.rel hE hα) (ha.conv hE hα))
  | @quotLiftDF _ _ η _ v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iα ir iβ iff ih ia =>
    have hD := hp.formation hE h₀ (E₀.get η).eqHead
    rw [← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Env.get_map pre] at hD
    have hα := iα hΓ
    have hr := ir hΓ
    have hβ := iβ hΓ
    have hf := iff hΓ
    have he := hE.eqBlock (η.map pre.sigs)
    have hr' := hr.rel hE hα
    have hf' := hf.rightAt hE (hα.right.forallE hE (hβ.right.wk _))
      (.forallEDF hα.defeq (hβ.defeq.wk _) (hβ.defeq.wk _))
    have ht := Valid.compatType hE he hD hα.right hr' hβ.right hf'
    refine .of_valid hE hd (.quotLift hE hα.left hr.left hβ.left hf.left (ih hΓ).left (ia hΓ).left)
      (.quotLift hE hα.right hr' hβ.right hf' ?_ ?_)
    · exact (ih hΓ).rightAt hE ht (Quot.compatType_congr he hα.defeq hr.defeq hβ.defeq hf.defeq)
    exact (ia hΓ).rightAt hE (hα.right.quot hE hr') (.quotDF hα.defeq hr.defeq)
  | quotIndDF _ _ _ _ _ _ _ _ _ _ _ it =>
    exact ⟨hd, .of_proof hE hd.left (it hΓ).left, .of_proof hE hd.right (it hΓ).left⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ il ik => exact ⟨hd, (il hΓ).left, (ik hΓ).left⟩
  | delta _ _ it ih => exact ⟨hd, .delta (it hΓ).defeq (ih hΓ).defeq (ih hΓ).left, (ih hΓ).left⟩

theorem validity (hE : EnvWF E) (ℓ : Nat) : Validity E ℓ := by
  apply Validity.of_prefix hE
  intro ζ₀ E₀ pre h₀ hp
  constructor
  intro n Γ a A hΓ he
  refine (hp.validEq hE h₀ ?_ he).left
  clear he a A
  induction hΓ with
  | nil => exact .nil
  | snoc _ ht ih =>
    have ⟨_, ht⟩ := ht
    exact .snoc ih (hp.validEq hE h₀ ih ht).left

theorem Validity.earlier (h : Validity E ℓ) (pre : E₀.as ⟶ E.as) : Earlier ℓ pre where
  valid p _ := ⟨fun hΓ he => h.valid (hΓ.map (p ≫ pre)) (he.map (p ≫ pre))⟩

end Metalean.Normalisation
