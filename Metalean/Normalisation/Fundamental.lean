/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Normalisation.Inductive.Prefix
public import Metalean.Normalisation.Inductive.RecursorValidity

import Metalean.Syntax.Structure.Naturality
import Metalean.Typing.Map

public section

namespace Metalean.Normalisation

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat}
  {pre : Env.Prefix E₀ E} {Γ : Ctx ζ₀ ℓ 0 n}
  {a b A : Expr ζ₀ ℓ n}

theorem Earlier.validEq (hE : EnvWF E) (h₀ : EnvWF E₀) (hp : Earlier ℓ pre)
    (hΓ : E[Γ.map pre.sigs] ⊨ ok)
    (he : E₀[Γ] ⊢ a ≡ b : A) :
    ValidEq E (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs) := by
  have wk : ∀ {n}, (Subst.wk : Subst ζ₀ ℓ n (n + 1)).map pre.sigs = Subst.wk :=
    fun {_} => rfl
  let hd := he.map pre
  induction he using Defeq.rec
    (motive_2 := fun {_} Γ {_} F₁ F₂ {_} fd₁ fd₂ q₁ q₂ _ =>
      FieldElim.Rel E (fun {_} Γ a b A => E[Γ] ⊨ ok → ValidEq E Γ a b A) (Γ.map pre.sigs) (F₁.map pre.sigs) (F₂.map pre.sigs)
        (fd₁.map pre.sigs) (fd₂.map pre.sigs) (q₁.map pre.sigs) (q₂.map pre.sigs)) with
    ((try clear_value hd)
     simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map,
       ← Entry.constType_map, ← Entry.defValue_map, ← Entry.eqHead_map,
       ← Entry.block_map, ← Env.get_map pre, posField_map pre, wk,
       Projectible.projectionType_map (pre := pre), PosField.interpret_map pre,
       Eliminator.motiveType_map pre, Eliminator.caseFnType_map (pre := pre),
       Eliminator.iotaType_map (pre := pre), Eliminator.iotaLhs_map (pre := pre),
       Eliminator.iotaRhs_map (pre := pre),
       -Eliminator.ofLiftings_subst, PosField.map,
       pre.level, pre.ctor, pre.target, eqInputs_map, pre.inputLevel] at *)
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
  | @indDF _ _ _ a₁ a₂ s is₁ is₂ hη hl _ _ _ ip ia ii =>
    have hb := hp.block h₀ a₁.head
    have ⟨ha₁, ha₂⟩ := ValidEq.indArgs (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs)
      hE hΓ hb (congrArg (Head.map pre.sigs) hη) hl (fun p => ip p hΓ) ia
    have .intro _ _ hi _ _ _ _ := hb
    have ⟨_, hi₂⟩ := ValidEq.args (is₁ := Subst.map pre.sigs is₁) (is₂ := Subst.map pre.sigs is₂)
      (ps₁ := a₁.params.map pre.sigs) (ps₂ := a₂.params.map pre.sigs) hE
      (hi a₁.levels s) (fun p => ip p hΓ) (fun i => ii i hΓ)
    exact .of_valid hE hd
      (.ind (a := a₁.map pre.sigs) hE ha₁.block ha₁.params ha₁.inputs (fun i => (ii i hΓ).left))
      (.ind (a := a₂.map pre.sigs) hE ha₂.block ha₂.params ha₂.inputs (fun i => by
        rw [hη, hl] at hi₂
        exact hi₂ i))
  | @ctorDF _ _ _ a₁ a₂ s c _ _ _ _ _ _ hη hl _ _ _ _ _ _ _ ip ia jf jg jt ju _ =>
    have ⟨ha₁, ha₂⟩ := ValidEq.indArgs (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs)
      hE hΓ (hp.block h₀ a₁.head) (congrArg (Head.map pre.sigs) hη) hl (fun p => ip p hΓ) ia
    exact .of_valid hE hd
      (.ctor (a := a₁.map pre.sigs) hE ha₁.block ha₁.params ha₁.inputs
        (fun f => (jf f hΓ).left) (fun j => (jg j hΓ).left))
      (.ctor (a := a₂.map pre.sigs) hE ha₂.block ha₂.params ha₂.inputs
        (fun f => (jf f hΓ).conv hE (jt f hΓ)) (fun j => (jg j hΓ).conv hE (ju j hΓ)))
  | @projDF _ _ _ a₁ a₂ s _ f _ _ _ h hη hl _ _ _ _ ip ia im it =>
    have ⟨ha₁, ha₂⟩ := ValidEq.indArgs (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs)
      hE hΓ (hp.block h₀ a₁.head) (congrArg (Head.map pre.sigs) hη) hl (fun p => ip p hΓ) ia
    have hm₂ := Defeq.defeqDF
      (Defeq.indDF (a₁ := a₁.map pre.sigs) (a₂ := a₂.map pre.sigs) (s := s)
        (is₁ := h.indices) (is₂ := h.indices) (congrArg (Head.map pre.sigs) hη) hl
        (fun p => (ip p hΓ).defeq) (fun i => (ia i (ha₁.inputCtx hΓ i)).defeq)
        h.no_indices.elim) (im hΓ).defeq.right
    have hT := Valid.ind (a := a₂.map pre.sigs) (s := s) (is := h.indices) hE
      ha₂.block ha₂.params ha₂.inputs h.no_indices.elim
    exact .of_valid hE hd
      (.projection hE ha₁.block ha₁.params ha₁.inputs h f (im hΓ).left (it hΓ).left)
      (.projection hE ha₂.block ha₂.params ha₂.inputs h f ((im hΓ).right.conv hE hT hm₂) (it hΓ).right)
  | projCtor _ _ _ _ _ _ _ _ _ _ _ _ _ il ir =>
    exact ⟨hd, (il hΓ).left, (ir hΓ).left⟩
  | @recrDF _ _ _ F₁ F₂ s _ _ _ _ hη hl _ _ hv _ _ _ hr _ _ _ _ _ _ ip ia iP ih im ic iq ii ix _ =>
    exact ValidEq.recr (F₁ := F₁.map pre.sigs) (F₂ := F₂.map pre.sigs)
      hE hΓ (hp.block h₀ F₁.args.head) hd (congrArg (Head.map pre.sigs) hη) hl
      (fun p => ip p hΓ) ia hv iP ih (pre.allowed hr)
      (fun t => im t hΓ) (fun t c => ic t c hΓ) iq (fun i => ii i hΓ) (ix hΓ)
  | appDF _ _ _ _ _ id ic iff ia _ =>
    have h := (id hΓ).left
    have hc := (ic (.snoc hΓ ⟨_, h⟩)).left
    exact .of_valid hE hd (.app hE h hc (iff hΓ).left (ia hΓ).left)
      (.app hE h hc (iff hΓ).right (ia hΓ).right)
  | lamDF _ _ _ _ _ id ic₁ ic₂ ie₁ ie₂ =>
    have h₁ := hΓ.snoc ⟨_, (id hΓ).left⟩
    have h₂ := hΓ.snoc ⟨_, (id hΓ).right⟩
    exact .of_valid hE hd (.lam hE (id hΓ).left (ic₁ h₁).left (ie₁ h₁).left)
      (.lam hE (id hΓ).right (ic₂ h₂).left (ie₂ h₂).right)
  | forallEDF _ _ _ id ic₁ ic₂ =>
    have h := id hΓ
    exact ⟨hd, .forallE hE h.left (ic₁ (hΓ.snoc ⟨_, h.left⟩)).left,
      .forallE hE h.right (ic₂ (hΓ.snoc ⟨_, h.right⟩)).right⟩
  | defeqDF _ _ it ia =>
    exact ⟨hd, (ia hΓ).left.conv hE (it hΓ).right hd.left, (ia hΓ).right.conv hE (it hΓ).right hd.right⟩
  | beta _ _ _ _ _ _ id ic ie ia _ ih =>
    have h := (id hΓ).left
    have hΔ := hΓ.snoc ⟨_, h⟩
    have hc := (ic hΔ).left
    exact ⟨hd, .app hE h hc (.lam hE h hc (ie hΔ).left) (ia hΓ).left, (ih hΓ).left⟩
  | zeta _ _ _ _ it iv ir ih =>
    exact ⟨hd, .zeta (it hΓ).defeq (iv hΓ).defeq (ir hΓ).defeq (ih hΓ).defeq (ih hΓ).left,
      (ih hΓ).left⟩
  | eta _ _ _ _ _ id ic _ _ ih =>
    have h := (id hΓ).left
    exact ⟨hd, .eta hE h (ic (.snoc hΓ ⟨_, h⟩)).left (ih hΓ).left, (ih hΓ).left⟩
  | etaStruct _ _ _ _ _ _ _ ia ib => exact ⟨hd, (ib hΓ).left, (ia hΓ).left⟩
  | proofIrrel _ _ _ _ ia ib => exact ⟨hd, (ia hΓ).left, (ib hΓ).left⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ia ib => exact ⟨hd, (ia hΓ).left, (ib hΓ).left⟩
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
    have hD := hp.block h₀ (E₀.get η).eqHead
    rw [← Entry.eqHead_map, ← Env.get_map pre] at hD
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
  | skip => exact .skip
  | pi _ ih => exact .pi ih
  | leaf => exact .leaf
  | input => exact .input
  | nested _ hr _ _ _ ie im ic iq => exact .nested ie (pre.allowed hr) im ic iq

theorem validity (hE : EnvWF E) (ℓ : Nat) : Validity E ℓ := by
  apply Validity.of_prefix hE
  intro ζ₀ E₀ pre h₀ hp
  refine ⟨?_, hp.block h₀⟩
  intro n Γ a A hΓ he
  refine (hp.validEq hE h₀ ?_ he).left
  unfold ValidCtx Ctx.map
  refine Tele.Forall.map _ ?_ hΓ
  exact fun _ ih ⟨u, ht⟩ => ⟨u, (hp.validEq hE h₀ ih ht).left⟩

end Metalean.Normalisation
