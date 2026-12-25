/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Fundamental
public import Metalean.Typing.Env.Defs
public import Metalean.Typing.Quot

import Metalean.Meta.Typing

public section

universe u

namespace Metalean

open ZFSet

section Soundness

variable {ζ : Sigs}

variable {E : Env ζ} (m : Env.Model.{u} E)
  (hsep : ∀ (η : Head ζ .init_quot) (l : Level 0), EqualitySeparates fun b x y =>
    (m.interp.get (E.get η).eqHead (fun _ => l)).block ![b, x] (fun i => i.elim0) ⟨0, ![y]⟩)

include hsep

theorem Env.Model.soundness :
    SemSound E m.interp ![] :=
  fun h => SetSemantics.soundness m hsep h

theorem Env.Model.soundness_inst {ℓ : Nat} (ls : Param ℓ → Level 0) :
    SemSound E (m.interp.instL ls) (Level.eval ![] ∘ ls) := by
  intro n Γ e₁ e₂ t h γ hγ
  have hγ' : m.interp[![]] ⊨ γ : Γ{ls} := by
    simpa [SemCtx, Domains.Fits, ← Ctx.entry_instL] using hγ
  have hs := m.soundness hsep (h.instLevel ls) γ hγ'
  exact ⟨by simpa using hs.eq, by simpa using hs.mem⟩

end Soundness

section

variable {ζ ζ₁ ζ₂ : Sigs}

noncomputable def Env.Model.addInductive {pre : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} (m : Env.Model.{u} pre) (hE : pre ⊢ ok)
    (hwf : pre ⊢ (.inductive I) entry) :
    Env.Model.{u} (pre.snoc (.inductive I)) := by
  have hblock : InductiveWF pre I :=
    have .inductive hblock := hwf
    hblock
  let model (ls) : StrongInductiveModel.{u} pre I ls :=
    ⟨m.interp, hE, hblock, m.soundness (m.separates hE), fun η us =>
      (m.inductiveModel η us).regular⟩
  let step : Env.Prefix pre (pre.snoc (.inductive I)) := .step .refl
  refine m.snoc (fun ls => (model ls).meaning) (.inductive fun ls =>
    ⟨step, model ls, ?_, ?_, ?_⟩)
  · exact fun η us => congrFun (m.interp.snoc_there _ η) us
  · rw [Env.get_here, Entry.block_map]
    rfl
  · rw [SemEnv.snoc_here]

inductive IsAxiom {ζ : Sigs} : {sig : Sig} → Entry ζ sig → Prop
  | intro {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

noncomputable def Env.Model.extend {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : Env.Prefix E₁ E₂)
    (h : pre.Forall fun entry => ¬ IsAxiom entry) (hE : E₂ ⊢ ok)
    (m : Model E₁) :
    Model E₂ := by
  induction pre with
  | refl => exact m
  | @step ζ₂ sig E₁ E₂ entry pre ih =>
    have hwf : E₂ ⊢ entry entry := hE.snoc_inv.2
    have ⟨hprefix, hfree⟩ := Env.Prefix.Forall.rec
      (motive := fun {_ _ _} p _ => Env.Prefix.rec (motive := fun {_} _ _ _ => Prop)
        (fun {_} => True) (fun {_ _ _ _ e} q _ =>
          (q.Forall fun entry => ¬ IsAxiom entry) ∧ ¬ IsAxiom e) p)
      (fun {_} => trivial) (fun {_ _ _ _ _ _} hp he _ => ⟨hp, he⟩) h
    have hpre : E₂ ⊢ ok := hE.comap (.step .refl)
    let m := ih hprefix hpre m
    have sound : SemSound E₂ m.interp ![] := m.soundness (m.separates hpre)
    cases entry with
    | «axiom» type => exact (hfree ⟨type⟩).elim
    | «opaque» t =>
      have hex : ∃ e, E₂[.nil] ⊢ e : t :=
        have .opaque (e := e) heq _ := hwf
        ⟨e, heq⟩
      refine m.snoc (m.interp[![]]⟦hex.choose{·}⟧) (.opaque fun ls => ?_)
      exact (sound (hex.choose_spec.instLevel ls) ![] .nil).mem
    | «def» t e =>
      refine m.snoc (m.interp[![]]⟦e{·}⟧) (.def fun ls => ?_)
      have .def _ htyped := hwf
      exact (sound (htyped.instLevel ls) ![] .nil).mem
    | «inductive» => exact m.addInductive hpre hwf
    | «init_quot» => exact m.snoc (fun _ => PUnit.unit) .quot

end

@[expose] public section

/-! # Built in environment
Here we define and check the builtins, then assemble a base environment.
-/

variable {ζ ζ₁ ζ₂ : Sigs} {E : Env ζ}

/-
We already had to define Eq much earlier because of quotient types,
so here we only need to prove well formedness
-/

variable (E) in
theorem Eq.wf : InductiveWF E Eq.block where
  flags := by simp [IndSig.flagsWF_iff, Eq.sig, Eq.ctorSig]
  params := (Tele.Forall.nil.snoc ⟨_, trivial, .sortDF⟩).snoc ⟨_, trivial, .var .sortDF⟩
  inputs := nofun
  indices | ⟨0, _⟩ => Tele.Forall.nil.snoc ⟨_, trivial, .var .sortDF⟩
  ctors | ⟨0, _⟩, ⟨0, _⟩ => {
    ordinary := nofun
    positive := nofun
    levelOK := nofun
    targetIndices | ⟨0, _⟩ => .var (.var .sortDF)
  }

namespace Iff

@[reducible] def ctorSig : CtorSig where
  nfields := 2
  nposFields := 0

@[reducible] def sig : IndSig where
  nlevels := 0
  nparams := 2
  nnestables := 0
  arity := nofun
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  isImpredicative := false
  isK := false
  hasProjections := #v[true]
  hasEta := #v[true]
  hasLargeElim := true
  fields _ _ := nofun

/-- `Iff (a b : Prop) : Prop` -/
@[reducible] def block : Inductive ζ sig where
  params := #t[.prop, .prop]
  inputs := nofun
  inputLevels := nofun
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨.forallE (.var ⟨0, by simp⟩) (.var ⟨1, by simp⟩), .zero⟩
      | ⟨1, _⟩ => ⟨.forallE (.var ⟨1, by simp⟩) (.var ⟨0, by simp⟩), .zero⟩
    positive := nofun
    targetIndices := nofun
  }

@[simp] theorem block_map (pre : ζ₁ ≤ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  simp [Inductive.map, block, funext_iff, Ctor.map, Field.map]

variable (E) in
theorem wf : InductiveWF E block where
  flags := by simp [IndSig.flagsWF_iff, sig, ctorSig]
  params := (Tele.Forall.nil.snoc ⟨_, trivial, .sortDF⟩).snoc ⟨_, trivial, .sortDF⟩
  inputs := nofun
  indices _ := .nil
  ctors _ _ := {
    ordinary
      | ⟨0, _⟩ => ⟨by typing, .inr le_rfl⟩
      | ⟨1, _⟩ => ⟨by typing, .inr le_rfl⟩
    positive := nofun
    levelOK := nofun
    targetIndices := nofun
  }

end Iff

namespace Nonempty

@[reducible] def ctorSig : CtorSig where
  nfields := 0
  nposFields := 1

@[reducible] def sig : IndSig where
  nlevels := 1
  nparams := 0
  nnestables := 1
  arity _ := 0
  nsorts := 1
  nindices _ := 0
  nctors _ := 1
  ctors _ _ := ctorSig
  isImpredicative := true
  isK := false
  hasProjections := #v[false]
  hasEta := #v[false]
  hasLargeElim := false
  fields _ _ _ := .input 0

/-- `Nonempty.{u} (α : Sort u) : Prop` -/
@[reducible] def block : Inductive ζ sig where
  params := .nil
  inputs _ := .nil
  inputLevels _ := .param 0
  indices _ := .nil
  level := .zero
  ctors _ _ := {
    ordinary := nofun
    positive _ := .input ![]
    targetIndices := nofun
  }

@[simp] theorem block_map (pre : ζ₁ ≤ ζ₂) :
    (@block ζ₁).map pre = @block ζ₂ := by
  simp [Inductive.map, block, funext_iff, Ctor.map, PosField.map]

variable (E) in
theorem wf : InductiveWF E block where
  flags := by simp [IndSig.flagsWF_iff, sig]
  params := .nil
  inputs _ := .nil
  indices _ := .nil
  ctors _ _ := {
    ordinary := nofun
    positive _ := .input nofun
    levelOK _ := .inl ⟨rfl, rfl⟩
    targetIndices := nofun
  }

end Nonempty

namespace ClassicalEnv

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot}
  {ηiff : Head ζ (.inductive Iff.sig)} {η : Head ζ (.inductive Nonempty.sig)}

recall Quot.sound : ∀ {α : Sort u} {r : α → α → Prop} {a b : α},
  r a b → @Quot.mk.{u} α r a = @Quot.mk.{u} α r b

variable (ηeq ηquot) in
def quotSoundType : Expr ζ 1 0 :=
  let r : Expr ζ 1 5 := .var 1
  .forallE (.sort (.param ⟨0, by decide⟩)) <|
    .forallE (.forallE (.var 0) (.forallE (.var 0) .prop)) <|
      .forallE (.var 0) <|
        .forallE (.var 0) <|
          .forallE (.appList (.var 1) [.var 2, .var 3]) <|
            Quot.eqApp ηeq (.max .one (.param ⟨0, by decide⟩))
              (.quot ηquot (.param ⟨0, by decide⟩) (.var 0) r)
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 2))
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 3))

recall propext : ∀ {a b : Prop}, Iff a b → @Eq.{1} Prop a b

variable (ηeq ηiff) in
def propextType : Expr ζ 0 0 :=
  .forallE .prop <| .forallE .prop <| .forallE
      (.ind ηiff 0 nofun ![.var 0, .var 1] nofun nofun) <|
        Quot.eqApp ηeq .one .prop (.var 0) (.var 1)

recall Classical.choice : ∀ {α : Sort u}, Nonempty.{u} α → α

variable (η) in
def classicalChoiceType : Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) <|
    .forallE (.ind η 0 (fun _ => .param 0) nofun (fun _ => .var 0) nofun) (.var 0)

/-! ## Environment construction -/

abbrev env₁ := Env.nil.snoc (.inductive Eq.block)
theorem wf₁ : env₁ ⊢ ok := EnvWF.nil.snoc (.inductive (Eq.wf _))

abbrev env₂ := env₁.snoc (.init_quot (by repeat econstructor))
theorem wf₂ : env₂ ⊢ ok := wf₁.snoc (.quot (Eq.block_map _))

abbrev env₃ := env₂.snoc (.inductive Iff.block)
theorem wf₃ : env₃ ⊢ ok := wf₂.snoc (.inductive (Iff.wf _))

abbrev env₄ := env₃.snoc (.inductive Nonempty.block)
theorem wf₄ : env₄ ⊢ ok := wf₃.snoc (.inductive (Nonempty.wf _))

abbrev env₅ := env₄.snoc (.axiom (quotSoundType (by repeat econstructor) (by repeat econstructor)))
theorem wf₅ : env₅ ⊢ ok := wf₄.snoc (.axiom (by typing))

abbrev env₆ := env₅.snoc (.axiom (propextType (by repeat econstructor) (by repeat econstructor)))
theorem wf₆ : env₆ ⊢ ok := wf₅.snoc (.axiom (by typing))

abbrev env₇ := env₆.snoc (.axiom (classicalChoiceType (by repeat econstructor)))
theorem wf₇ : env₇ ⊢ ok := wf₆.snoc (.axiom (by typing))

protected abbrev E := env₇

end

open Aczel (lam_mem_pi)

section

variable {η : Head ζ (.inductive Nonempty.sig)}

theorem classicalChoice_valid (m : Env.Model.{u} E) (hblock : (E.get η).block = Nonempty.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(classicalChoiceType η){ls}⟧ := by
  have he (ps : Slots.{u} 0) : ps = ![] := funext nofun
  simp! only [classicalChoiceType, Fin.isValue, Nat.reduceAdd, Fin.const_fin_one, Nat.add_zero,
    Expr.inst_forallE, Expr.inst_sort, Level.inst_param, Expr.inst_ind, InstLevel.inst_vecCons,
    InstLevel.inst_vecEmpty, Expr.inst_var, Expr.denote, Matrix.Fin.snoc_vecEmpty,
    InstLevel.inst_apply, Expr.denote_instL, he, Fin.append_zero_right,
    Matrix.cons_val_fin_one, SetLike.setOfPred_mem_eq, Fin.snoc_apply_zero]
  refine Aczel.exists_mem_pi fun α hα => Aczel.exists_mem_pi fun witness hwitness => ?_
  have hp : m.interp[![]] ⊨ ![] : (E.get η).block.params{![ls 0]} := nofun
  have ha : SmallInputs m.interp (E.get η).block ![ls 0] ![] ![fun _ : Slots.{u} 0 =>
    {x | x ∈ α}] := by
    rw [hblock]
    constructor
    intro i xs _
    obtain rfl := Fin.eq_zero i
    exact ⟨α, hα, rfl⟩
  have ⟨c, fs, rs, hf, hr, he⟩ := (m.inductiveModel η ![ls 0]).cases (s :=
    0) (is := ![]) hp ha hwitness
  rw [hblock] at hr
  exact ⟨rs 0, hr 0⟩

end

private theorem eq_refl {η : Head ζ (.inductive Eq.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = Eq.block)
    {l : Level 0} {α x : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) (hx : x ∈ α) :
    proof ∈ (m.interp.get η (fun _ => l)).block ![α, x] (fun i => i.elim0) ⟨0, ![x]⟩ := by
  have h := m.inductiveModel η fun _ => l
  have hp : m.interp[![]] ⊨ ![α, x] : (E.get η).block.params{fun _ : Fin 1 => l} := by
    rw [hblock]
    intro p
    refine Fin.cases ?_ ?_ p
    · exact hα
    · intro p
      obtain rfl := Fin.eq_zero p
      exact hx
  have hm := h.mem (s := 0) (c := 0) (fs := ![]) (rs := ![]) (as := fun i => i.elim0)
    hp ⟨nofun⟩ nofun nofun
  simpa! [hblock, Eq.ctorDecl, Fin.fun_vecEmpty, Fin.const_fin_one] using hm

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot}

theorem quotSound_valid (m : Env.Model.{u} E) (heq : (E.get ηeq).block = Eq.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(quotSoundType ηeq ηquot){ls}⟧ := by
  refine ⟨[zf|fun (α : $(S_ ((ls 0).eval ![]))) (r : α → α → $(S_ 0))
    (a₁ a₂ : α) (_h : r a₁ a₂) => proof], ?_⟩
  have he (as : Eq.sig.Inputs.{u}) : as = fun i => i.elim0 := funext nofun
  simp! only [quotSoundType, Fin.zero_eta, Fin.isValue, Nat.reduceAdd, Expr.appList_cons,
    Expr.appList_nil, Expr.inst_forallE, Expr.inst_sort, Level.inst_param, Expr.inst_var,
    Level.inst_zero, Expr.instL_app, Expr.inst_ind, InstLevel.inst_vecCons, Level.inst_max,
    Level.inst_one, InstLevel.inst_vecEmpty, Expr.inst_quot, Expr.inst_quotMk, Expr.denote,
    Matrix.Fin.snoc_vecEmpty, Matrix.cons_val_fin_one, Fin.snoc_apply_zero, Level.eval_zero,
    sort, Matrix.Fin.snoc_vecCons, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.fun_vecCons, Fin.const_fin_one, Expr.denote_instL,
    SetLike.setOfPred_mem_eq, he, Fin.elim0, not_lt_zero]
  refine lam_mem_pi fun α hα => lam_mem_pi fun r hr => lam_mem_pi fun a ha =>
    lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have hra := Aczel.app_mem hr ha
  have hrab := Aczel.app_mem hra hb
  rw [show quotientMk α r a = quotientMk α r b from
    equivClosure_eq_of_rel ha hb (eq_verum_of_mem hrab hwitness)]
  simpa [Fin.const_fin_one] using
    eq_refl m heq (l := .max .one (ls 0)) (α := quotientCarrier α r)
      (by simpa using quotientCarrier_mem_sort (r := r) hα) (quotientMk_mem hb)

end

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}

theorem propext_valid (m : Env.Model.{u} E) (hiff : (E.get ηiff).block = Iff.block)
    (heq : (E.get ηeq).block = Eq.block) (ls : Fin 0 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(propextType ηeq ηiff){ls}⟧ := by
  have he (as : Eq.sig.Inputs.{u}) : as = fun i => i.elim0 := funext nofun
  have hl (us : Fin 0 → Level 0) : us = ![] := funext nofun
  simp! only [hl, propextType, Nat.reduceAdd, Fin.isValue, Expr.inst_forallE, Expr.inst_sort,
    Level.inst_zero, Expr.inst_ind, InstLevel.inst_vecCons, Expr.inst_var, InstLevel.inst_vecEmpty,
    Level.inst_one, Expr.denote, Level.eval_zero, sort, Matrix.Fin.snoc_vecEmpty,
    Matrix.Fin.snoc_vecCons, Fin.fun_vecCons, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Fin.const_fin_one, Expr.denote_instL,
    SetLike.setOfPred_mem_eq, InstLevel.inst_apply, he, Fin.elim0, not_lt_zero]
  refine Aczel.exists_mem_pi fun a ha => Aczel.exists_mem_pi fun b hb =>
    Aczel.exists_mem_pi fun witness hwitness => ⟨proof, ?_⟩
  have ⟨c, xs, hfields, _⟩ := (m.inductiveModel ηiff ![]).invert hiff (ps := ![a, b]) hwitness
  obtain rfl := Fin.eq_zero c
  have hforward : xs 0 ∈ [zf|a → b] := by simpa! [Fin.append, Fin.snoc] using hfields 0
  have hbackward : xs 1 ∈ [zf|b → a] := by
    simpa! [Fin.append, Fin.addCases, Fin.snoc] using hfields 1
  have hab : a = b := by
    ext x
    constructor
    · intro hx
      rwa [eq_verum_of_mem hb (Aczel.app_mem hforward hx), ← eq_verum_of_mem ha hx]
    · intro hx
      rwa [eq_verum_of_mem ha (Aczel.app_mem hbackward hx), ← eq_verum_of_mem hb hx]
  rw [hab]
  simpa! [Fin.const_fin_one] using
    eq_refl m heq (l := .one) (α := S_ 0) (by simpa using sort_mem_succ 0) hb

end

noncomputable def model : ClassicalEnv.E.Model :=
  let m₄ : env₄.Model := Env.Model.nil.extend (by repeat constructor)
    (by (repeat constructor) <;>nofun) wf₄
  let m₅ : env₅.Model := m₄.addAxiom (quotSound_valid m₄ (Eq.block_map _))
  let m₆ : env₆.Model := m₅.addAxiom (propext_valid m₅ (Iff.block_map _) (Eq.block_map _))
  let m₇ : env₇.Model := m₆.addAxiom (classicalChoice_valid m₆ (Nonempty.block_map _))
  m₇

end ClassicalEnv

end

end Metalean
