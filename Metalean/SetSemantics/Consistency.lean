/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Builtin.Env
public import Metalean.SetSemantics.Soundness

import Metalean.Meta.Typing

public section

universe u

namespace Metalean

open ZFSet

section

variable {ζ ζ₁ ζ₂ : Sigs}

noncomputable def Env.Model.addInductive {pre : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} (m : Env.Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.inductive I)) :
    Env.Model.{u} (pre.snoc (.inductive I)) := by
  have hblock : InductiveWF pre I :=
    have .inductive hblock := hwf
    hblock
  let model (ls) : StrongInductiveModel.{u} pre I ls :=
    ⟨m.interp, hE, hblock, m.soundness (m.separates hE), fun η us => (m.inductiveModel η us).regular⟩
  let step : Env.Prefix pre (pre.snoc (.inductive I)) := .step .refl
  refine m.snoc (fun ls => (model ls).meaning) (.inductive fun ls =>
    .intro step (model ls) ?_ ?_ ?_)
  · exact fun η us => congrFun (m.interp.snoc_there _ η) us
  · rw [Env.get_here, Entry.block_map]
    rfl
  · rw [SemEnv.snoc_here]

inductive IsAxiom : {ζ : Sigs} → {sig : Sig} → Entry ζ sig → Prop
  | intro {ζ : Sigs} {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

noncomputable def Env.Model.extend {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : Env.Prefix E₁ E₂)
    (h : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E₂)
    (m : Model E₁) :
    Model E₂ := by
  induction pre with
  | refl => exact m
  | @step ζ₂ sig E₁ E₂ entry pre ih =>
    have hwf : EntryWF E₂ entry := hE.snoc_inv.2
    have ⟨hprefix, hfree⟩ := Env.Prefix.Forall.rec
      (motive := fun {_ _ _} p _ => Env.Prefix.rec (motive := fun {_} _ _ _ => Prop)
        (fun {_} => True) (fun {_ _ _ _ e} q _ =>
          (q.Forall fun entry => ¬ IsAxiom entry) ∧ ¬ IsAxiom e) p)
      (fun {_} => trivial) (fun {_ _ _ _ _ _} hp he _ => ⟨hp, he⟩) h
    have hpre : EnvWF E₂ := hE.comap (.step .refl)
    let m := ih hprefix hpre m
    have sound : SemSound E₂ m.interp ![] := m.soundness (m.separates hpre)
    cases entry with
    | «axiom» type => exact (hfree (.intro type)).elim
    | «opaque» t =>
      have hex : ∃ e, E₂[.nil] ⊢ e : t :=
        have @EntryWF.opaque _ _ _ e _ heq _ := hwf
        ⟨e, heq⟩
      refine m.snoc (m.interp[![]]⟦hex.choose{·}⟧) (.opaque fun ls => ?_)
      exact (sound (hex.choose_spec.instLevel ls) ![] .nil).mem
    | «def» t e =>
      refine m.snoc (m.interp[![]]⟦e{·}⟧) (.def fun ls => ?_)
      have .def _ htyped := hwf
      exact (sound (htyped.instLevel ls) ![] .nil).mem
    | «inductive» => exact m.addInductive hpre hwf
    | quot => exact m.snoc (fun _ => PUnit.unit) .quot

end

namespace ClassicalEnv

variable {ζ : Sigs} {E : Env ζ}

open Aczel (lam_mem_pi)

section

variable {η : Head ζ (.inductive Nonempty.sig)}

theorem classicalChoice_valid (m : Env.Model.{u} E) (hblock : (E.get η).block = Nonempty.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(classicalChoiceType η){ls}⟧ := by
  have he (ps : Slots.{u} 0) : ps = ![] := funext nofun
  simp! [classicalChoiceType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one, he]
  refine Aczel.exists_mem_pi fun α hα => Aczel.exists_mem_pi fun witness hwitness => ?_
  have hp : m.interp[![]] ⊨ ![] : (E.get η).block.params{![ls 0]} := nofun
  have ha : SmallInputs m.interp (E.get η).block ![ls 0] ![] ![fun _ : Slots.{u} 0 => {x | x ∈ α}] := by
    rw [hblock]
    constructor
    intro i xs _
    obtain rfl := Fin.eq_zero i
    exact ⟨α, hα, rfl⟩
  have ⟨c, fs, rs, hf, hr, he⟩ := (m.inductiveModel η ![ls 0]).cases (s := 0) (is := ![]) hp ha hwitness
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
  simp! [quotSoundType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one, he]
  refine lam_mem_pi fun α hα => lam_mem_pi fun r hr => lam_mem_pi fun a ha =>
    lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have hra := Aczel.app_mem hr ha
  have hrab := Aczel.app_mem hra hb
  rw [quotientMk_eq_of_rel ha hb (eq_verum_of_mem hrab hwitness)]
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
  simp! [propextType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one, he, hl]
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

end ClassicalEnv

open ClassicalEnv in
noncomputable def Env.Model.classical : Model.{u} ClassicalEnv.E :=
  let pre : Env.Prefix Env.nil env₄ := Prefix.refl.step.step.step.step
  have hfree : pre.Forall fun entry => ¬ IsAxiom entry := by
    (repeat constructor) <;> nofun
  let m₄ : Model.{u} env₄ := Model.nil.extend pre hfree wf₄
  let m₅ : Model.{u} env₅ := m₄.addAxiom
    (type := quotSoundType Head.here.there.there.there Head.here.there.there)
    (quotSound_valid m₄ (by simp! [Env.get, Entry.block]))
  let m₆ : Model.{u} env₆ := m₅.addAxiom
    (type := propextType Head.here.there.there.there.there Head.here.there.there)
    (propext_valid m₅ (by simp! [Env.get, Entry.block]) (by simp! [Env.get, Entry.block]))
  m₆.addAxiom (type := classicalChoiceType Head.here.there.there)
    (classicalChoice_valid m₆ (by simp! [Env.get, Entry.block]))

def Con : Prop :=
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ (pre : Env.Prefix ClassicalEnv.E E),
    (pre.Forall fun entry => ¬ IsAxiom entry) → EnvWF E → E.Con

theorem consistency : Con := by
  intro ζ E pre hax hE hall
  have m := Env.Model.classical.{0}.extend pre hax hE
  have ⟨e, he⟩ := hall .falseTy (by typing)
  simpa using (m.soundness (m.separates hE) he ![] .nil).mem

end Metalean
