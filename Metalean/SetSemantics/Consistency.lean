/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Soundness
public import Metalean.Builtin.Env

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
    ⟨m.interp, hE, hblock, m.soundness⟩
  let step : pre.as ⟶ (pre.snoc (.inductive I)).as := .step .refl
  exact m.snoc (fun ls => (model ls).meaning) (.inductive fun ls =>
    .intro step (model ls) (fun _ _ => rfl) rfl rfl)

noncomputable def Env.Model.addQuotient {pre : Env ζ}
    {ηeq : Head ζ (.inductive Eq.sig)} (m : Env.Model.{u} pre) (hwf : EntryWF pre (.quot ηeq)) :
    Env.Model.{u} (pre.snoc (.quot ηeq)) := by
  refine m.snoc (fun _ => PUnit.unit) (.quot ?_)
  have .quot hblock := hwf
  intro l α hα x hx y _ _ hraw
  have ⟨c, δ, hbase, _, ht⟩ := (m.inductiveModel ηeq (fun _ => l)).invert hblock
    (ps := ![α, x]) (by
      simpa [Ctx.instL] using ((.nil : m.interp[![]] ⊨ ![] : #t[]).snoc hα).snoc hx) hraw
  obtain rfl := Fin.eq_zero c
  exact (hbase 1).symm.trans (by simpa! [Eq.ctorDecl] using ht 0)

inductive IsAxiom : {ζ : Sigs} → {sig : Sig} → Entry ζ sig → Prop
  | intro {ζ : Sigs} {ℓ : Nat} (t : Expr ζ ℓ 0) : IsAxiom (.axiom t)

noncomputable def Env.Model.extend {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as)
    (h : pre.Forall fun entry => ¬ IsAxiom entry) (hE : EnvWF E₂)
    (m : Model E₁) :
    Model E₂ := by
  induction pre with
  | refl => exact m
  | @step ζ₂ sig E₁ E₂ entry pre ih =>
    have hwf : EntryWF E₂ entry :=
      have .snoc _ hwf := hE
      hwf
    have hprefix : pre.Forall fun entry => ¬ IsAxiom entry :=
      have .step hprefix _ := h
      hprefix
    have hpre : EnvWF E₂ := hE.comap (.step .refl)
    let m := ih hprefix hpre m
    cases entry with
    | «axiom» type => exact (have .step _ hfree := h; hfree (.intro type)).elim
    | «opaque» t =>
      have hex : ∃ e, E₂[.nil] ⊢ e : t :=
        have @EntryWF.opaque _ _ _ e _ heq _ := hwf
        ⟨e, heq⟩
      refine m.snoc (m.interp[![]]⟦hex.choose{·}⟧) (.opaque fun ls => ?_)
      exact (m.soundness (hex.choose_spec.instLevel ls) ![] .nil).mem
    | «def» t e =>
      refine m.snoc (m.interp[![]]⟦e{·}⟧) (.def fun ls => ?_)
      have .def _ htyped := hwf
      exact (m.soundness (htyped.instLevel ls) ![] .nil).mem
    | «inductive» => exact m.addInductive hpre hwf
    | quot => exact m.addQuotient hwf

end

namespace ClassicalEnv

variable {ζ : Sigs} {E : Env ζ}

open Aczel (lam_mem_pi)

section

variable {η : Head ζ (.inductive Nonempty.sig)}

theorem classicalChoice_valid (m : Env.Model.{u} E) (hblock : (E.get η).block = Nonempty.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(classicalChoiceType η){ls}⟧ := by
  refine ⟨[zf|fun (α : $(S_ ((ls 0).eval ![])))
    (_h : $((m.interp.get η ![ls 0]).block ![α] ⟨0, ![]⟩)) => $(Classical.epsilon (· ∈ α))], ?_⟩
  simp! [classicalChoiceType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]
  refine lam_mem_pi fun α hα => lam_mem_pi fun witness hwitness => Classical.epsilon_spec ?_
  have ⟨c, δ, hbase, hfields, _⟩ := (m.inductiveModel η ![ls 0]).invert hblock
    (ps := ![α]) (by simpa! [Ctx.instL] using (.nil : m.interp[![]] ⊨ ![] : #t[]).snoc hα) hwitness
  obtain rfl := Fin.eq_zero c
  have hparam : δ 0 = α := hbase 0
  unfold Ctor.ordinaryTele Ctor.ordinaryTeleAux at hfields
  exact ⟨δ 1, by simpa! [Ctx.instL, Expr.wk, hparam] using hfields 1⟩

end

private theorem eq_refl {η : Head ζ (.inductive Eq.sig)}
    (m : Env.Model.{u} E) (hblock : (E.get η).block = Eq.block)
    {l : Level 0} {α x : ZFSet.{u}} (hα : α ∈ S_ (l.eval ![])) (hx : x ∈ α) :
    proof ∈ (m.interp.get η (fun _ => l)).block ![α, x] ⟨0, ![x]⟩ := by
  have h := m.inductiveModel η fun _ => l
  have hp (p : Fin 2) : m.interp[![α, x]] ⊨
      (Expr.var p : Expr ζ 0 2) ≡ .var p :
      (E.get η).block.paramType (fun _ => l) Expr.var p := by
    rw [hblock]
    refine Fin.cases ?_ ?_ p
    · exact ⟨rfl, hα⟩
    · intro p
      obtain rfl := Fin.eq_zero p
      exact ⟨rfl, hx⟩
  have hctor := h.ctor (γ := ![α, x]) (s := 0) (c := 0)
    (ps₁ := Expr.var) (ps₂ := Expr.var)
    (fds₁ := ![]) (fds₂ := ![]) (recFds₁ := ![]) (recFds₂ := ![]) hp nofun nofun
  have .intro (I := I) _ _ _ hb hdecl := h
  have hl : I.level = .zero := congrArg Inductive.level (hb.symm.trans hblock)
  simp only [Fin.const_fin_one] at hdecl
  simpa! [hblock, hdecl, StrongInductiveModel.meaning, hl, Eq.ctorDecl, Ctor.targetIndex,
    Fin.fun_vecEmpty, Fin.const_fin_one] using hctor.mem

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .quot}

theorem quotSound_valid (m : Env.Model.{u} E) (heq : (E.get ηeq).block = Eq.block)
    (ls : Fin 1 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(quotSoundType ηeq ηquot){ls}⟧ := by
  refine ⟨[zf|fun (α : $(S_ ((ls 0).eval ![]))) (r : α → α → $(S_ 0))
    (a₁ a₂ : α) (_h : r a₁ a₂) => proof], ?_⟩
  simp! [quotSoundType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]
  refine lam_mem_pi fun α hα => lam_mem_pi fun r hr => lam_mem_pi fun a ha =>
    lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have hra := Aczel.app_mem hr ha
  have hrab := Aczel.app_mem hra hb
  rw [quotientMk_eq_of_rel ha hb (eq_verum_of_mem hrab hwitness)]
  simpa [Fin.const_fin_one] using
    eq_refl m heq (quotientCarrier_mem_sort (r := r) hα) (quotientMk_mem hb)

end

section

variable {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)}

theorem propext_valid (m : Env.Model.{u} E) (hiff : (E.get ηiff).block = Iff.block)
    (heq : (E.get ηeq).block = Eq.block) (ls : Fin 0 → Level 0) :
    ∃ v, v ∈ m.interp[![]]⟦(propextType ηeq ηiff){ls}⟧ := by
  refine ⟨[zf|fun (a₁ a₂ : $(S_ 0))
    (_h : $((m.interp.get ηiff ![]).block ![a₁, a₂] ⟨0, ![]⟩)) => proof], ?_⟩
  simp! [propextType, Fin.fun_vecCons, Fin.fun_vecEmpty, Fin.const_fin_one]
  refine lam_mem_pi fun a ha => lam_mem_pi fun b hb => lam_mem_pi fun witness hwitness => ?_
  have ⟨c, δ, hbase, hfields, _⟩ := (m.inductiveModel ηiff ![]).invert hiff
    (ps := ![a, b]) (by
      simpa [Ctx.instL] using ((.nil : m.interp[![]] ⊨ ![] : #t[]).snoc ha).snoc hb) hwitness
  obtain rfl := Fin.eq_zero c
  unfold Ctor.ordinaryTele Ctor.ordinaryTeleAux at hfields
  have hfirst : δ 0 = a := hbase 0
  have hsecond : δ 1 = b := hbase 1
  have hforward : δ 2 ∈ [zf|a → b] := by
    simpa! [Ctx.instL, Expr.wk, Fin.snoc, hfirst, hsecond] using hfields ⟨2, by decide⟩
  have hbackward : δ 3 ∈ [zf|b → a] := by
    simpa! [Ctx.instL, Expr.wk, hfirst, hsecond] using hfields ⟨3, by decide⟩
  have hab : a = b := by
    ext x
    constructor
    · intro hx
      rwa [eq_verum_of_mem hb (Aczel.app_mem hforward hx), ← eq_verum_of_mem ha hx]
    · intro hx
      rwa [eq_verum_of_mem ha (Aczel.app_mem hbackward hx), ← eq_verum_of_mem hb hx]
  rw [hab]
  simpa! [Fin.const_fin_one] using
    eq_refl m heq (l := .succ .zero) (α := S_ 0) (by simpa using sort_mem_succ 0) hb

end

end ClassicalEnv

open ClassicalEnv in
noncomputable def Env.Model.classical : Model.{u} ClassicalEnv.E :=
  let pre : Env.nil.as ⟶ env₄.as := Prefix.refl.step.step.step.step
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
  ∀ ⦃ζ : Sigs⦄ ⦃E : Env ζ⦄ (pre : ClassicalEnv.E.as ⟶ E.as),
    (pre.Forall fun entry => ¬ IsAxiom entry) → EnvWF E → E.Con

theorem consistency : Con := by
  intro ζ E pre hax hE hall
  have m := Env.Model.classical.{0}.extend pre hax hE
  have ⟨e, he⟩ := hall .falseTy (Expr.falseTy_isType E)
  simpa using (m.soundness he ![] .nil).mem

end Metalean
