/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.SetSemantics.Soundness

public section

universe u

namespace Metalean

open ZFSet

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

end Metalean
