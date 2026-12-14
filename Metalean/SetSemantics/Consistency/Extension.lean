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

noncomputable def Env.Model.addOpaque {pre : Env ζ} {ℓ : Nat}
    {t : Expr ζ ℓ 0} (m : Model.{u} pre)
    (hwf : EntryWF pre (.opaque t)) : Model.{u} (pre.snoc (.opaque t)) := by
  have hex : ∃ e, pre[.nil] ⊢ e : t :=
    have @EntryWF.opaque _ _ _ e _ heq _ := hwf
    ⟨e, heq⟩
  refine m.snoc (constAtoms (m.atoms[![]]⟦hex.choose{·}⟧)) (.opaque fun ls => ?_)
  exact (m.soundness (hex.choose_spec.instLevel ls) ![] .nil).mem

noncomputable def Env.Model.addDef {pre : Env ζ} {ℓ : Nat}
    {t e : Expr ζ ℓ 0} (m : Model.{u} pre)
    (hwf : EntryWF pre (.def t e)) : Model.{u} (pre.snoc (.def t e)) := by
  refine m.snoc (constAtoms (m.atoms[![]]⟦e{·}⟧)) (.def (fun ls => ?_) fun _ => rfl)
  have .def _ htyped := hwf
  exact (m.soundness (htyped.instLevel ls) ![] .nil).mem

noncomputable def Env.Model.addInductive {pre : Env ζ} {ι : IndSig}
    {I : Inductive ζ ι} (m : Env.Model.{u} pre) (hE : EnvWF pre)
    (hwf : EntryWF pre (.inductive I)) :
    Env.Model.{u} (pre.snoc (.inductive I)) := by
  have hblock : InductiveWF pre I :=
    have .inductive hblock := hwf
    hblock
  let model (ls) : StrongInductiveModel.{u} pre I ls :=
    ⟨m.atoms, hE, hblock, m.soundness⟩
  let fresh : Atom (.snoc ζ (.inductive ι)) 0 → ZFSet.{u}
    | .ind .here s ls vps vis => (model ls).block vps ⟨s, vis⟩
    | .ctor .here s c ls _ vfds vrecFds =>
      propVal (I.level{ls}.eval ![]) (entryValue s c (vfds, vrecFds))
    | .recr .here s ls l vps _ vmins vis vmaj => (model ls).run l vps vmins ⟨s, vis⟩ vmaj
    | _ => ∅
  let step : pre.as ⟶ (pre.snoc (.inductive I)).as := .step .refl
  exact m.snoc fresh (.inductive fun ls =>
    .intro step (model ls) (atomBelow.map m.atoms fresh)
      rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl))

noncomputable def Env.Model.addQuotient {pre : Env ζ}
    {ηeq : Head ζ (.inductive Eq.sig)} (m : Env.Model.{u} pre) (hwf : EntryWF pre (.quot ηeq)) :
    Env.Model.{u} (pre.snoc (.quot ηeq)) := by
  let fresh : Atom (.snoc ζ .quot) 0 → ZFSet.{u}
    | .quot .here l a r => quotientCarrier (l.eval ![]) a r
    | .quotMk .here l a r x => quotientMk (l.eval ![]) a r x
    | .quotLift .here l₁ l₂ _ _ _ fn _ c =>
      quotientLiftResult (l₁.eval ![]) (l₂.eval ![]) fn c
    | .quotInd .here _ _ _ _ _ _ => proof
    | _ => ∅
  refine m.snoc fresh (.quot ⟨?_, ?_, ?_, ?_, ?_⟩)
  · have .quot hblock := hwf
    intro l α hα x hx y _ _ hraw
    have ⟨c, δ, hbase, _, ht⟩ := (m.inductiveModel ηeq (fun _ => l)).invert hblock
      (ps := ![α, x]) (by
        simpa [Ctx.instL] using ((.nil : m.atoms[![]] ⊨ ![] : #t[]).snoc hα).snoc hx) hraw
    obtain rfl := Fin.eq_zero c
    exact (hbase 1).symm.trans (by simpa! [Eq.ctorDecl] using ht 0)
  all_goals intros; simp! [atomBelow, fresh, Head.unstep]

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
    | «opaque» => exact m.addOpaque hwf
    | «def» => exact m.addDef hwf
    | «inductive» => exact m.addInductive hpre hwf
    | quot => exact m.addQuotient hwf

end Metalean
